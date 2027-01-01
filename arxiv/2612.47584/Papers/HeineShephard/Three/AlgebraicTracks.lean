/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Three.AlgebraicPoint
public import Papers.HeineShephard.PlanarRealization.HeineForms

/-!
# Algebraic edge vectors for rational mixed-area data

For fixed numbers of slopes, the horizontal lengths and slopes of the
two tracks satisfy rational polynomial constraints. In the distance sum
the order of the indices selects the sign of each difference. Choosing an
algebraic point therefore preserves the number of slopes on each chain.
-/

@[expose] public section

noncomputable section

open Finset
namespace Papers.HeineShephard.Planar

open Projection RationalSigns

variable {n s t : ℕ} {B : Mat n}

/-- Both coordinates are real algebraic numbers. -/
def AlgebraicPoint (p : Point) : Prop :=
  p.1 ∈ algebraicClosure ℚ ℝ ∧ p.2 ∈ algebraicClosure ℚ ℝ

namespace Projection

variable {σ : Type} {f g : (σ → ℝ) → ℝ}

theorem PF.add (hf : PF f) (hg : PF g) : PF (fun x => f x + g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p + q, by simp only [map_add]⟩

theorem PF.rational (a : ℚ) : PF (fun _ : σ → ℝ => (a : ℝ)) :=
  ⟨MvPolynomial.C a, by simp [ev]⟩

end Projection

namespace AlgebraicTracks

/-- Per slope store its value at `none` and the horizontal lengths at `some i`. -/
private abbrev Index (n s : ℕ) := Fin (s + 1) × Option (Fin n)

private abbrev Variables (n s t : ℕ) := Index n s ⊕ Index n t

private def total (x : Index n s → ℝ) (i : Fin n) := ∑ u, x (u, some i)

private def rise (x : Index n s → ℝ) (i : Fin n) := ∑ u, x (u, some i) * x (u, none)

private def distance (x : Index n s → ℝ) (i j : Fin n) :=
  ∑ u, ∑ v, x (u, some i) * x (v, some j) *
    if u ≤ v then x (v, none) - x (u, none) else x (u, none) - x (v, none)

private def ordered (x : Index n s → ℝ) : Prop :=
  (∀ u i, 0 ≤ x (u, some i)) ∧ Monotone (fun u => x (u, none))

private def valid (B : Mat n) (x : Variables n s t → ℝ) : Prop :=
  ordered (x ∘ Sum.inl) ∧ ordered (x ∘ Sum.inr) ∧
  (∀ i, total (x ∘ Sum.inl) i = total (x ∘ Sum.inr) i) ∧
  (∀ i, rise (x ∘ Sum.inl) i + rise (x ∘ Sum.inr) i = 0) ∧
  ∀ i j, 4 * B i j = distance (x ∘ Sum.inl) i j + distance (x ∘ Sum.inr) i j

private theorem ordered_sa {σ : Type} (f : Index n s → σ) :
    SA (fun x : σ → ℝ => ordered (x ∘ f)) := by
  unfold ordered Monotone
  refine SA.and (SA.all fun u => SA.all fun i => PF.zero.le (PF.coord _)) ?_
  exact SA.all fun u => SA.all fun v =>
    SA.imp (SA.const _) ((PF.coord _).le (PF.coord _))

private theorem total_pf {σ : Type} (f : Index n s → σ) (i : Fin n) :
    PF (fun x : σ → ℝ => total (x ∘ f) i) := by
  unfold total
  exact PF.sum fun _ => PF.coord _

private theorem rise_pf {σ : Type} (f : Index n s → σ) (i : Fin n) :
    PF (fun x : σ → ℝ => rise (x ∘ f) i) := by
  unfold rise
  exact PF.sum fun _ => (PF.coord _).mul (PF.coord _)

private theorem distance_pf {σ : Type} (f : Index n s → σ) (i j : Fin n) :
    PF (fun x : σ → ℝ => distance (x ∘ f) i j) := by
  unfold distance
  refine PF.sum fun u => PF.sum fun v =>
    PF.mul ((PF.coord _).mul (PF.coord _)) ?_
  by_cases h : u ≤ v
  · simp only [ite_eq_left h]
    exact (PF.coord _).sub (PF.coord _)
  · simp only [ite_eq_right h]
    exact (PF.coord _).sub (PF.coord _)

private theorem valid_sa (hr : ∀ i j, ∃ q : ℚ, B i j = q) :
    SA (fun x : Variables n s t → ℝ => valid B x) := by
  unfold valid
  refine SA.and (ordered_sa _) (SA.and (ordered_sa _) (SA.and ?_ (SA.and ?_ ?_)))
  · exact SA.all fun i => (total_pf _ i).eq (total_pf _ i)
  · exact SA.all fun i => ((rise_pf _ i).add (rise_pf _ i)).eq PF.zero
  · refine SA.all fun i => SA.all fun j => ?_
    obtain ⟨q, hq⟩ := hr i j
    rw [hq]
    exact (PF.four.mul (PF.rational q)).eq ((distance_pf _ i j).add (distance_pf _ i j))

private def encode {m : Vec n} (T : Track m s) : Index n s → ℝ :=
  fun p => p.2.elim (T.r p.1) (T.a p.1)

private theorem distance_eq {m : Vec n} (T : Track m s) (i j : Fin n) :
    distance (encode T) i j = T.distanceSum i j := by
  unfold distance Track.distanceSum
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : u ≤ v
  · rw [ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr (T.mono h)), neg_sub]
    rfl
  · rw [ite_eq_right h, abs_of_nonneg (sub_nonneg.mpr (T.mono (not_le.mp h).le))]
    rfl

private theorem valid_encode (P : Boundary B s t) :
    valid B (Sum.elim (encode P.lo) (encode P.hi)) := by
  refine ⟨⟨P.lo.nonneg, P.lo.mono⟩, ⟨P.hi.nonneg, P.hi.mono⟩,
    fun i => (P.lo.total i).trans (P.hi.total i).symm, P.closed, fun i j => ?_⟩
  exact (P.dist i j).trans (congrArg₂ (· + ·)
    (distance_eq P.lo i j).symm (distance_eq P.hi i j).symm)

private def decode (x : Index n s → ℝ) (h : ordered x) {m : Vec n}
    (ht : ∀ i, total x i = m i) : Track m s :=
  ⟨fun u i => x (u, some i), fun u => x (u, none), h.1, ht, h.2⟩

private theorem encode_decode (x : Index n s → ℝ) (h : ordered x) {m : Vec n}
    (ht : ∀ i, total x i = m i) : encode (decode x h ht) = x := by
  funext p
  rcases p with ⟨u, _ | i⟩ <;> rfl

private theorem edge_algebraic {x : Index n s → ℝ} (h : ordered x) {m : Vec n}
    (ht : ∀ i, total x i = m i) (hx : ∀ a, IsAlgebraic ℚ (x a)) {c : ℝ}
    (hc : c ∈ algebraicClosure ℚ ℝ) (i : Fin n) (u : Fin (s + 1)) :
    AlgebraicPoint ((decode x h ht).edge c i u) := by
  have ha (a) := mem_algebraicClosure_iff.mpr (hx a)
  exact ⟨mul_mem hc (ha (u, some i)), mul_mem (ha (u, some i)) (ha (u, none))⟩

/-- Algebraic specialization of both tracks, preserving all slots and
the entire matrix, diagonal entries included. -/
theorem exists_algebraic (P : Boundary B s t) (hr : ∀ i j, ∃ q : ℚ, B i j = q) :
    ∃ Q : Boundary B s t, ∀ i u, AlgebraicPoint (edgeFamily Q.lo Q.hi i u) := by
  obtain ⟨x, ⟨hl, hu, ht, hc, hd⟩, hx⟩ :=
    Controlled.algebraic (valid_sa hr) ⟨_, valid_encode P⟩
  let L : Track (total (x ∘ Sum.inl)) s := decode (x ∘ Sum.inl) hl (fun _ => rfl)
  let U : Track (total (x ∘ Sum.inl)) t := decode (x ∘ Sum.inr) hu (fun i => (ht i).symm)
  have he (i j) : 4 * B i j = L.distanceSum i j + U.distanceSum i j := by
    rw [← distance_eq, ← distance_eq]
    simpa only [L, U, encode_decode] using hd i j
  refine ⟨⟨_, L, U, hc, he⟩, fun i u => ?_⟩
  cases u with
  | inl a => exact edge_algebraic hl (fun _ => rfl) (fun u => hx (.inl u)) (one_mem _) i a
  | inr b =>
    exact edge_algebraic hu (fun i => (ht i).symm) (fun u => hx (.inr u))
      (neg_mem (one_mem _)) i b

end AlgebraicTracks

end Papers.HeineShephard.Planar

end

end
