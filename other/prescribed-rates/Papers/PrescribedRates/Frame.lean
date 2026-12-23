/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.Lengths

/-! # Orthogonal maps and common drift -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Tidal.Ejection.Frame

open Papers.PrescribedRates.Release
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
variable (F : E →ₗᵢ[ℝ] E)

/-- Apply the same linear isometry to each of the three bodies. -/
def send (P : Triple3) : Triple3 := (F P.1, F P.2.1, F P.2.2)

lemma center (M : Masses) (P : Triple3) : M.center (send F P) = F (M.center P) := by
  simp only [Masses.center, send, map_smul, map_add]

lemma energy (M : Masses) (P Z : Triple3) :
    M.energyOf (send F P) (send F Z) = M.energyOf P Z := by
  simp only [Masses.energyOf, Masses.binding, Masses.spread, Masses.relative,
    send, ←map_sub, F.norm_map, F.inner_map_map]

lemma spread (M : Masses) (P : Triple3) : M.spread (send F P) = M.spread P := by
  simp only [Masses.spread, Masses.relative, send, ←map_sub, F.inner_map_map]

lemma accel (M : Masses) (P : Triple3) :
    M.accel (send F P) = send F (M.accel P) := by
  have hx (x : E) : pull (F x) = F (pull x) := by rw [pull, F.norm_map, pull, map_smul]
  simp only [Masses.accel, send, ←map_sub, hx]
  simp only [map_smul, map_add, map_sub, map_neg]

lemma ordinary (P : Triple3) : Sundman.ordinary (send F P) ↔ Sundman.ordinary P := by
  simp only [ordinary_edges, send, ←map_sub, map_ne_zero_iff F F.injective]

lemma one_rate {g : ℝ → E} (h : HasDerivAt g x t) :
    HasDerivAt (fun s => F (g s)) (F x) t :=
  F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma three_rate (h : HasDerivAt f P t) :
    HasDerivAt (fun s => send F (f s)) (send F P) t :=
  (one_rate F h.fst).prodMk ((one_rate F h.snd.fst).prodMk (one_rate F h.snd.snd))

lemma crossing {g k : ℝ → E} (h : Crossing g k t) :
    Crossing (fun s => F (g s)) (fun s => F (k s)) t := by
  obtain ⟨hv, a, ha, hl⟩ := h
  refine ⟨(one_rate F hv.hasDerivAt).differentiableAt, F a, by rw [F.norm_map, ha],?_⟩
  simpa only [Function.comp_def, unitEdge, F.norm_map, map_smul] using
    (F.continuous.tendsto a).comp hl

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (send F (f t))) :
    M.energyOf (send F (f t)) (deriv (fun s => send F (f s)) t) = e ∧
    DifferentiableAt ℝ (fun s => send F (f s)) t ∧
    HasDerivAt (deriv (fun s => send F (f s))) (M.accel (send F (f t))) t := by
  have hj := (ordinary F _).mp ho
  have hg := A.laws t ht
  obtain ⟨he, hd, ha⟩ := hg.regular hj
  have hh := three_rate F hd.hasDerivAt
  refine ⟨by rw [hh.deriv, energy, he], hh.differentiableAt,?_⟩
  rw [accel]
  apply (three_rate F ha).congr_of_eventuallyEq
  filter_upwards [A.near ht, Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (three_rate F (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight M e D (fun u => send F (f u)) := by
  refine ⟨A.isOpen, A.interval, A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [spread];exact hx.apart,?_,?_, regular F A ht,?_,?_,?_⟩
  · exact ((F.continuous.continuousAt.comp hx.cont.fst).prodMk_nhds
      ((F.continuous.continuousAt.comp hx.cont.snd.fst).prodMk_nhds
        (F.continuous.continuousAt.comp hx.cont.snd.snd)))
  · simp only [center]
    exact (one_rate F hx.center.hasDerivAt).differentiableAt
  · intro he
    simpa only [send, map_sub] using crossing F (hx.first (F.injective he))
  · intro he
    simpa only [send, map_sub] using crossing F (hx.second (F.injective he))
  intro he
  simpa only [send, map_sub] using crossing F (hx.last (F.injective he))

end Papers.PrescribedRates.Space.Tidal.Ejection.Frame

namespace Papers.PrescribedRates.Space.Congruence

open Papers.PrescribedRates.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

/-- Equal Gram matrices allow a single orthogonal map even when the vectors
are linearly dependent. Each new reflection fixes the previous images. -/
lemma finite_alignment {ι : Type} (X Y : ι → E) (h : ∀ i j, ⟪X i, X j⟫ = ⟪Y i, Y j⟫)
    (s : Finset ι) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, R (X i) = Y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨R, hr⟩ := ih
    let T := (Submodule.span ℝ ({R (X i) - Y i} : Set E))ᗮ
    refine ⟨R.trans T.reflection,?_⟩
    intro j hj
    change T.reflection (R (X j)) = Y j
    rcases Finset.mem_insert.mp hj with rfl|hh
    · have hm := h j j
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hm
      exact Submodule.reflection_sub ((R.norm_map _).trans
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm))
    have he : T.reflection (R (X j)) = R (X j) := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_right, R.inner_map_map, h, hr j hh, sub_self]
    exact he.trans (hr j hh)

theorem alignment {ι : Type} [Finite ι] (X Y : ι → E)
    (h : ∀ i j, ⟪X i, X j⟫ = ⟪Y i, Y j⟫) : ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i, R (X i) = Y i := by
  let := Fintype.ofFinite ι
  obtain ⟨R, hr⟩ := finite_alignment X Y h Finset.univ
  exact ⟨R, fun i => hr i (Finset.mem_univ _)⟩

/-- Index the two directed position edges and their relative velocities. -/
def vectors (P V : Triple3) : Fin 4 → E := ![a P, b P, a V, b V]

/-- Half the difference of the alternating products of two states. -/
def half (P V Q W : Triple3) := (skew P V - skew Q W) / 2

/-- The four mixed entries that can change in the Gram matrix. -/
def entry (i j : Fin 4) (t : ℝ) : ℝ :=
  if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then t
  else if i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 then -t else 0

lemma last (P : Triple3) : c P = -(a P + b P) := by
  unfold a b c
  abel

/-- With the nine readings fixed the Gram matrix depends affinely on one scalar. -/
theorem difference (h : rows P V = rows Q W) (i j : Fin 4) :
    ⟪vectors P V i, vectors P V j⟫ - ⟪vectors Q W i, vectors Q W j⟫ =
      entry i j (half P V Q W) := by
  simp only [rows, data, Prod.mk.injEq] at h
  rcases h with ⟨⟨aa, av, vv⟩, ⟨bb, bw, ww⟩, cc, cw, zz⟩
  simp only [last, inner_neg_left, inner_neg_right, inner_add_left,
    inner_add_right] at cc cw zz
  rw [real_inner_comm (a P) (b P), real_inner_comm (a Q) (b Q)] at cc
  rw [real_inner_comm (a V) (b V), real_inner_comm (a W) (b W)] at zz
  rw [real_inner_comm (a V) (b P), real_inner_comm (a W) (b Q)] at cw
  have ab : ⟪a P, b P⟫ = ⟪a Q, b Q⟫ := by linarith only [aa, bb, cc]
  have vw : ⟪a V, b V⟫ = ⟪a W, b W⟫ := by linarith only [vv, ww, zz]
  have aw : ⟪a P, b V⟫ - ⟪a Q, b W⟫ = half P V Q W := by
    unfold half skew
    linarith only [av, bw, cw]
  have vb : ⟪a V, b P⟫ - ⟪a W, b Q⟫ = -half P V Q W := by
    unfold half skew
    linarith only [av, bw, cw]
  simp only [real_inner_self_eq_norm_sq] at aa bb vv ww
  fin_cases i <;> fin_cases j <;>
    simp [vectors, entry, aa, bb, vv, ww, ab, av, bw, vw, aw, vb, real_inner_comm (a P) (b P),
      real_inner_comm (a Q) (b Q), real_inner_comm (a P) (a V), real_inner_comm (a Q) (a W),
      real_inner_comm (b P) (b V), real_inner_comm (b Q) (b W),
      real_inner_comm (a V) (b V), real_inner_comm (a W) (b W),
      real_inner_comm (a P) (b V), real_inner_comm (a Q) (b W),
      real_inner_comm (a V) (b P), real_inner_comm (a W) (b Q)]

theorem gram (h : rows P V = rows Q W) (hs : skew P V = skew Q W) :
    ∀ i j, ⟪vectors P V i, vectors P V j⟫ = ⟪vectors Q W i, vectors Q W j⟫ := by
  intro i j
  apply sub_eq_zero.mp
  rw [difference h]
  simp [entry, half, hs]

/-- Translate all bodies by a common position and a common uniform drift. -/
def move (x y : E) (f : ℝ → Triple3) (t : ℝ) := shiftBy (x + t • y) (f t)

lemma moved_deriv (x y : E) (h : HasDerivAt f V t) :
    HasDerivAt (move x y f) (shiftBy y V) t :=
  h.add (line_deriv x y t)

lemma regular (x y : E) (A : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (move x y f t)) :
    M.energyOf (move x y f t) (deriv (move x y f) t) = e ∧
    DifferentiableAt ℝ (move x y f) t ∧
    HasDerivAt (deriv (move x y f)) (M.accel (move x y f t)) t := by
  have hj := (shift_ordinary _ _).mp ho
  have hg := A.laws t ht
  obtain ⟨he, hd, ha⟩ := hg.regular hj
  have hh := moved_deriv x y hd.hasDerivAt
  refine ⟨by rw [hh.deriv, move, shift_energy, he], hh.differentiableAt,?_⟩
  rw [show M.accel (move x y f t) = M.accel (f t) from shift_accel _ _ _]
  apply (ha.add_const (diag y)).congr_of_eventuallyEq
  filter_upwards [A.near ht, Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (moved_deriv x y (hu.regular hv).2.1.hasDerivAt).deriv

lemma moved_contact (x y : E) {edge z : ℝ → E} (h : Crossing edge z t) :
    Crossing edge (fun s => z s + (x + s • y)) t :=
  ⟨h.1.add (line_deriv x y t).differentiableAt.fst, h.2⟩

/-- A Galilean shift preserves the physical laws even at a binary collision. -/
theorem flight (x y : E) (A : Flight M e D f) : Flight M e D (move x y f) := by
  refine ⟨A.isOpen, A.interval, A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [move, shift_spread];exact hx.apart,?_,?_, regular x y A ht,?_,?_,?_⟩
  · exact hx.cont.add (line_deriv x y t).continuousAt
  · simp only [move, shift_center]
    exact hx.center.add (line_deriv x y t).differentiableAt.fst
  all_goals
    simp only [move, shiftBy, diag, Prod.fst_add, Prod.snd_add, add_left_inj,
      add_sub_add_right_eq_sub]
    intro he
  · exact moved_contact x y (hx.first he)
  · exact moved_contact x y (hx.second he)
  exact moved_contact x y (hx.last he)

/-- One orthogonal map and two common shifts, for positions and velocities. -/
def Equivalent (P V Q W : Triple3) :=
  ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W

lemma a_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    a (shiftBy x (send R.toLinearIsometry P)) = R (a P) := by
  simp [a, shiftBy, diag, send]

lemma b_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    b (shiftBy x (send R.toLinearIsometry P)) = R (b P) := by
  simp [b, shiftBy, diag, send]

lemma c_shift (R : E ≃ₗᵢ[ℝ] E) (P : Triple3) (x : E) :
    c (shiftBy x (send R.toLinearIsometry P)) = R (c P) := by
  simp [c, shiftBy, diag, send]

lemma translated (R : E ≃ₗᵢ[ℝ] E) (P Q : Triple3)
    (hu : R (a P) = a Q) (hv : R (b P) = b Q) :
    ∃ x, shiftBy x (send R.toLinearIsometry P) = Q := by
  let x := Q.1 - R P.1
  refine ⟨x,?_⟩
  let S := shiftBy x (send R.toLinearIsometry P)
  have ha : S.1 = Q.1 := by simp [S, x, shiftBy, diag, send]
  have hb : S.2.1 = Q.2.1 := by
    have e := (a_shift R P x).trans hu
    change S.2.1 - S.1 = Q.2.1 - Q.1 at e
    rw [ha] at e
    simpa using e
  have hc : S.2.2 = Q.2.2 := by
    have e := (b_shift R P x).trans hv
    change S.2.2 - S.2.1 = Q.2.2 - Q.2.1 at e
    rw [hb] at e
    simpa using e
  exact Prod.ext ha (Prod.ext hb hc)

theorem criterion : Equivalent P V Q W ↔ rows P V = rows Q W ∧ skew P V = skew Q W := by
  constructor
  · rintro ⟨R, x, y, rfl, rfl⟩
    simp only [rows, data, skew, a_shift, b_shift, c_shift, LinearIsometryEquiv.inner_map_map]
    trivial
  rintro ⟨h, hd⟩
  obtain ⟨R, hr⟩ := alignment _ _ (gram h hd)
  obtain ⟨x, hx⟩ := translated R P Q (hr 0) (hr 1)
  obtain ⟨y, hy⟩ := translated R V W (hr 2) (hr 3)
  exact ⟨R, x, y, hx, hy⟩

end Papers.PrescribedRates.Space.Congruence
namespace Papers.PrescribedRates.Space.Congruence

open Papers.PrescribedRates.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

/-- One change of inertial frame carries both the initial data and the entire
maximal motion, including values at every binary collision. -/
def Together (P V Q W : Triple3) (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W ∧
    ∀ t ∈ D, shiftBy (x + t • y) (send R.toLinearIsometry (f t)) = g t

/-! ## Congruent launches determine a single change of frame on the full domain -/

lemma embed_motion (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) :
    D ⊆ F ∧ ∃ (R : E ≃ₗᵢ[ℝ] E) (x y : E),
    shiftBy x (send R.toLinearIsometry P) = Q ∧
    shiftBy y (send R.toLinearIsometry V) = W ∧
    ∀ t ∈ D, shiftBy (x + t • y) (send R.toLinearIsometry (f t)) = g t := by
  obtain ⟨R, x, y, hx, hy⟩ := he
  have hf := flight x y (Tidal.Ejection.Frame.flight R.toLinearIsometry H.flight)
  have hv := moved_deriv x y (Tidal.Ejection.Frame.three_rate R.toLinearIsometry H.velocity)
  rw [hy] at hv
  obtain ⟨hd,eq⟩ := K.longest _ _ _ hf (by simp only [move,H.position,zero_smul,add_zero,hx]) hv
  exact ⟨hd, R, x, y, hx, hy, fun _ ht => (eq ht).symm⟩

lemma transport (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) : Together P V Q W D F f g := by
  obtain ⟨hr, hd⟩ := criterion.mp he
  have hp := embed_motion H K he
  have hq := embed_motion K H (criterion.mpr ⟨hr.symm, hd.symm⟩)
  exact ⟨Subset.antisymm hp.1 hq.1, hp.2⟩

end Papers.PrescribedRates.Space.Congruence

end
end
