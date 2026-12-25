/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.FourMotion
public import Papers.arxiv_2612_40165.Rigidity.AbstractBound

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Pinning on arbitrary sets of neighbours

At a generically rigid link any prescribed set of `d-1` neighbours can
serve as pins. There are finitely many of these sets. We impose the
resulting rank conditions simultaneously with the white-vector
independence conditions.
-/

attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical

namespace StarData

variable {B W E N L T : Type*} {b : E → B} {w : E → W}
  [Fintype N] [Fintype T]

theorem exists_rank (S : StarData b w N L T) {k : ℕ} (hk : 0 < k)
    (H : SimpleGraph N)
    (he : ∀ a b, H.Adj a b → ∃ e,
      (S.left e = a ∧ S.right e = b) ∨ (S.left e = b ∧ S.right e = a))
    (hr : Rigidity.GenericallyRigid H (EuclideanSpace ℝ (Fin k)))
    (hi : Function.Injective S.opposite) (hn : ∀ e, S.opposite e ≠ S.center)
    (hp : Function.Injective S.pin) (ht : Fintype.card T = k) :
    ∃ x : W × Fin (k + 1) → ℝ,
      Function.Injective (evalMatrix (S.matrix (k + 1)) x).mulVec := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by rw [ht]; exact hk)
  obtain ⟨q, hq, hpos⟩ := hr.exists_in_general_position
  have ha : AffineIndependent ℝ (q ∘ S.pin) :=
    (hpos.linearIndependent S.pin hp (by simp [ht])).affineIndependent
  have hpin := Local.pinnedRigid_of_rigid k H S.left S.right S.pin he q hq ha (by rw [ht])
  exact Local.exists_injective_specialization k S.center S.opposite S.left S.right
    S.pin hi hn (fun a i => q a i) hpin

end StarData

namespace Bipartite

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : G.Coloring Bool)

/-- A white vertex together with a chosen set of k neighbours. -/
abbrev PinIndex (k : ℕ) :=
  Σ z : White c, {t : Finset V // t.card = k ∧ t ⊆ G.neighborFinset z.val}

/-- View each chosen pin as a vertex of the corresponding link. -/
def selectPins {k : ℕ} (j : PinIndex c k) :
    ↥j.2.val → {x : V // G.Adj j.1.val x} :=
  fun x => ⟨x.val, (G.mem_neighborFinset j.1.val _).mp (j.2.property.2 x.property)⟩

theorem generic_pinning {k : ℕ} (hk : 0 < k)
    {L T : White c → Type*} [∀ z, Finite (L z)]
    (S : ∀ z, StarData (black c) (white c) {x : V // G.Adj z.val x} (L z) (T z))
    (H : ∀ z : White c, SimpleGraph {x : V // G.Adj z.val x})
    (hN : ∀ z a, ((S z).neighbor a).val = a.val)
    (he : ∀ z a b, (H z).Adj a b → ∃ e,
      ((S z).left e = a ∧ (S z).right e = b) ∨ ((S z).left e = b ∧ (S z).right e = a))
    (hr : ∀ z, Rigidity.GenericallyRigid (H z) (EuclideanSpace ℝ (Fin k)))
    (hi : ∀ z, Function.Injective (S z).opposite)
    (hn : ∀ z e, (S z).opposite e ≠ (S z).center) :
    ∃ Q : MvPolynomial (White c × Fin (k + 1)) ℝ, Q ≠ 0 ∧
      ∀ x : White c × Fin (k + 1) → ℝ, MvPolynomial.eval x Q ≠ 0 →
        IndependentParameters (fun z i => x (z, i)) ∧ AnyPins c (fun z i => x (z, i)) := by
  let : ∀ z, Fintype (L z) := fun z => Fintype.ofFinite (L z)
  let A (j : PinIndex c k) := (S j.1).repin (selectPins c j)
  have ht (j : PinIndex c k) : Fintype.card ↥j.2.val = k :=
    (Fintype.card_coe _).trans j.2.property.1
  have hw (j : PinIndex c k) :
      ∃ x, Function.Injective (evalMatrix ((A j).matrix (k + 1)) x).mulVec := by
    exact (A j).exists_rank hk (H j.1) (he j.1) (hr j.1) (hi j.1) (hn j.1)
      (fun _ _ h => Subtype.ext (congrArg (fun x : {x : V // G.Adj j.1.val x} => x.val) h)) (ht j)
  obtain ⟨Q, hQ, h⟩ := simultaneous_independent_parameters
    (fun j => (A j).matrix (k + 1)) hw
  refine ⟨Q, hQ, ?_⟩
  intro x hx
  obtain ⟨hrank, hind⟩ := h x hx
  refine ⟨hind, ?_⟩
  intro z t ht' hsub m hm a ha
  let j : PinIndex c k := ⟨z, t, by simpa using ht', hsub⟩
  have : Nonempty ↥j.2.val := Fintype.card_pos_iff.mp (by rw [ht]; exact hk)
  have hpin : ∀ u, m.val.1 ((A j).neighbor ((A j).pin u)) = 0 := by
    intro u
    apply hm
    change ((S z).neighbor (selectPins c j u)).val ∈ t
    rw [hN]
    exact u.property
  let v : {v : V // G.Adj z.val v} := ⟨a.val, (G.mem_neighborFinset _ _).mp ha⟩
  have ha' : (A j).neighbor v = a := Subtype.ext (hN z v)
  rw [← ha']
  exact (A j).propagate (k + 1) (fun z i => x (z, i)) (hrank j) m.val m.property hpin v

end Bipartite
end Cubical

end
end Papers.arxiv_2612_40165
