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

public import Papers.arxiv_2612_40165.Equality.RationalRanks
public import Papers.arxiv_2612_40165.Equality.SharpSystem

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Lemma 3.1 with arbitrary pins

A generic Euclidean framework on a vertex link may be chosen so that
any d − 1 distinct vertices are affinely independent. After pinning such
a set, the local matrix has one injective specialization. Its entries are
rational polynomials, so this applies at the specific independent parameters
of the manuscript. In dimension four the pins are any three neighbours.
-/

attribute [local instance low] Classical.propDecidable

namespace Cubical.Bipartite

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (c : G.Coloring Bool)

theorem anyPins_of_algebraicIndependent {k : ℕ} (hk : 0 < k)
    {L T : White c → Type*} [∀ z, Finite (L z)]
    (S : ∀ z, StarData (black c) (white c) {x : V // G.Adj z.val x} (L z) (T z))
    (H : ∀ z : White c, SimpleGraph {x : V // G.Adj z.val x})
    (hN : ∀ z a, ((S z).neighbor a).val = a.val)
    (he : ∀ z a b, (H z).Adj a b → ∃ e,
      ((S z).left e = a ∧ (S z).right e = b) ∨ ((S z).left e = b ∧ (S z).right e = a))
    (hr : ∀ z, Rigidity.GenericallyRigid (H z) (EuclideanSpace ℝ (Fin k)))
    (hi : ∀ z, Function.Injective (S z).opposite)
    (hn : ∀ z e, (S z).opposite e ≠ (S z).center)
    (x : White c × Fin (k + 1) → ℝ) (hx : AlgebraicIndependent ℚ x) :
    AnyPins c (fun z i => x (z, i)) := by
  let A (j : PinIndex c k) := (S j.1).repin (selectPins c j)
  have ht (j : PinIndex c k) : Fintype.card ↥j.2.val = k :=
    (Fintype.card_coe _).trans j.2.property.1
  have hw (j : PinIndex c k) :
      ∃ x, Function.Injective (evalMatrix ((A j).matrix (k + 1)) x).mulVec := by
    exact (A j).exists_rank hk (H j.1) (he j.1) (hr j.1) (hi j.1) (hn j.1)
      (fun _ _ h => Subtype.ext (congrArg (fun x : {x : V // G.Adj j.1.val x} => x.val) h)) (ht j)
  have hrank (j : PinIndex c k) := (A j).rank_of_algebraicIndependent (hw j) hx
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

end Cubical.Bipartite

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

variable {n : ℕ} {P : ConvexPolytope n}

/-- Pinning holds simultaneously at every white vertex for the specified tuple. -/
theorem IsCubical.any_pins_at_independent (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) {x : White c × Fin P.dim → ℝ}
    (hx : AlgebraicIndependent ℚ x) : AnyPins c (fun z i => x (z, i)) := by
  have hd3 : 3 ≤ P.dim := by omega
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  obtain ⟨f, _⟩ := vertex_in_facet P (by omega) ⟨v, hv⟩
  have hpins := anyPins_of_algebraicIndependent c (by omega : 0 < P.dim - 1)
    (cubicalStarData hc hd3 c f) (fun w => neighborLinkGraph w.val)
    (fun _ _ => rfl) (fun w => squareCorners_cover_link_edge hc hd3 w.val)
    (fun w => hc.neighborLink_genericallyRigid P hd w.val)
    (squareOpposite_injective hc hd3 c) (squareOpposite_ne_center hc hd3 c)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ P.dim)] at hpins
  exact hpins x hx

end PolytopeGeometry

end Papers.arxiv_2612_40165
