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

public import Papers.arxiv_2612_40165.Rigidity.FacetRigidity
public import Papers.arxiv_2612_40165.EdgeBound.GenericTheorems
public import Papers.arxiv_2612_40165.EdgeBound.HigherDimensions
public import Papers.arxiv_2612_40165.Stacking.Sharpness

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Corollary 5.3. Completing a prescribed facet

The colour classes, degrees and injectivity of restriction are consequences
of cubical convexity. For stacked polytopes the edge equality and the count
with colours exchanged give a matching lower bound with no location
restriction on the added edges.
-/

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite
attribute [local instance low] Classical.propDecidable

variable {n : ℕ}

/-- The exact augmentation works inside *any* prescribed facet and for
either proper two-colouring. Every added pair is a non-edge of the graph. -/
theorem IsCubical.facet_augmentation (P : ConvexPolytope n) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (f : FacetType P) (c : (polytopeGraph P).Coloring Bool) :
    ∃ A : Finset (Black c × White c), A.card = 2 ^ (P.dim - 1) - P.dim ∧
      (∀ e ∈ A, e.1.val.val ∈ f.val.val ∧ e.2.val.val ∈ f.val.val ∧
        ¬ (polytopeGraph P).Adj e.1.val e.2.val) ∧ RigidAfter c P.dim A := by
  have hd3 : 3 ≤ P.dim := by omega
  let C := cubicalFacetCover P hc hd3 c
  obtain ⟨hb, hw⟩ := hc.facet_color_cards P hd3 c f
  refine augment_facet c C f hd ((Fintype.card_congr (Equiv.refl _)).trans hb)
    ((Fintype.card_congr (Equiv.refl _)).trans hw) ?_ ?_
  · intro b h
    let e : {w : White c // C.whiteMem f w ∧ (polytopeGraph P).Adj b.val w.val} ≃
        {a : VertexType P // a.val ∈ f.val.val ∧ (polytopeGraph P).Adj b.val a} := {
      toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun a => ⟨⟨a.val, color_white_of_adj_black c b a.property.2⟩, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have hf := f.property
    have count := hc.face_neighbor_card P (by omega) f.val.property (by omega) b.val h
    exact (Fintype.card_congr e).trans (count.trans (by omega))
  · obtain ⟨Q, hQ, h⟩ := hc.generic_facet_determination P hd c
    exact ⟨Q, hQ, fun x hx => (h x hx).1 f⟩

/-- Corollary 5.3, supplying the colouring from cubicality. -/
theorem IsCubical.exists_facet_augmentation (P : ConvexPolytope n) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) (f : FacetType P) :
    ∃ (c : (polytopeGraph P).Coloring Bool) (A : Finset (Black c × White c)),
      A.card = 2 ^ (P.dim - 1) - P.dim ∧
      (∀ e ∈ A, e.1.val.val ∈ f.val.val ∧ e.2.val.val ∈ f.val.val ∧
        ¬ (polytopeGraph P).Adj e.1.val e.2.val) ∧ RigidAfter c P.dim A := by
  let c : (polytopeGraph P).Coloring Bool := (hc.bipartite P (by omega)).toColoring (by simp)
  exact ⟨c, hc.facet_augmentation P hd f c⟩

/-- On a stacked cubical polytope one needs at least this many new
equations, even when they can be placed anywhere. -/
theorem IsStackedCubical.augmentation_lower_bound {P : ConvexPolytope n}
    (hP : IsStackedCubical P) (hd : 4 ≤ P.dim) (c : (polytopeGraph P).Coloring Bool)
    {A : Finset (Black c × White c)} (hA : RigidAfter c P.dim A) :
    2 ^ (P.dim - 1) - P.dim ≤ A.card := by
  have hc := hP.isCubical (by omega)
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  obtain ⟨f, _⟩ := vertex_in_facet P (by omega) ⟨v, hv⟩
  have hpos : 0 < Fintype.card {b : Black c // b.val.val ∈ f.val.val} := by
    rw [(hc.facet_color_cards P (by omega) c f).1]
    positivity
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hpos
  have hcount := hA.edge_count b.val
  rw [card_edges c, edgeSet_card_eq_faceNumber P (by omega)] at hcount
  have hswap := hc.asymmetric_edge_bound P hd (swapColoring c)
  rw [Fintype.card_congr (swappedBlackEquiv c),
    Fintype.card_congr (swappedWhiteEquiv c)] at hswap
  have hsum : Fintype.card (Black c) + Fintype.card (White c) = P.vertices.card := by
    simpa only [VertexType, Fintype.card_coe] using card_vertices c
  have hpow : 2 ^ P.dim = 2 * 2 ^ (P.dim - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ P.dim), pow_succ]
    exact Nat.mul_comm _ _
  have heq := hP.edge_equality (by omega)
  rw [← hsum, hpow, Nat.add_mul, Nat.one_mul, Nat.mul_add] at heq
  omega

/-- The minimum over all augmentations, imposing no facet restriction. -/
theorem IsStackedCubical.least_rigid_augmentation {P : ConvexPolytope n}
    (hP : IsStackedCubical P) (hd : 4 ≤ P.dim) (c : (polytopeGraph P).Coloring Bool) :
    IsLeast {k : ℕ | ∃ A : Finset (Black c × White c), A.card = k ∧
      (∀ e ∈ A, ¬ (polytopeGraph P).Adj e.1.val e.2.val) ∧ RigidAfter c P.dim A}
      (2 ^ (P.dim - 1) - P.dim) := by
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  obtain ⟨f, _⟩ := vertex_in_facet P (by omega) ⟨v, hv⟩
  obtain ⟨A, hcard, hnew, ha⟩ := (hP.isCubical (by omega)).facet_augmentation P hd f c
  refine ⟨⟨A, hcard, fun e he => (hnew e he).2.2, ha⟩, ?_⟩
  rintro _ ⟨T, rfl, _, ht⟩
  exact hP.augmentation_lower_bound hd c ht

end PolytopeGeometry

end

end Papers.arxiv_2612_40165
