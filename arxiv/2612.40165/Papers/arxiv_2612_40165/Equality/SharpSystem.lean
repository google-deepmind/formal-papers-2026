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

public import Papers.arxiv_2612_40165.Equality.SharpCounts
public import Papers.arxiv_2612_40165.Equality.FourFacet
public import Papers.arxiv_2612_40165.Equality.LinkProjection
public import Papers.arxiv_2612_40165.EdgeBound.GenericTheorems
public import Papers.arxiv_2612_40165.EdgeBound.HigherDimensions

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Saturation of the geometric bipartite system

These lemmas use the actual vertices and edges of the given polytope.
Ordinary equality gives saturation for both colourings. The one-sided
analysis also applies before balancing the colour classes.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {P : ConvexPolytope n}

/-- Equality in the edge bound, with no division or truncated subtraction. -/
def SharpEdge (P : ConvexPolytope n) : Prop :=
  (P.dim + 1) * P.vertices.card = 2 * faceNumber P 1 + 2 ^ P.dim

/-- Equality in one of the two asymmetric estimates. -/
def SharpColour (P : ConvexPolytope n) (c : (polytopeGraph P).Coloring Bool) : Prop :=
  P.dim * Fintype.card (Black c) + Fintype.card (White c) =
    faceNumber P 1 + 2 ^ (P.dim - 1)

theorem SharpEdge.colour (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (c : (polytopeGraph P).Coloring Bool) : SharpColour P c := by
  have hb := hc.asymmetric_edge_bound P hd c
  have hw := hc.asymmetric_edge_bound P hd (swapColoring c)
  rw [Fintype.card_congr (swappedBlackEquiv c),
    Fintype.card_congr (swappedWhiteEquiv c)] at hw
  refine (Cubical.Counting.both_asymmetric_eq (by omega) hb hw ?_).1
  rw [card_vertices, Fintype.card_coe]
  exact h

theorem IsCubical.white_at (hc : IsCubical P) (hd : 3 ≤ P.dim) (v : VertexType P) :
    ∃ c : (polytopeGraph P).Coloring Bool, c v = true := by
  let c : (polytopeGraph P).Coloring Bool := (hc.bipartite P hd).toColoring (by simp)
  cases hv : c v with
  | true => exact ⟨c, hv⟩
  | false =>
    refine ⟨swapColoring c, ?_⟩
    change Bool.not (c v) = true
    rw [hv]
    rfl

/-- Any pins and independent parameter vectors can be imposed on the
same generic set as the facet certificates. -/
theorem SharpColour.system {c : (polytopeGraph P).Coloring Bool}
    (h : SharpColour P c) (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    ∃ p : White c → Fin P.dim → ℝ,
      SharpSystem (cubicalFacetCover P hc (by omega) c) P.dim p := by
  have hd3 : 3 ≤ P.dim := by omega
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  obtain ⟨f, _⟩ := vertex_in_facet P (by omega) ⟨v, hv⟩
  have hpins := generic_pinning c (by omega : 0 < P.dim - 1)
    (cubicalStarData hc hd3 c f) (fun w => neighborLinkGraph w.val)
    (fun _ _ => rfl) (fun w => squareCorners_cover_link_edge hc hd3 w.val)
    (fun w => hc.neighborLink_genericallyRigid P hd w.val)
    (squareOpposite_injective hc hd3 c) (squareOpposite_ne_center hc hd3 c)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ P.dim)] at hpins
  obtain ⟨Q, hQ, hgen⟩ := hpins
  obtain ⟨R, hR, hfac⟩ := hc.generic_facet_certificate P hd c
  obtain ⟨x, hx⟩ := Cubical.exists_eval_ne_zero (mul_ne_zero hQ hR)
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hind, hpin⟩ := hgen x hx.1
  obtain ⟨hloc, _, hdim⟩ := hfac x hx.2
  refine ⟨fun z i => x (z, i), sharpSystem_of_eq _ ⟨f⟩ ?_ hind hpin hloc hdim⟩
  rw [card_edges, edgeSet_card_eq_faceNumber P (by omega)]
  exact h

theorem IsCubical.sector_card (hc : IsCubical P) (hd : 3 ≤ P.dim)
    {c : (polytopeGraph P).Coloring Bool} (f : FacetType P)
    (w : White c) (hw : w.val.val ∈ f.val.val) :
    (sector (cubicalFacetCover P hc hd c) f w).card = P.dim - 1 := by
  let e : ↥(sector (cubicalFacetCover P hc hd c) f w) ≃ FacetPins f w.val :=
    { toFun := fun a => ⟨⟨a.val.val.val, (mem_sector _ _ _ _).mp a.property⟩, a.val.property⟩
      invFun := fun a => ⟨⟨coloredNeighbor c w a.val, a.property⟩,
        (mem_sector _ _ _ _).mpr a.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr e).trans
    (hc.facetPins_card hd f w.val hw))

theorem IsCubical.facet_common_le_two (hc : IsCubical P) (hd : 3 ≤ P.dim)
    (f : FacetType P) (z y : VertexType P) (hzy : z ≠ y)
    (hz : z.val ∈ f.val.val) (hy : y.val ∈ f.val.val)
    {I : Type*} [Fintype I] (a : I → VertexType P) (ha : Function.Injective a)
    (hf : ∀ i, (a i).val ∈ f.val.val) (hz' : ∀ i, (polytopeGraph P).Adj z (a i))
    (hy' : ∀ i, (polytopeGraph P).Adj y (a i)) : Fintype.card I ≤ 2 := by
  obtain ⟨φ⟩ := hc _ f.val.property f.property
  let Q := facePolytope P f.val.property
  let e := cubeCodeGraphIso Q (by omega : 1 ≤ P.dim - 1) φ
  let z' : VertexType Q := ⟨z.val, Finset.mem_filter.mpr ⟨z.property, hz⟩⟩
  let y' : VertexType Q := ⟨y.val, Finset.mem_filter.mpr ⟨y.property, hy⟩⟩
  let g (i : I) : VertexType Q :=
    ⟨(a i).val, Finset.mem_filter.mpr ⟨(a i).property, hf i⟩⟩
  have hn : e z' ≠ e y' := fun h =>
    hzy (Subtype.ext (congrArg (fun q : VertexType Q => q.val) (e.injective h)))
  apply Cubical.Cube.common_neighbors_le_two hn (fun i => e (g i))
  · exact fun _ _ h => ha (Subtype.ext
      (congrArg (fun q : VertexType Q => q.val) (e.injective h)))
  · intro i
    exact e.map_rel_iff.mpr ((facePolytope_graph_adj_iff P f.val.property z' (g i)).mpr (hz' i))
  · intro i
    exact e.map_rel_iff.mpr ((facePolytope_graph_adj_iff P f.val.property y' (g i)).mpr (hy' i))

private theorem change_count {X : Type*} {a b : Fintype X} {k : ℕ}
    (h : @Fintype.card X a = k) : @Fintype.card X b = k :=
  (@Fintype.card_congr _ _ b a (Equiv.refl _)).trans h

theorem IsCubical.neighborhood_lower (hc : IsCubical P) (hd : 3 ≤ P.dim)
    {c : (polytopeGraph P).Coloring Bool} {p : White c → Fin P.dim → ℝ}
    (hs : SharpSystem (cubicalFacetCover P hc hd c) P.dim p) (w : White c) :
    1 + P.dim.choose 2 ≤ dimOn c p ((polytopeGraph P).neighborFinset w.val) := by
  let C := cubicalFacetCover P hc hd c
  obtain ⟨f, hw⟩ := vertex_in_facet P (by omega) w.val
  have hfull : Induced C := fun _ _ hb hz => ⟨hb, hz⟩
  apply sector_lower C hs (by omega) hfull f w hw (hc.sector_card hd f w hw)
  · intro a
    exact change_count (hc.facet_black_degree P hd c f a)
  · intro y hy
    let T := (sector C f w).filter fun a => (polytopeGraph P).Adj y.val.val a.val.val
    let a (u : T) := u.val.val.val
    have hi : Function.Injective a :=
      fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
    rw [← Fintype.card_coe]
    exact hc.facet_common_le_two hd f w.val y.val.val
      (fun h => hy (Subtype.ext h.symm)) hw y.property a hi (fun u => u.val.property)
      (fun u => (mem_sector _ _ _ _).mp (Finset.mem_filter.mp u.property).1)
      (fun u => (Finset.mem_filter.mp u.property).2)

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
