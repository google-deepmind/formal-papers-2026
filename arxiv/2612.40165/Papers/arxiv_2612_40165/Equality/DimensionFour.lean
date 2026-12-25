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

public import Papers.arxiv_2612_40165.Equality.FirstNeighborhood
public import Papers.arxiv_2612_40165.Simplicial.RidgeCount

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The exceptional local argument for a four-polytope

Four-cycles now give genuine squares of the polytope. The two
opposite white stars therefore determine the entire motion, and the
second neighbourhood has dimension eight for the reverse colouring.
These are the two geometric inputs to the dimension-four count.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite Cubical.Four

variable {n : ℕ} {P : ConvexPolytope n}

theorem SharpEdge.square_determination (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) {c : (polytopeGraph P).Coloring Bool}
    {p : White c → Fin P.dim → ℝ}
    (hs : SharpSystem (cubicalFacetCover P hc (by omega) c) P.dim p) :
    SquareDetermination c p := by
  intro w x hne ht
  have hd3 : 3 ≤ P.dim := by omega
  have hne' : w.val ≠ x.val := fun h => hne (Subtype.ext h)
  obtain ⟨F, he⟩ := h.opposite_face hc (by omega) hne' ht.ge
  obtain ⟨K, hK, hdK, hFK⟩ := face_contained_in_facet P F.val.property
    (by rw [F.property.1]; omega)
  let f : FacetType P := ⟨⟨K, hK⟩, hdK⟩
  have hx : x.val.val ∈ K := hFK (he ▸ (hc.squareCorners hd3 w.val F).opposite_mem)
  have hcB := (hc.facet_color_cards P hd3 c f).1
  have hw := hc.sector_card hd3 f w (hFK F.property.2)
  have hx' := hc.sector_card hd3 f x hx
  rw [show 2 ^ (P.dim - 2) = 4 by rw [hd]; decide] at hcB
  rw [show P.dim - 1 = 3 by omega] at hw hx'
  exact vanishes_of_two_stars (cubicalFacetCover P hc hd3 c) (f := f) hs hcB hw hx' ht.le

theorem SharpEdge.reversed_projection (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) {c : (polytopeGraph P).Coloring Bool} (w : White c) :
    let G := polytopeGraph P
    8 + ∑ q, (inward G w.val q - 1) ≤ 4 * (second G w.val).card := by
  have hd3 : 3 ≤ P.dim := by omega
  obtain ⟨p, hs⟩ := (h.colour hc (by omega) (swapColoring c)).system hc (by omega)
  obtain ⟨f, hw⟩ := vertex_in_facet P (by omega) w.val
  apply Cubical.Four.reversed_projection (cubicalFacetCover P hc hd3 (swapColoring c))
    (f := f) hd hs
  · intro a ha
    change Bool.not (c a) = false
    rw [second_white w ha]
    rfl
  · intro a ha
    let x := swappedBlackEquiv c a
    have hcB := (hc.facet_color_cards P hd3 c f).1
    have hw' := hc.sector_card hd3 f w hw
    have hx := hc.sector_card hd3 f x ha
    rw [show 2 ^ (P.dim - 2) = 4 by rw [hd]; decide] at hcB
    rw [show P.dim - 1 = 3 by omega] at hw' hx
    exact intersection_nonempty (cubicalFacetCover P hc hd3 c) (f := f) hcB hw' hx

theorem SharpEdge.good_count (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (v : VertexType P) :
    3 * (polytopeGraph P).degree v ≤ (good (polytopeGraph P) v).card + 8 := by
  obtain ⟨c, hv⟩ := hc.white_at (by omega) v
  have hm := dim_le_degree P (by omega) v
  exact Cubical.Four.good_count _ (h.internal_counts hc hd) (h.pair_bound hc (by omega))
    v (by omega) (h.reversed_projection hc hd (⟨v, hv⟩ : White c))

theorem SharpEdge.good_triple (h : SharpEdge P) (hc : IsCubical P) (hd : P.dim = 4)
    {v q : VertexType P} (hg : q ∈ good (polytopeGraph P) v) :
    Nonempty (CubeTriple (polytopeGraph P) v q) := by
  obtain ⟨c, hv⟩ := hc.white_at (by omega) v
  let w : White c := ⟨v, hv⟩
  have hb := h.pair_bound hc (by omega)
  obtain ⟨p, hs⟩ := (h.colour hc (by omega) c).system hc (by omega)
  have he := (hc.first_neighborhood (by omega) hs w).2.1
  apply cubeTriple_of_good hb hg
  apply inward_le_three hd hs.independent hs.pins (h.square_determination hc hd hs) hb w _ hg
  rw [he, hs.rank]
  exact (show 1 + P.dim.choose 2 < 2 ^ (P.dim - 1) by rw [hd]; decide)

/-- Three edges per triangle, each counted twice, in a simplicial 3-polytope. -/
theorem IsSimplicial.triangle_incidence (hs : IsSimplicial P) (hd : P.dim = 3) :
    3 * faceNumber P 2 = 2 * faceNumber P 1 := by
  have h := (boundaryFacets_ridgeDegreeTwo P hs (by omega)).ridge_incidence
    (by omega : 0 < P.dim) (boundaryFacets_pure P hs)
  rw [boundaryFacets_card_eq_faceNumber P hs (by omega), hd] at h
  rw [← faces_boundary_card P hs 1 (by omega)]
  exact h

theorem SharpEdge.facet_count_four (h : SharpEdge P) (hc : IsCubical P)
    (hd : P.dim = 4) (v : VertexType P) :
    incidentFaceNumber P v 3 + 4 = 2 * (polytopeGraph P).degree v := by
  obtain ⟨D⟩ := esiste_datiFetta P v.property (by omega : 1 ≤ P.dim)
  have hD := D.politopo_dim_add_one (by omega)
  have ht := (D.isSimplicial_of_cubical hc (by omega)).triangle_incidence (by omega)
  rw [D.faceNumber_eq_incidentFaceNumber, D.faceNumber_eq_incidentFaceNumber] at ht
  have he := h.squares_eq hc (by omega) v
  rw [hd] at he
  change 3 * incidentFaceNumber P v 3 = 2 * incidentFaceNumber P v 2 at ht
  change 3 * (polytopeGraph P).degree v = incidentFaceNumber P v 2 + 6 at he
  omega

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
