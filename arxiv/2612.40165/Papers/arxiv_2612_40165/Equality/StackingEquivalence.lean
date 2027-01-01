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

public import Papers.arxiv_2612_40165.Equality.GeometricFaces
public import Papers.arxiv_2612_40165.Equality.CubePiece
public import Papers.arxiv_2612_40165.Stacking.Sharpness

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Equivalence of the two notions of stacking

The geometric operation in Section 2 gives the ordinary face-poset
operation. Conversely, in the range of the equality characterization,
a polytope with that stacked face poset admits an actual sequence of
convex unions in its original realization. We recover the sequence from
the separating cubes, without imposing any realization data on a
face-poset isomorphism.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P Q R : ConvexPolytope n}

/-- One step of geometric stacking induces the prescribed face order. -/
theorem CubeStacking.facet_stacking (S : CubeStacking P Q R) :
    Nonempty (FacetStacking P R) := by
  let A : FacetType P := ⟨⟨S.glued, S.old⟩, S.old_dim⟩
  let D : FacetType Q := ⟨⟨S.glued, S.attached⟩, S.attached_dim⟩
  have hc : CombinatoriallyEquivalent Q (standardCube Q.dim) := by
    rw [S.dim_cube]
    exact S.cube
  have hp := prism_of_cube D (by have := S.attached_dim; omega) hc
  obtain ⟨e, he⟩ := prism_shared A.val D.val rfl hp
  let G : PrismAttachment P Q R :=
    ⟨A, e, he, S.meet, fun _ => S.proper_faces⟩
  exact ⟨G.stacking⟩

theorem GeometricallyStacked.isStackedCubical (h : GeometricallyStacked P) :
    IsStackedCubical P := by
  induction h with
  | cube P hd he => exact .cube P hd he
  | stack _ s ih =>
    obtain ⟨S⟩ := s.facet_stacking
    exact .stack ih S

namespace CubeFrame.Section

variable {B : CubeFrame n k} {H : CutPlane n}

theorem facets_remain (h : Section P B H) (hm : B.Missing P) :
    FacetsRemain h.piece P B.body := by
  intro F hf hd hn
  have hp := (proper_iff_smaller_dim hf).mpr (by omega)
  exact ⟨h.transfer hf hp hn, hd.trans (h.full_dim hm)⟩

/-- The selected cube is attached by the literal union in Section 2. -/
def geometricStep (h : Section P B H) (hm : B.Missing P)
    (hc : CombinatoriallyEquivalent h.piece (standardCube P.dim)) :
    CubeStacking h.flip.piece h.piece P where
  glued := B.body
  old := h.flip.exposed
  old_dim := by rw [h.dim, h.codim, h.flip.full_dim hm]
  attached := h.exposed
  attached_dim := by rw [h.dim, h.codim, h.full_dim hm]
  cube := by rw [h.flip.full_dim hm]; exact hc
  meet := (Set.inter_comm _ _).trans h.inter_eq
  union := Set.Subset.antisymm (Set.union_subset h.flip.subset h.subset)
    (fun _ hx => (h.pieces_cover hx).symm)
  keep_old := h.flip.facets_remain hm
  keep_cube := h.facets_remain hm

end CubeFrame.Section

/-- A sharp realization is itself obtainable by successive convex stackings. -/
theorem SharpEdge.geometrically_stacked (hs : SharpEdge P) (hc : IsCubical P)
    (hd : 4 ≤ P.dim) : GeometricallyStacked P := by
  induction hv : P.vertices.card using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    rcases hs.cube_or_cube_piece hc hd with he | ⟨k, B, hm, H, h, hcube⟩
    · exact .cube P (by omega : 1 ≤ P.dim) he
    have hk := h.codim
    have he := h.flip.full_dim hm
    have ht := (h.flip.smaller hm).trans_eq hv
    exact .stack (ih _ ht (h.flip.sharp hc hm hd hs) (h.flip.cubical hc hm (by omega))
      (by omega) rfl) (h.geometricStep hm hcube)

/-- In dimensions covered by the characterization, the face-order
definition and Section 2 agree for the given polytope. -/
theorem stacked_iff_geometrically_stacked (hd : 4 ≤ P.dim) :
    IsStackedCubical P ↔ GeometricallyStacked P :=
  ⟨fun h => SharpEdge.geometrically_stacked (h.edge_equality (by omega))
      (h.isCubical (by omega)) hd,
    GeometricallyStacked.isStackedCubical⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
