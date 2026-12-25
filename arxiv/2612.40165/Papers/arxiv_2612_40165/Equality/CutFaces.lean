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

public import Papers.arxiv_2612_40165.Equality.Section

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Faces of the separating cube

An exposed face restricts to any smaller polytope that meets it.
Conversely, every proper face of the separating cube is an original
face, since each lies in one of the prescribed sides.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P Q : ConvexPolytope n} {F : Set (E n)}

/-- A subcollection of vertices spans a polytope with exactly those vertices. -/
def ofVertexSubset (P : ConvexPolytope n) (S : Finset (E n)) (h : S ⊆ P.vertices)
    (hne : S.Nonempty) : ConvexPolytope n where
  vertices := S
  vertices_nonempty := hne
  vertices_eq_extremePoints := by
    refine Set.Subset.antisymm ?_ extremePoints_convexHull_subset
    intro x hx
    have hu : convexHull ℝ (S : Set (E n)) ⊆ P.toSet :=
      convexHull_mono (Finset.coe_subset.mpr h)
    have hv : x ∈ (P.vertices : Set (E n)) := h hx
    rw [P.vertices_eq_extremePoints] at hv
    exact inter_extremePoints_subset_extremePoints_of_subset hu
      ⟨subset_convexHull ℝ _ hx, hv⟩

theorem polytope_eq_of_toSet_eq (e : P.toSet = Q.toSet) : P = Q := by
  have he : P.vertices = Q.vertices := by
    apply Finset.coe_injective
    rw [P.vertices_eq_extremePoints, Q.vertices_eq_extremePoints]
    exact congrArg (Set.extremePoints ℝ) e
  cases P
  cases Q
  cases he
  rfl

theorem trace_face (hf : P.IsFace F) (hu : Q.toSet ⊆ P.toSet)
    (hne : (F ∩ Q.toSet).Nonempty) : Q.IsFace (F ∩ Q.toSet) := by
  obtain ⟨x, hx, hq⟩ := hne
  obtain ⟨f, hm, he⟩ := face_functional hf hx
  refine face_of_functional (show x ∈ F ∩ Q.toSet from ⟨hx, hq⟩)
    Set.inter_subset_right f (fun y hy => hm y (hu hy)) ?_
  intro y hy
  exact (and_iff_left hy).trans (he y (hu hy))

theorem face_in_smaller (hf : P.IsFace F) (hu : Q.toSet ⊆ P.toSet) (hs : F ⊆ Q.toSet) :
    Q.IsFace F := by
  rw [← Set.inter_eq_self_of_subset_left hs]
  exact trace_face hf hu (by rw [Set.inter_eq_self_of_subset_left hs]; exact hf.2)

namespace CubeFrame.Section

variable {B : CubeFrame n k} {H : CutPlane n} (h : Section P B H)

/-- The polytope of the section, in the same ambient space. -/
def middle (h : Section P B H) : ConvexPolytope n :=
  ofVertexSubset P B.points h.boundary.points_subset ⟨B.x ∅, (B.mem_points _).mpr ⟨∅, rfl⟩⟩

theorem middle_boundary (h : Section P B H) : B.IsBoundary h.middle where
  vertices s := (B.mem_points _).mpr ⟨s, rfl⟩
  face i b := face_in_smaller (h.boundary.face i b) h.boundary.body_subset
    (B.side_subset i b)
  dim := h.boundary.dim

theorem middle_cube (h : Section P B H) (hk : 1 ≤ k) :
    CombinatoriallyEquivalent h.middle (standardCube k) :=
  h.middle_boundary.cube h.dim hk

theorem middle_proper (h : Section P B H) (hf : h.middle.IsFace F)
    (hp : F ⊂ B.body) : P.IsFace F := by
  obtain ⟨i, b, hi⟩ := h.middle_boundary.proper_in_side h.dim hf hp
  have hs := h.boundary.face i b
  apply isFace_of_facePolytope P hs
  have he := facePolytope_toSet P hs
  apply face_in_smaller hf
  · rw [he]
    exact B.side_subset i b
  · rwa [he]

end CubeFrame.Section

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
