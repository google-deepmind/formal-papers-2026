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

public import Papers.arxiv_2612_40165.Equality.Subcomplex

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Recovering labels from a subcomplex

The cube's vertices give labels. Every side has the required vertex
set by downward closure and is therefore precisely the convex hull of
those labels. The image of the subcomplex is the union of the lower
intervals of these sides.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry.BoundaryCopy

open ConvexPolytope CubeFrame

variable {n k : ℕ} {P : ConvexPolytope n} (T : BoundaryCopy P (standardCube k)) (hk : 1 ≤ k)

theorem cube_dimension (hk : 1 ≤ k) : (standardCube k).dim = k :=
  ipercubo_isFullDim k hk

theorem cube_positive (hk : 1 ≤ k) : 1 ≤ (standardCube k).dim := by
  rwa [cube_dimension hk]

/-- Read the vertices of a boundary embedding in the standard cube coordinates. -/
def labels (s : Label k) : VertexType P :=
  T.vertex (cube_positive hk) (cubeVertexEquiv k (bitEquiv k s))

theorem labels_injective : Function.Injective (T.labels hk) :=
  (T.vertex_injective (cube_positive hk)).comp ((cubeVertexEquiv k).injective.comp
    (bitEquiv k).injective)

/-- The geometric vertex frame of a given boundary subcomplex. -/
def frame (T : BoundaryCopy P (standardCube k)) (hk : 1 ≤ k) : CubeFrame n k :=
  ofLabels (T.labels hk) (T.labels_injective hk)

/-- The proper cube face obtained by fixing one bit. -/
def sideFace (i : Fin k) (b : Bool) : ProperFaces (standardCube k) :=
  ⟨(cubeSide k hk i b).val, by have := (cubeSide k hk i b).property; omega⟩

theorem side_vertices (i : Fin k) (b : Bool) (a : VertexType P) :
    a.val ∈ (T.embed (sideFace hk i b)).val ↔
      ∃ s, bit s i = b ∧ T.labels hk s = a := by
  rw [T.vertices (cube_positive hk)]
  rw [(cubeVertexEquiv k).surjective.exists, (bitEquiv k).surjective.exists]
  apply exists_congr
  intro s
  change vertIper (bit s) ∈ (cubeSide k hk i b).val.val ∧ _ ↔ _
  rw [mem_cubeSide]
  rfl

theorem isBoundary : (T.frame hk).IsBoundary P := by
  apply boundary_of_vertex_sets
  intro i b
  refine ⟨_, (T.embed (sideFace hk i b)).property, ?_, T.side_vertices hk i b⟩
  rw [T.dimension]
  have h := (cubeSide k hk i b).property.trans (cube_dimension hk)
  change faceDim (cubeSide k hk i b).val.val = k - 1
  omega

theorem side_image (i : Fin k) (b : Bool) :
    (T.embed (sideFace hk i b)).val = (T.frame hk).side i b := by
  apply (faceVertices_eq_iff _ (T.embed _).property ((T.isBoundary hk).face i b)).mp
  ext a
  rw [mem_faceVertices, mem_faceVertices, T.side_vertices, (T.isBoundary hk).vertex_mem_side _ _
    a.property]
  apply exists_congr
  intro s
  exact and_congr_right fun _ => ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩

theorem range_iff_side (G : FaceType P) :
    G ∈ Set.range T.embed ↔ ∃ i b, G.val ⊆ (T.frame hk).side i b := by
  constructor
  · rintro ⟨F, rfl⟩
    obtain ⟨K, hK, hdK, hFK⟩ := face_contained_in_facet _ F.val.property F.property
    obtain ⟨i, b, he⟩ := exists_cubeSide k hk ⟨⟨K, hK⟩, hdK⟩
    refine ⟨i, b, ?_⟩
    rw [← T.side_image]
    apply T.embed.monotone
    change F.val.val ⊆ (cubeSide k hk i b).val.val
    rwa [← he]
  · rintro ⟨i, b, hu⟩
    rw [← T.side_image hk i b] at hu
    exact T.closed _ _ hu

end PolytopeGeometry.BoundaryCopy

end
end Papers.arxiv_2612_40165
