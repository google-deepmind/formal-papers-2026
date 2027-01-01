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

public import Papers.arxiv_2612_40165.Equality.AttachmentIso

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Geometric stacking as in Section 2

All three polytopes live in the same ambient space. The new polytope is
the literal union, so convexity is part of the geometric statement. We
only require survival of facets other than the glued facet. Survival of
the remaining faces and the full face-poset description are consequences.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P Q R : ConvexPolytope n} {F G : Set (E n)}

theorem proper_iff_smaller_dim (hf : P.IsFace F) :
    F ⊂ P.toSet ↔ faceDim F < P.dim :=
  ⟨faceDim_lt_of_ssubset P hf (toSet_isFace P), fun ht =>
    hf.1.isExtreme.subset.ssubset_of_ne fun he => ht.ne (congrArg faceDim he)⟩

/-- Every old facet except `F` remains a facet of the union. -/
def FacetsRemain (P R : ConvexPolytope n) (F : Set (E n)) : Prop :=
  ∀ G, P.IsFace G → faceDim G + 1 = P.dim → G ≠ F → R.IsFace G ∧ faceDim G + 1 = R.dim

/-- Section 2, the geometric operation of stacking a cube on a facet. -/
structure CubeStacking (P Q R : ConvexPolytope n) where
  /-- The geometric gluing face. -/
  glued : Set (E n)
  /-- The gluing face is exposed in the old polytope. -/
  old : P.IsFace glued
  /-- It has codimension one in the old polytope. -/
  old_dim : faceDim glued + 1 = P.dim
  /-- The same face is exposed in the attached polytope. -/
  attached : Q.IsFace glued
  /-- It has codimension one in the attached polytope. -/
  attached_dim : faceDim glued + 1 = Q.dim
  /-- The attached polytope has the face poset of a cube of the original dimension. -/
  cube : CombinatoriallyEquivalent Q (standardCube P.dim)
  /-- The two pieces have exactly the gluing face in common. -/
  meet : P.toSet ∩ Q.toSet = glued
  /-- Their union is the full convex polytope after stacking. -/
  union : P.toSet ∪ Q.toSet = R.toSet
  /-- Every other old facet remains a facet. -/
  keep_old : FacetsRemain P R glued
  /-- Every other facet of the attached cube remains a facet. -/
  keep_cube : FacetsRemain Q R glued

/-- A convex construction sequence in a fixed ambient space. -/
inductive GeometricallyStacked : ConvexPolytope n → Prop
  | cube {d : ℕ} (P : ConvexPolytope n) (hd : 1 ≤ d)
      (h : CombinatoriallyEquivalent P (standardCube d)) : GeometricallyStacked P
  | stack {P Q R : ConvexPolytope n} (hp : GeometricallyStacked P)
      (s : CubeStacking P Q R) : GeometricallyStacked R

theorem facet_excludes_vertex (hf : P.IsFace F) (hd : faceDim F + 1 = P.dim) :
    ∃ x ∈ P.vertices, x ∉ F := by
  by_contra! h
  have he : F = P.toSet :=
    Set.Subset.antisymm hf.1.isExtreme.subset (convexHull_min (fun _ hx => h _ hx)
      (hf.1.convex (convex_convexHull ℝ _)))
  have ht : faceDim F = P.dim := congrArg faceDim he
  omega

theorem FacetsRemain.dim (keep : FacetsRemain P R F) (hf : P.IsFace F)
    (hd : faceDim F + 1 = P.dim) : P.dim = R.dim := by
  obtain ⟨x, hx, hn⟩ := facet_excludes_vertex hf hd
  obtain ⟨G, hG, hdG, hu⟩ := face_contained_in_facet P (vertex_isFace P hx)
    (by rw [faceDim_singleton]; omega)
  have he : G ≠ F := fun he => hn (he ▸ hu (Set.mem_singleton x))
  exact hdG.symm.trans (keep G hG hdG he).2

theorem FacetsRemain.other_facet (hf : P.IsFace F) (hd : faceDim F + 1 = P.dim)
    (hg : P.IsFace G) (hp : G ⊂ P.toSet) (hn : G ≠ F) :
    ∃ A : FacetType P, G ⊆ A.val.val ∧ A.val.val ≠ F := by
  by_cases hu : F ⊆ G
  · have hlt := faceDim_lt_of_ssubset P hf hg (hu.ssubset_of_ne hn.symm)
    have := (proper_iff_smaller_dim hg).mp hp
    omega
  obtain ⟨x, hx, ht⟩ := Set.not_subset.mp hu
  obtain ⟨A, hA, hxA⟩ := facet_separating_face P hg (hf.1.isExtreme.subset hx) ht
  exact ⟨A, hA, fun he => hxA (he.symm ▸ hx)⟩

theorem FacetsRemain.proper (keep : FacetsRemain P R F) (hf : P.IsFace F)
    (hd : faceDim F + 1 = P.dim) (hg : P.IsFace G) (hp : G ⊂ P.toSet) (hn : G ≠ F) :
    R.IsFace G ∧ G ⊂ R.toSet := by
  obtain ⟨A, hA, ha⟩ := FacetsRemain.other_facet hf hd hg hp hn
  have hs := (keep _ A.val.property A.property ha).1
  have hr := common_face A.val.property hs hg hA
  exact ⟨hr, (proper_iff_smaller_dim hr).mpr (((proper_iff_smaller_dim hg).mp hp).trans_eq
    (keep.dim hf hd))⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
