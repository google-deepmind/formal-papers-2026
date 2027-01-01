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

public import Papers.arxiv_2612_40165.Equality.MissingFacet
public import Papers.arxiv_2612_40165.Equality.GeometricStack

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A copy of the boundary complex in the face poset

A subcomplex is specified by an order embedding of the proper nonempty
faces with downward closed image. Rank preservation and the induced
vertex map follow from this specification. No dimensions are assumed
for individual image faces.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n m k : ℕ} {P : ConvexPolytope n} {Q : ConvexPolytope m}

/-- The nonempty proper faces, ordered by inclusion. -/
abbrev ProperFaces (Q : ConvexPolytope m) := {F : FaceType Q // faceDim F.val < Q.dim}

/-- A subcomplex of the nonempty face poset isomorphic to the boundary of `Q`. -/
structure BoundaryCopy (P : ConvexPolytope n) (Q : ConvexPolytope m) where
  /-- The order embedding of the proper nonempty faces. -/
  embed : ProperFaces Q ↪o FaceType P
  /-- Every ambient subface of an image face also belongs to the image. -/
  closed : ∀ F G, G ≤ embed F → ∃ K, embed K = G

namespace BoundaryCopy

variable (T : BoundaryCopy P Q)

/-- A missing facet in the face-poset language of the manuscript. -/
def Missing (T : BoundaryCopy P Q) : Prop :=
  ¬∃ A : FacetType P, ∀ G : FaceType P, G ∈ Set.range T.embed ↔ G < A.val

theorem dimension (F : ProperFaces Q) : faceDim (T.embed F).val = faceDim F.val.val := by
  induction ht : faceDim F.val.val using Nat.strong_induction_on generalizing F with
  | ind r ih =>
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨G, hG, he⟩ := face_has_predecessor P (T.embed F) (by omega)
      obtain ⟨H, rfl⟩ := T.closed F G hG.le
      have hh := faceDim_lt_of_ssubset Q H.val.property F.val.property
        (show H < F from T.embed.lt_iff_lt.mp hG)
      have := ih _ (hh.trans_eq ht) H rfl
      omega
    · by_cases hr : r = 0
      · omega
      obtain ⟨G, hG, he⟩ := face_has_predecessor Q F.val (by omega)
      have hl := faceDim_lt_of_ssubset Q G.property F.val.property hG
      let H : ProperFaces Q := ⟨G, hl.trans F.property⟩
      have hH := ih _ (hl.trans_eq ht) H rfl
      have hlu := faceDim_lt_of_ssubset P (T.embed H).property (T.embed F).property
        (T.embed.lt_iff_lt.mpr (show H < F from hG))
      change faceDim (T.embed H).val = faceDim G.val at hH
      omega

/-- View a vertex as a proper face of a positive-dimensional polytope. -/
def pointFace (hd : 1 ≤ Q.dim) (v : VertexType Q) : ProperFaces Q :=
  ⟨(vertexZeroFace Q v).val, by rw [(vertexZeroFace Q v).property]; exact hd⟩

/-- The ambient vertex given by the image of a singleton face. -/
def vertex (hd : 1 ≤ Q.dim) (v : VertexType Q) : VertexType P :=
  (vertexFaceEquiv P).symm ⟨T.embed (pointFace hd v),
    (T.dimension _).trans (vertexZeroFace Q v).property⟩

theorem point_image (hd : 1 ≤ Q.dim) (v : VertexType Q) :
    (T.embed (pointFace hd v)).val = {(T.vertex hd v).val} := by
  have he := (vertexFaceEquiv P).apply_symm_apply
    ⟨T.embed (pointFace hd v), (T.dimension _).trans (vertexZeroFace Q v).property⟩
  exact (congrArg (fun F : ZeroFaceType P => F.val.val) he).symm

theorem vertex_injective (hd : 1 ≤ Q.dim) : Function.Injective (T.vertex hd) := by
  intro u v he
  have hp : T.embed (pointFace hd u) = T.embed (pointFace hd v) := by
    apply Subtype.ext
    rw [T.point_image, T.point_image, he]
  exact (vertexZeroFace_bijective Q).1 (Subtype.ext
    (congrArg (fun F : ProperFaces Q => F.val) (T.embed.injective hp)))

theorem vertex_incidence (hd : 1 ≤ Q.dim) (F : ProperFaces Q) (v : VertexType Q) :
    (T.vertex hd v).val ∈ (T.embed F).val ↔ v.val ∈ F.val.val := by
  rw [← Set.singleton_subset_iff, ← T.point_image]
  change T.embed (pointFace hd v) ≤ T.embed F ↔ _
  rw [T.embed.le_iff_le]
  exact Set.singleton_subset_iff

theorem vertices (hd : 1 ≤ Q.dim) (F : ProperFaces Q) (a : VertexType P) :
    a.val ∈ (T.embed F).val ↔ ∃ v, v.val ∈ F.val.val ∧ T.vertex hd v = a := by
  constructor
  · intro ha
    obtain ⟨G, hG⟩ := T.closed F (vertexZeroFace P a).val (Set.singleton_subset_iff.mpr ha)
    have hz : faceDim G.val.val = 0 := by
      rw [← T.dimension G, hG, (vertexZeroFace P a).property]
    obtain ⟨v, hv⟩ := (vertexZeroFace_bijective Q).2 ⟨G.val, hz⟩
    have hg : pointFace hd v = G := Subtype.ext (congrArg (fun K : ZeroFaceType Q => K.val) hv)
    have he : T.vertex hd v = a := by
      apply Subtype.ext
      apply Set.singleton_injective
      rw [← T.point_image, hg, hG]
      rfl
    exact ⟨v, (T.vertex_incidence hd F v).mp (he.symm ▸ ha), he⟩
  · rintro ⟨v, hv, rfl⟩
    exact (T.vertex_incidence hd F v).mpr hv

end BoundaryCopy
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
