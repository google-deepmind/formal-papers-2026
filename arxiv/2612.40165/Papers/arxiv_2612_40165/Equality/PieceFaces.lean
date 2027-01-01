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

public import Papers.arxiv_2612_40165.Equality.Pieces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The boundary after cutting

A support functional attaining its maximum strictly on one side also
supports the full polytope. There is only one possible new proper face,
the separating cube itself. In particular both pieces are cubical.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n} {F : Set (E n)} {x : E n}

namespace CubeFrame.Section

variable {B : CubeFrame n k} {H : CutPlane n}

theorem extend_max (h : Section P B H) (hx : x ∈ h.piece.toSet) (hxl : H.f x < H.c)
    (g : E n →L[ℝ] ℝ) (hg : ∀ y ∈ h.piece.toSet, g y ≤ g x) :
    ∀ y ∈ P.toSet, g y ≤ g x := by
  intro y hy
  rcases le_or_gt (H.f y) H.c with hyl | hyr
  · exact hg _ ((h.mem_piece _).mpr ⟨hy, hyl⟩)
  obtain ⟨z, hz, he⟩ := CutPlane.crossing hxl hyr
  have hzP := (convex_convexHull ℝ (P.vertices : Set (E n))).openSegment_subset
    (h.subset hx) hy hz
  have hgz := hg z (h.body_subset ((h.eq _ hzP).mpr he))
  exact le_of_not_gt fun hgy => hgz.not_gt (strict_on_openSegment hz g hgy)

theorem transfer_strict (h : Section P B H) (hf : h.piece.IsFace F)
    (hp : F ⊂ h.piece.toSet) (hx : x ∈ F) (hxl : H.f x < H.c) : P.IsFace F := by
  obtain ⟨g, hg, he⟩ := face_functional hf hx
  let K := {y ∈ P.toSet | g y = g x}
  have hxK : x ∈ K := ⟨h.subset (hp.1 hx), rfl⟩
  have hK : P.IsFace K := face_of_functional hxK (fun _ hy => hy.1) g
    (h.extend_max (hp.1 hx) hxl g hg) (fun _ hy => and_iff_right hy)
  have hpK : K ⊂ P.toSet := ⟨fun _ hy => hy.1,
    fun hu => hp.2 fun _ hy => (he _ hy).mpr (hu (h.subset hy)).2⟩
  have hdK : faceDim K < P.dim := faceDim_lt_of_ssubset P hK (toSet_isFace P) hpK
  have heq : F = K := by
    refine Set.Subset.antisymm (fun y hy => ⟨h.subset (hp.1 hy), (he y (hp.1 hy)).mp hy⟩) ?_
    intro y hy
    have hyl : H.f y ≤ H.c := le_of_not_gt fun hyr =>
      h.no_crossing hK hdK hxK hy hxl hyr
    exact (he _ ((h.mem_piece _).mpr ⟨hy.1, hyl⟩)).mpr hy.2
  exact heq.symm ▸ hK

/-- All other proper faces survive unchanged. -/
theorem transfer (h : Section P B H) (hf : h.piece.IsFace F) (hp : F ⊂ h.piece.toSet)
    (hn : F ≠ B.body) : P.IsFace F := by
  by_cases hu : F ⊆ B.body
  · exact h.middle_proper (face_in_smaller hf h.body_subset hu) (hu.ssubset_of_ne hn)
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hu
  exact h.transfer_strict hf hp hx (lt_of_le_of_ne (h.half (hp.1 hx))
    fun he => hn ((h.eq _ (h.subset (hp.1 hx))).mpr he))

theorem transfer_lt (h : Section P B H) (hm : B.Missing P)
    (hf : h.piece.IsFace F) (hd : faceDim F < k) : P.IsFace F := by
  apply h.transfer hf
  · apply hf.1.isExtreme.subset.ssubset_of_ne
    intro he
    have hdim : faceDim F = h.piece.dim := congrArg faceDim he
    rw [h.full_dim hm, ← h.codim] at hdim
    omega
  · intro he
    rw [he, h.dim] at hd
    exact (lt_irrefl _ hd)

theorem cubical (h : Section P B H) (hc : IsCubical P) (hm : B.Missing P)
    (hk : 1 ≤ k) : IsCubical h.piece := by
  intro F hf hd
  rw [h.full_dim hm] at hd ⊢
  by_cases he : F = B.body
  · subst F
    have heq : facePolytope h.piece hf = h.middle :=
      polytope_eq_of_toSet_eq (facePolytope_toSet _ hf)
    rw [heq, ← h.codim, Nat.add_sub_cancel]
    exact h.middle_cube hk
  have hp : F ⊂ h.piece.toSet := by
    apply hf.1.isExtreme.subset.ssubset_of_ne
    intro hu
    have hdim : faceDim F = h.piece.dim := congrArg faceDim hu
    rw [h.full_dim hm] at hdim
    omega
  have hF := h.transfer hf hp he
  have heq : facePolytope h.piece hf = facePolytope P hF :=
    polytope_eq_of_toSet_eq ((facePolytope_toSet _ hf).trans (facePolytope_toSet _ hF).symm)
  rw [heq]
  exact hc _ hF hd

end CubeFrame.Section
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
