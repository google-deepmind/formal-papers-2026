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

public import Papers.arxiv_2612_40165.Equality.CutFaces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# No proper face crosses the cut

The intersection with a proper face meeting both open halfspaces would
be a proper face of the separating cube. By transfer it would be an
exposed face of the original polytope, impossible at an interior point
of a crossing segment.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n} {F : Set (E n)} {x y z : E n}

theorem CutPlane.crossing {H : CutPlane n} (hx : H.f x < H.c) (hy : H.c < H.f y) :
    ∃ z ∈ openSegment ℝ x y, H.f z = H.c := by
  have hd : 0 < H.f y - H.f x := sub_pos.mpr (hx.trans hy)
  let a := (H.f y - H.c) / (H.f y - H.f x)
  let b := (H.c - H.f x) / (H.f y - H.f x)
  have ha : 0 < a := div_pos (sub_pos.mpr hy) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hx) hd
  have hab : a + b = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hd.ne']
  refine ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, a, b]
  field_simp
  ring

theorem strict_on_openSegment (hz : z ∈ openSegment ℝ x y)
    (f : E n →L[ℝ] ℝ) (hy : f x < f y) : f x < f z := by
  obtain ⟨a, b, _, hb, hab, rfl⟩ := hz
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
    _ < _ := add_lt_add_right (mul_lt_mul_of_pos_left hy hb) _

namespace CubeFrame.Section

variable {B : CubeFrame n k} {H : CutPlane n}

theorem no_crossing (h : Section P B H) (hf : P.IsFace F) (hp : faceDim F < P.dim)
    (hx : x ∈ F) (hy : y ∈ F) (hxl : H.f x < H.c) (hyr : H.c < H.f y) : False := by
  obtain ⟨z, hz, he⟩ := CutPlane.crossing hxl hyr
  have hzF := (hf.1.convex (convex_convexHull ℝ _)).openSegment_subset hx hy hz
  have hsub := hf.1.isExtreme.subset
  have hzm : z ∈ F ∩ B.body := ⟨hzF, (h.eq _ (hsub hzF)).mpr he⟩
  have hp' : F ∩ B.body ⊂ B.body := by
    refine ⟨Set.inter_subset_right, fun hin => ?_⟩
    have hu : B.body ⊆ (facePolytope P hf).toSet := by
      rw [facePolytope_toSet]
      exact fun _ ht => (hin ht).1
    have hlt := flat_dim_lt hu hzm.2 H.f (fun _ hw => (h.on_body hw).trans he.symm)
      ⟨x, by rwa [facePolytope_toSet], (hxl.trans_eq he.symm).ne⟩
    change faceDim B.body < faceDim (facePolytope P hf).toSet at hlt
    rw [facePolytope_toSet, h.dim] at hlt
    have := h.codim
    omega
  have ht := trace_face (Q := h.middle) hf h.boundary.body_subset ⟨z, hzm⟩
  have hm := h.middle_proper ht hp'
  have hu := hm.1.isExtreme.left_mem_of_mem_openSegment (hsub hx) (hsub hy) hzm hz
  exact hxl.ne (h.on_body hu.2)

theorem one_side (h : Section P B H) (hf : P.IsFace F) (hp : faceDim F < P.dim) :
    F ⊆ H.half ∨ F ⊆ H.flip.half := by
  by_cases hu : F ⊆ H.half
  · exact Or.inl hu
  obtain ⟨y, hy, hyr⟩ := Set.not_subset.mp hu
  right
  intro x hx
  simp only [CutPlane.mem_half, CutPlane.flip_f, CutPlane.flip_c, neg_le_neg_iff]
  exact le_of_not_gt fun hxl => h.no_crossing hf hp hx hy hxl (lt_of_not_ge hyr)

end CubeFrame.Section
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
