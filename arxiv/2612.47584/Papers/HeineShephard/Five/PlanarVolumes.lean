/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.Triangles

/-!
# Areas of the two triangles and the square-thickened bases

Both triangles have area h. Their mixed area exceeds h by h/2. Adding
the same square to the two triangles preserves that difference.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarEdges PlanarExtrusion PlanarMixedForm PolytopeGeometry
open BodySupport Set MeasureTheory PlanarCorner

variable {h : ℝ}

/-- The common square added to the triangles. -/
def square : ConvexBody Plane where
  carrier := Icc (-1) 1 ×ˢ Icc (-1) 1
  convex' := (convex_Icc _ _).prod (convex_Icc _ _)
  isCompact' := isCompact_Icc.prod isCompact_Icc
  nonempty' := ⟨(0, 0), by simp only [Set.mem_prod]; norm_num⟩

theorem square_finite : IsFiniteHull (square : Set Plane) := by
  let S : Set ℝ := {-1, 1}
  have hs : S.Finite := (Set.finite_singleton _).insert _
  refine ⟨S ×ˢ S, hs.prod hs, ?_⟩
  rw [convexHull_prod, show convexHull ℝ S = Icc (-1) 1 by
    rw [show S = {-1, 1} from rfl, convexHull_pair, segment_eq_Icc (by norm_num)]]
  rfl

theorem square_interior : (0 : Plane) ∈ interior (square : Set Plane) := by
  change (0 : Plane) ∈ interior (Icc (-1) 1 ×ˢ Icc (-1) 1)
  rw [interior_prod_eq, interior_Icc]
  norm_num [Set.mem_prod]

theorem area_square : volume.real (square : Set Plane) = 4 := by
  change volume.real (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = _
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  norm_num [Real.volume_Icc]

theorem square_support (u : Plane →L[ℝ] ℝ) :
    support square u = |u (1, 0)| + |u (0, 1)| := by
  have he (r : ℝ) : ∃ t ∈ Icc (-1 : ℝ) 1, t * r = |r| := by
    rcases le_total 0 r with hr | hr
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg hr]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos hr]⟩
  have hu (r : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : t * r ≤ |r| :=
    (le_abs_self _).trans (by rw [abs_mul]
                              exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht))
  refine le_antisymm (support_le _ _ fun x hx => ?_) ?_
  · rw [functional_coordinates]
    exact add_le_add (hu _ hx.1) (hu _ hx.2)
  · obtain ⟨a, ha, ha'⟩ := he (u (1, 0))
    obtain ⟨b, hb, hb'⟩ := he (u (0, 1))
    have h' := le_support square u (show (a, b) ∈ square from ⟨ha, hb⟩)
    rwa [functional_coordinates u (a, b), ha', hb'] at h'

theorem triangle_zero (h : ℝ) (e : Plane) :
    (0 : Plane) ∈ triangle (h, -2) e (-2 * h, 4) := by
  rw [triangle, mem_translateBody]
  refine ⟨(0, 1 / 2), by norm_num [mem_unitTriangle], ?_⟩
  change (0 : ℝ) • e + (1 / 2 : ℝ) • ((-2 * h, 4) : Plane) = _
  ext <;> simp
  ring

/-- Areas and mixed area, before adding the square. -/
theorem triangle_areas (hh : 0 < h) :
    volume.real (T₀ h : Set Plane) = h ∧ volume.real (T₁ h : Set Plane) = h ∧
      2 * mixedArea volume (T₀ h) (T₁ h) = 3 * h := by
  have h₀ := mixed_T₀ hh (T₀ h)
  have h₁ := mixed_T₁ hh (T₁ h)
  have h₂ := mixed_T₁ hh (T₀ h)
  rw [mixedArea_diagonal _ plane_finrank] at h₀ h₁
  simp only [T₀, neg_mul, smul_add, neg_add_rev, triangle_support, add_apply, neg_apply,
    smul_apply, q_apply, mul_neg, smul_eq_mul, p_apply, mul_one, zero_add, mul_zero,
    neg_zero, add_zero, neg_neg, le_sup_left, sup_of_le_right, T₁] at h₀ h₁ h₂
  unfold T₀ T₁
  exact ⟨by clear h₁ h₂; grind, by clear h₀ h₂; grind, by clear h₀ h₁; grind⟩

theorem square_mixed (hh : 0 < h) :
    mixedArea volume square (T₀ h) = 4 + 2 * h ∧
      mixedArea volume square (T₁ h) = 4 + 2 * h := by
  have h₀ := mixed_T₀ hh square
  have h₁ := mixed_T₁ hh square
  norm_num [square_support, abs_of_pos hh] at h₀ h₁
  constructor <;> linarith

/-- First square-thickened base. -/
def B₀ (h : ℝ) := square + T₀ h

/-- Second square-thickened base. -/
def B₁ (h : ℝ) := square + T₁ h

/-- Midpoint of the two bases. -/
def mid (h : ℝ) := (1 / 2 : ℝ) • (B₀ h + B₁ h)

/-- The area of the midpoint, also the volume of the prism L. -/
def a (h : ℝ) := 12 + 21 * h / 4

/-- The excess in the area of the midpoint. -/
def b (h : ℝ) := h / 4

theorem base_areas (hh : 0 < h) :
    volume.real (B₀ h : Set Plane) = a h - b h ∧
      volume.real (B₁ h : Set Plane) = a h - b h ∧
      mixedArea volume (B₀ h) (B₁ h) = a h + b h := by
  obtain ⟨h₀, h₁, h₂⟩ := triangle_areas hh
  obtain ⟨hu, hv⟩ := square_mixed hh
  unfold B₀ B₁ a b
  rw [area_add _ plane_finrank, area_add _ plane_finrank, mixedArea_add_left,
    mixedArea_add_right, mixedArea_add_right, mixedArea_diagonal _ plane_finrank,
    mixedArea_symm volume (T₀ h) square]
  constructor
  · linarith [area_square]
  constructor <;> linarith [area_square]

theorem mid_areas (hh : 0 < h) :
    volume.real (mid h : Set Plane) = a h ∧
      mixedArea volume (B₀ h) (mid h) = a h ∧ mixedArea volume (B₁ h) (mid h) = a h := by
  obtain ⟨h₀, h₁, h₂⟩ := base_areas hh
  have ht : 0 ≤ (1 / 2 : ℝ) := by norm_num
  rw [← mixedArea_diagonal _ plane_finrank]
  simp only [mid, mixedArea_smul_left _ _ _ ht, mixedArea_smul_right _ _ _ ht,
    area_add _ plane_finrank, mixedArea_add_right, mixedArea_symm volume (B₁ h) (B₀ h),
    mixedArea_diagonal _ plane_finrank, h₀, h₁, h₂]
  exact ⟨by ring, by ring, by ring⟩

end Papers.HeineShephard.Comparison.Sharp

end
