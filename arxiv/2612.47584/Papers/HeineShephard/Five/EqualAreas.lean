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

public import Papers.HeineShephard.Five.FixedBox

/-!
# Equalizing the areas of the cut squares

Interpolation with the bounding rectangle multiplies a deficit by
`t²` and the mixed loss by `t`. Despite the square root in the choice
of `t`, the change of mixed volume is linear in the error.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.PlanarInteraction VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner VolumePolynomials.PlanarMixedForm

/-- Interpolation with the rectangle having the same two widths. -/
def rectangleBlend (t : ℝ) (P : ConvexBody Plane) : ConvexBody Plane :=
  t • P + (1 - t) • boundingRectangle P

variable {t u b δ T : ℝ} {A B C : ConvexBody Plane}

theorem rectangleBlend_widths (ht : t ∈ Icc (0 : ℝ) 1) (P : ConvexBody Plane) :
    width (rectangleBlend t P) = width P ∧ height (rectangleBlend t P) = height P := by
  simp only [rectangleBlend, width_add, height_add, width_smul _ ht.1, height_smul _ ht.1,
    width_smul _ (sub_nonneg.mpr ht.2), height_smul _ (sub_nonneg.mpr ht.2),
    (rectangle_widths P).1, (rectangle_widths P).2]
  exact ⟨by ring, by ring⟩

theorem rectangleBlend_deficit (ht : t ∈ Icc (0 : ℝ) 1) (P : ConvexBody Plane) :
    deficit (rectangleBlend t P) = t ^ 2 * deficit P := by
  have hr := sub_nonneg.mpr ht.2
  have hm : mixedArea volume P (boundingRectangle P) = width P * height P := by
    linarith [boundingRectangle_mixedArea P P]
  rw [deficit, (rectangleBlend_widths ht P).1, (rectangleBlend_widths ht P).2, rectangleBlend,
    ← mixedArea_diagonal volume plane_finrank, mixedArea_add_left,
    mixedArea_add_right, mixedArea_add_right]
  simp only [mixedArea_smul_left volume _ _ ht.1, mixedArea_smul_left volume _ _ hr,
    mixedArea_smul_right volume _ _ ht.1, mixedArea_smul_right volume _ _ hr,
    mixedArea_diagonal volume plane_finrank, mixedArea_symm volume (boundingRectangle P) P,
    rectangle_area, hm, deficit]
  ring

theorem rectangleBlend_loss (ht : t ∈ Icc (0 : ℝ) 1) (A B C : ConvexBody Plane) :
    cornerLoss A (rectangleBlend t B) C = t * cornerLoss A B C ∧
    cornerLoss A B (rectangleBlend t C) = t * cornerLoss A B C := by
  have hr := sub_nonneg.mpr ht.2
  obtain ⟨_, hb, hc⟩ := cornerLoss_two_cuts A B C
  rw [cornerLoss, (rectangle_widths B).1, (rectangle_widths B).2] at hb
  rw [cornerLoss, (rectangle_widths C).1, (rectangle_widths C).2] at hc
  constructor
  · rw [cornerLoss, (rectangleBlend_widths ht B).1, (rectangleBlend_widths ht B).2, rectangleBlend,
      triple_add_middle,
      triple_smul_middle _ _ _ ht.1, triple_smul_middle _ _ _ hr, cornerLoss]
    linear_combination (1 - t) * hb
  · rw [cornerLoss, (rectangleBlend_widths ht C).1, (rectangleBlend_widths ht C).2, rectangleBlend,
      triple_add_last,
      triple_smul_last _ _ _ ht.1, triple_smul_last _ _ _ hr, cornerLoss]
    linear_combination (1 - t) * hc

private theorem matching_parameter {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, t ^ 2 * (1 - x) = 1 - y := by
  rcases hxy.eq_or_lt with rfl | h
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
  have hp := sub_pos.mpr (h.trans_le hy)
  have he := div_nonneg (sub_nonneg.mpr hy) hp.le
  refine ⟨Real.sqrt ((1 - y) / (1 - x)), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
    ((div_le_iff₀ hp).mpr (by linarith))⟩, ?_⟩
  rw [Real.sq_sqrt he, div_mul_cancel₀ _ hp.ne']

private theorem interpolate_bound {x y D : ℝ} (hxy : x ≤ y) (hy : y ≤ 1)
    (hx : |x - b * T| ≤ δ) (hy' : |y - b * T| ≤ δ)
    (hl : -3 * δ ≤ D) (hu : D ≤ 3 * (1 - x) + 5 * δ) :
    ∃ t ∈ Icc (0 : ℝ) 1, t ^ 2 * (1 - x) = 1 - y ∧ |D - t * D| ≤ 11 * δ := by
  obtain ⟨t, ht, he⟩ := matching_parameter hxy hy
  have hd := (abs_nonneg _).trans hx
  have ht' := sub_nonneg.mpr ht.2
  have hgap : y - x ≤ 2 * δ := by linarith [(abs_le.mp hx).1, (abs_le.mp hy').2]
  have hsq : (1 - t) * (1 - x) ≤ y - x := by
    have h := mul_nonneg (mul_nonneg ht.1 ht') (sub_nonneg.mpr (hxy.trans hy))
    linarith
  refine ⟨t, ht, he, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left hl ht', mul_nonneg ht.1 hd]
  · linarith [mul_le_mul_of_nonneg_left hu ht', mul_nonneg ht.1 hd]

theorem AreaBounds.equalize (h : AreaBounds A B C u b T δ) (hu : 2 ≤ u) :
    ∃ B' C', BoxWidths A B' C' ∧
      volume.real (B' : Set Plane) = volume.real (C' : Set Plane) ∧
      |volume.real (B' : Set Plane) - b * T| ≤ δ ∧
      |6 * triple A B' C' - 3 * T| ≤ 12 * δ := by
  obtain ⟨hl, hh⟩ := h.loss_bounds hu
  have hfinal (B' C' : ConvexBody Plane) (hw : BoxWidths A B' C')
      (hd : |cornerLoss A B C - cornerLoss A B' C'| ≤ 11 * δ) :
      |6 * triple A B' C' - 3 * T| ≤ 12 * δ := by
    rw [h.loss, hw.loss, sub_sub_sub_cancel_left] at hd
    linarith [abs_sub_le (6 * triple A B' C') (6 * triple A B C) (3 * T), h.mixed]
  rcases le_total (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) with hbc | hcb
  · rw [min_eq_left hbc] at hh
    obtain ⟨t, ht, he, hd⟩ := interpolate_bound hbc h.area.2.2 h.areaB h.areaC hl hh
    have hw : BoxWidths A (rectangleBlend t B) C := ⟨h.ax, h.ay,
      (rectangleBlend_widths ht B).1.trans h.by',
      (rectangleBlend_widths ht B).2.trans h.bz, h.cx, h.cz⟩
    have ha := rectangleBlend_deficit ht B
    rw [deficit, hw.by', hw.bz, deficit, h.by', h.bz, one_mul, he] at ha
    have heq : volume.real (rectangleBlend t B : Set Plane) = volume.real (C : Set Plane) := by
      linarith
    refine ⟨_, _, hw, heq, heq.symm ▸ h.areaC, hfinal _ _ hw ?_⟩
    rwa [(rectangleBlend_loss ht A B C).1]
  · rw [min_eq_right hcb] at hh
    obtain ⟨t, ht, he, hd⟩ := interpolate_bound hcb h.area.2.1 h.areaC h.areaB hl hh
    have hw : BoxWidths A B (rectangleBlend t C) := ⟨h.ax, h.ay, h.by', h.bz,
      (rectangleBlend_widths ht C).1.trans h.cx, (rectangleBlend_widths ht C).2.trans h.cz⟩
    have ha := rectangleBlend_deficit ht C
    rw [deficit, hw.cx, hw.cz, deficit, h.cx, h.cz, one_mul, he] at ha
    refine ⟨_, _, hw, by linarith, h.areaB, hfinal _ _ hw ?_⟩
    rwa [(rectangleBlend_loss ht A B C).2]

end Comparison

end

end

end Papers.HeineShephard
