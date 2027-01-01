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

public import Papers.HeineShephard.Five.PlanarRatios
public import Papers.HeineShephard.Five.CorrectWidths
public import Papers.HeineShephard.Four.Rectangles

/-!
# Uniform bounds in the three prescribed rectangles

We keep the volume scale separate from the error in the three areas.
A uniform lower bound on six times the mixed volume follows from the
corner inequality and the unequal sides of the first rectangle.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.PlanarInteraction VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner

/-- The actual widths of the three coordinate polygons after correction. -/
structure BoxWidths (A B C : ConvexBody Plane) : Prop where
  ax : width A = 1
  ay : height A = 2
  by' : width B = 1
  bz : height B = 1
  cx : width C = 1
  cz : height C = 1

/-- The three areas and mixed volume agree with the desired coefficients
up to a common scale and a uniform additive error. -/
structure AreaBounds (A B C : ConvexBody Plane) (u b T δ : ℝ) : Prop extends BoxWidths A B C where
  pos : 0 < T
  areaA : |volume.real (A : Set Plane) - u * T| ≤ δ
  areaB : |volume.real (B : Set Plane) - b * T| ≤ δ
  areaC : |volume.real (C : Set Plane) - b * T| ≤ δ
  mixed : |6 * triple A B C - 3 * T| ≤ δ

variable {A B C : ConvexBody Plane} {η u b T δ : ℝ}

theorem area_bounds (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (he : 0 ≤ η) (hs : η ≤ 1 / 1000)
    (h : PlanarApproximation u b η) :
    ∃ (A B C : ConvexBody Plane) (T : ℝ), AreaBounds A B C u b T (186 * η) := by
  obtain ⟨A, B, C, T, hv⟩ := exists_near_box hu hb (by linarith) h
  obtain ⟨A', B', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    correct_widths (by positivity) (by linarith : 9 * η ≤ 1 / 100) hv.x hv.y hv.unitB hv.z
      hv.unitC hv.unitH
  have add {x y z : ℝ} (h₁ : |x - y| ≤ 20 * (9 * η)) (h₂ : |y - z| ≤ 6 * η) :
      |x - z| ≤ 186 * η := by
    linarith [abs_sub_le x y z]
  exact ⟨A', B', C, T, ⟨h₁, h₂, h₃, h₄, hv.unitC, hv.unitH⟩, hv.pos,
    add h₅ hv.areaA, add h₆ hv.areaB, hv.areaC.trans (by linarith), add h₇ hv.mixed⟩

theorem BoxWidths.loss (h : BoxWidths A B C) :
    cornerLoss A B C = 3 - 6 * triple A B C := by
  rw [cornerLoss, h.ax, h.ay, h.by', h.bz, h.cx, h.cz]
  ring

theorem BoxWidths.area (h : BoxWidths A B C) :
    volume.real (A : Set Plane) ≤ 2 ∧ volume.real (B : Set Plane) ≤ 1 ∧
      volume.real (C : Set Plane) ≤ 1 := by
  have ha := area_le_width_mul_height A
  have hb := area_le_width_mul_height B
  have hc := area_le_width_mul_height C
  rw [h.ax, h.ay, one_mul] at ha
  rw [h.by', h.bz, one_mul] at hb
  rw [h.cx, h.cz, one_mul] at hc
  exact ⟨ha, hb, hc⟩

/-- A common lower bound independent of the shapes of the three summands. -/
theorem BoxWidths.mixed_lower (h : BoxWidths A B C) : 1 / 8 ≤ 6 * triple A B C := by
  obtain ⟨Q, hq, _⟩ := exists_interaction_area_ge_max B C h.by' h.bz h.cx h.cz
  have hr := mixedArea_corner_inequality A Q
  rw [h.ax, h.ay, hq.1, hq.2.1, ← hq.2.2, one_mul, one_mul] at hr
  have ha := h.area.1
  have hq₀ : 0 ≤ volume.real (Q : Set Plane) := measureReal_nonneg
  have ha₀ : 0 ≤ volume.real (A : Set Plane) := measureReal_nonneg
  have hprod : (2 - volume.real (A : Set Plane)) * (1 - volume.real (Q : Set Plane)) ≤ 2 := by
    nlinarith
  have hroot := Real.sqrt_le_sqrt hprod
  have hs : Real.sqrt 2 ≤ 23 / 16 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num at hr
  linarith

/-- The mixed loss is bounded by the first deficit plus either square deficit. -/
theorem BoxWidths.loss_upper (h : BoxWidths A B C) :
    cornerLoss A B C ≤ 2 - volume.real (A : Set Plane) +
      (1 - max (volume.real (B : Set Plane)) (volume.real (C : Set Plane))) := by
  obtain ⟨Q, hq, hm⟩ := exists_interaction_area_ge_max B C h.by' h.bz h.cx h.cz
  have hr := mixedArea_corner_inequality A Q
  rw [h.ax, h.ay, hq.1, hq.2.1, ← hq.2.2] at hr
  norm_num at hr
  have hq₁ := area_le_width_mul_height Q
  rw [hq.1, hq.2.1, one_mul] at hq₁
  have h₁ := sub_nonneg.mpr h.area.1
  have h₂ := sub_nonneg.mpr hq₁
  have hs := Real.sq_sqrt (mul_nonneg h₁ h₂)
  rw [h.loss]
  have hroot : 2 * Real.sqrt ((2 - volume.real (A : Set Plane)) *
      (1 - volume.real (Q : Set Plane))) ≤
      2 - volume.real (A : Set Plane) + (1 - volume.real (Q : Set Plane)) := by
    apply le_of_sq_le_sq _ (add_nonneg h₁ h₂)
    nlinarith [sq_nonneg ((2 - volume.real (A : Set Plane)) - (1 - volume.real (Q : Set Plane)))]
  linarith

theorem AreaBounds.loss_bounds (h : AreaBounds A B C u b T δ) (hu : 2 ≤ u) :
    -3 * δ ≤ cornerLoss A B C ∧ cornerLoss A B C ≤
      3 * (1 - min (volume.real (B : Set Plane)) (volume.real (C : Set Plane))) + 5 * δ := by
  have h₁ := h.area.1
  have h₂ := mul_le_mul_of_nonneg_right hu h.pos.le
  have h₃ := (abs_le.mp h.areaA).1
  have h₄ := (abs_le.mp h.mixed).2
  have h₅ := h.loss_upper
  have hm : min (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤
      max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) := min_le_max
  have hd := (abs_nonneg _).trans h.mixed
  constructor <;> linarith [h.loss]

end Comparison

end

end

end Papers.HeineShephard
