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

public import Papers.HeineShephard.Four.Family
public import Papers.HeineShephard.Four.SupportLoss

/-!
# Coordinate rectangles and the seven coefficients

The six repeated coefficients separate into three pairs. Replacing
an arbitrary body by its rectangle kills the remaining mixed loss,
even when the other two sets have been cut.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

theorem rectangle_area (A : ConvexBody Plane) :
    volume.real (boundingRectangle A : Set Plane) = width A * height A := by
  have h := boundingRectangle_mixedArea A (boundingRectangle A)
  rw [mixedArea_diagonal volume plane_finrank, (rectangle_widths A).1,
    (rectangle_widths A).2] at h
  linarith

/-- Keeping any one of the three rectangles preserves the coefficient of xyz. -/
theorem cornerLoss_two_cuts (A B C : ConvexBody Plane) :
    cornerLoss (boundingRectangle A) B C = 0 ∧
    cornerLoss A (boundingRectangle B) C = 0 ∧
    cornerLoss A B (boundingRectangle C) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cornerLoss, (rectangle_widths A).1, (rectangle_widths A).2, rectangle_triple, sub_self]
  · rw [cornerLoss, (rectangle_widths B).1, (rectangle_widths B).2, boundingRectangle,
      triple_add_middle, triple_smul_middle _ _ _ (show 0 ≤ width B from measureReal_nonneg),
      triple_smul_middle _ _ _ (show 0 ≤ height B from measureReal_nonneg)]
    linear_combination -width B * triple_middle_unitX A C - height B * triple_middle_unitY A C
  · rw [cornerLoss, (rectangle_widths C).1, (rectangle_widths C).2, boundingRectangle,
      triple_add_last, triple_smul_last _ _ _ (show 0 ≤ width C from measureReal_nonneg),
      triple_smul_last _ _ _ (show 0 ≤ height C from measureReal_nonneg)]
    linear_combination -width C * triple_last_unitX A B - height C * triple_last_unitY A B

/-- Changes of all seven coefficients under cuts preserving the widths. -/
theorem coordinate_volume_drop (A B C : ConvexBody Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 ≤ t i) :
    coordinateVolume (boundingRectangle A) (boundingRectangle B) (boundingRectangle C) t -
      coordinateVolume A B C t =
    t 0 ^ 2 * (t 1 * height B + t 2 * height C) * deficit A +
    t 1 ^ 2 * (t 0 * width A + t 2 * width C) * deficit B +
    t 2 ^ 2 * (t 0 * height A + t 1 * width B) * deficit C +
    t 0 * t 1 * t 2 * cornerLoss A B C := by
  rw [cornerLoss_rectangle]
  simp only [coordinate_volume_formula _ _ _ t ht, rectangle_area, (rectangle_widths _).1,
    (rectangle_widths _).2, deficit]
  ring

/-- The reference tuple on p. 14, with axis-aligned rectangles built
as sums of two centered segments. -/
theorem reference_rectangles {R : ℝ} (hR : 0 ≤ R) :
    Realizes (cubicTuple (unitX + R • unitY) (unitX + unitY) (unitX + unitY))
      (SectionFour.family R R 1) := by
  let A := unitX + R • unitY
  let B := unitX + unitY
  have hw : width A = 1 := by simp [A, width_add, width_smul _ hR]
  have hh : height A = R := by simp [A, height_add, height_smul _ hR]
  have hw' : width B = 1 := by simp [B, width_add]
  have hh' : height B = 1 := by simp [B, height_add]
  have ha : boundingRectangle A = A := by rw [boundingRectangle, hw, hh, one_smul]
  have hb : boundingRectangle B = B := by rw [boundingRectangle, hw', hh', one_smul, one_smul]
  have hA := rectangle_area A
  have hB := rectangle_area B
  have ht := rectangle_triple A B B
  rw [ha, hw, hh] at hA
  rw [hb, hw', hh'] at hB
  rw [ha, hw, hh, hw', hh'] at ht
  change Realizes (cubicTuple A B B) _
  intro t hn
  rw [SectionFour.reference_value, volumeFunction_cubicTuple, coordinate_volume_formula _ _ _ t hn,
    hA, hB, ht, hw, hh, hw', hh']
  ring

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
