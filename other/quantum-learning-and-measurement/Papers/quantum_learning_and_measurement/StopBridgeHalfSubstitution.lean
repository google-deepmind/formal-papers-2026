/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeHalfPeriod

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

variable {G : ℝ → ℝ≥0∞} {H : ℂ → ℝ≥0∞}

/-- `lineMeasure` is given by `∫⁻ t in Set.Icc (-8:ℝ) 8, ENNReal.ofReal (lineWeight t) * H t`. -/
def lineMeasure (H : ℂ → ℝ≥0∞) :=
  ∫⁻ t in Set.Icc (-8:ℝ) 8, ENNReal.ofReal (lineWeight t) * H t

/-- `arcMeasure` is given by `∫⁻ t in Set.Icc (0:ℝ) π, ENNReal.ofReal (sin t) * H (rim t)`. -/
def arcMeasure (H : ℂ → ℝ≥0∞) :=
  ∫⁻ t in Set.Icc (0:ℝ) π, ENNReal.ofReal (sin t) * H (rim t)

/-- `boundary` is given by `lineMeasure H + arcMeasure H`. -/
def boundary (H : ℂ → ℝ≥0∞) := lineMeasure H + arcMeasure H

theorem line_substitution (H : ℂ → ℝ≥0∞) :
    segmentIntegral (-π/2) (π/2) (field H) =
      ENNReal.ofReal ((2*π)⁻¹) * lineMeasure H := by
  rw [segmentIntegral,← diameter_image,lintegral_image_eq_lintegral_abs_deriv_mul
    (f':=diameterSlope) measurableSet_Icc
    (fun t _ => (diameter_deriv t).hasDerivWithinAt) diameter_strict.injOn,
    lineMeasure,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hp : 0 ≤ diameterSlope t := by
    have h : 0 ≤ 64-t^2 := by nlinarith [ht.1,ht.2]
    unfold diameterSlope
    positivity
  rw [field,diameter_map ht,abs_of_nonneg hp,← mul_assoc,← ENNReal.ofReal_mul hp,
    diameter_jacobian,ENNReal.ofReal_mul (by positivity),mul_assoc]

theorem arc_substitution (H : ℂ → ℝ≥0∞) :
    segmentIntegral (π/2) (3*π/2) (field H) =
      ENNReal.ofReal ((2*π)⁻¹) * arcMeasure H := by
  rw [segmentIntegral,← arc_image,lintegral_image_eq_lintegral_abs_deriv_mul
    (f':=arcSlope) measurableSet_Icc
    (fun t _ => (arc_deriv t).hasDerivWithinAt) arc_strict.injOn,
    arcMeasure,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hp : 0 ≤ arcSlope t := by
    have h := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    unfold arcSlope
    positivity
  rw [field,arc_map ht,abs_of_nonneg hp,← mul_assoc,← ENNReal.ofReal_mul hp,
    arc_jacobian,ENNReal.ofReal_mul (by positivity),mul_assoc]

theorem substitution (H : ℂ → ℝ≥0∞) :
    weighted (fun t => H (halfMap (circle t))) =
      ENNReal.ofReal ((2*π)⁻¹) * boundary H := by
  change (∫⁻ t, field H t ∂angles) = _
  rw [rotate (field_periodic H),line_substitution,arc_substitution,← mul_add,boundary]

theorem boundary_mean (hf : AnalyticOnNhd ℂ f halfDisk) (h0 : f 0 = 1) :
    boundary (fun w => entropy (f w)) ≤
      boundary (fun w => ENNReal.ofReal (residual (f w))) := by
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < (2*π)⁻¹)) ENNReal.ofReal_ne_top).mp
  rw [← substitution,← substitution]
  exact (composed hf h0).inequality

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
