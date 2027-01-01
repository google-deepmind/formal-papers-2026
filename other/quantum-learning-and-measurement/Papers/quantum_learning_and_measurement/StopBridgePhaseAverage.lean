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

public import Papers.quantum_learning_and_measurement.StopBridgeLocalVector

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

namespace Assumptions
variable (h : Assumptions μ A B K)
include h

variable [SFinite μ]

theorem phase_bound (ha : 0 < α) (hw : 0 ≤ w.im) :
    (∫⁻ x, errorCost A B α x w ∂μ) ≤ ENNReal.ofReal ((K * α^2)*‖w‖^2) := by
  refine (h.extension (phase_inside ha.le hw)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (phase_distance ha.le hw) 2) h.nonneg

omit h [SFinite μ] [MeasurableSpace X] in
theorem derivative_eq (A : Y → ℂ) (B : X → Y → ℂ → ℂ) (α : ℝ) (x : X) (w : ℂ) :
    derivativeCost A B α x w = ENNReal.ofReal (1/‖w‖^2) * errorCost A B α x w := by
  rw [derivativeCost,errorCost,quotient,deviation,← ENNReal.ofReal_mul (by positivity),
    one_div,inv_mul_eq_div]

theorem boundary_cost (ha : 0 < α) (hw : w ∈ halfDisk) :
    (∫⁻ x, derivativeCost A B α x w ∂μ) ≤ ENNReal.ofReal (K * α^2) := by
  simp only [derivative_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (h.phase_bound ha hw.2)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp := h.nonneg
  by_cases he : w = 0
  · rw [he,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero,mul_zero]
    positivity
  have hn := norm_pos_iff.mpr he
  field_simp
  exact le_rfl

theorem target_cost (ha : 0 < α) (t : ℝ) :
    (∫⁻ x, errorCost A B α x t ∂μ) ≤ ENNReal.ofReal (K * α^2) * ENNReal.ofReal (t^2) := by
  have hh := h.phase_bound (w:=(t:ℂ)) ha (by simp)
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ENNReal.ofReal_mul (mul_nonneg h.nonneg (sq_nonneg _))] at hh
  exact hh

theorem phase_local (ha : 0 < α) :
    (∫⁻ x, targetIntegral (information A B α x) ∂μ) ≤ ENNReal.ofReal (1800 * K * α^2) := by
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num)]
  exact combine (h.derivative_measurable α) (h.error_measurable α)
    (h.lifted_local α) (fun _ hw => h.boundary_cost ha hw) (fun t _ => h.target_cost ha t)

theorem phase_average (ha : 0 < α) :
    (∫⁻ x, ∫⁻ t in Set.Icc (3:ℝ) 4,
      divergence (squareLaw A) (altLaw B x (circle (α*t))) ∂volume ∂μ) ≤
        ENNReal.ofReal (1800 * K * α^2) := by
  simpa only [targetIntegral,information,phase_real] using h.phase_local ha

end Assumptions
end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
