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

public import Papers.quantum_learning_and_measurement.StopBridgeBoundaryAverage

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

variable {G : X → ℂ → ℝ≥0∞} {R : ℝ≥0∞} [SFinite μ]

theorem interval_moment : (∫⁻ t in Set.Icc (3:ℝ) 4, ENNReal.ofReal (t^2)) =
    ENNReal.ofReal (37/3) := by
  have hi : IntegrableOn (fun t : ℝ => t^2) (Set.Icc 3 4) :=
    (continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t => sq_nonneg t),
    ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 4),integral_pow]
  norm_num

theorem target_average (hg : Measurable (Function.uncurry G))
    (hi : ∀ t ∈ Set.Icc (3 : ℝ) 4,
      ∫⁻ x, G x t ∂μ ≤ R * ENNReal.ofReal (t ^ 2)) :
    (∫⁻ x, targetIntegral (G x) ∂μ) ≤ ENNReal.ofReal (37/3) * R := by
  unfold targetIntegral
  rw [lintegral_lintegral_swap (curve_measurable hg Complex.measurable_ofReal).aemeasurable]
  refine (setLIntegral_mono' measurableSet_Icc hi).trans_eq ?_
  rw [lintegral_const_mul _ (by fun_prop),interval_moment,mul_comm]

theorem numeric :
    ENNReal.ofReal (128/3) * ENNReal.ofReal (16+8*π) + ENNReal.ofReal (37/3) ≤
      ENNReal.ofReal 1800 := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [pi_lt_d2])

theorem combine {D E : X → ℂ → ℝ≥0∞}
    (hd : Measurable (Function.uncurry D)) (he : Measurable (Function.uncurry E))
    (h : ∀ x, targetIntegral (G x) ≤ ENNReal.ofReal (128 / 3) * boundaryIntegral (D x) +
      targetIntegral (E x))
    (h₁ : ∀ z ∈ halfDisk, ∫⁻ x, D x z ∂μ ≤ R)
    (h₂ : ∀ t ∈ Set.Icc (3 : ℝ) 4, ∫⁻ x, E x t ∂μ ≤ R * ENNReal.ofReal (t ^ 2)) :
    (∫⁻ x, targetIntegral (G x) ∂μ) ≤ ENNReal.ofReal 1800 * R := by
  refine le_trans (lintegral_mono (μ:=μ) h) ?_
  have hm : Measurable fun x => targetIntegral (E x) :=
    section_measurable he Complex.measurable_ofReal _ _
  rw [lintegral_add_right _ hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul' le_rfl (boundary_average hd h₁))
    (target_average he h₂)).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul' numeric le_rfl

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
