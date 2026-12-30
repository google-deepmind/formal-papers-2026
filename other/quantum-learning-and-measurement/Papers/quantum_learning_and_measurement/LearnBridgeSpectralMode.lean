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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralField

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Mode matrices and their exact total trace
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)

/-- `weight` is given by `taper (w-Real.pi*n)`. -/
def weight (n : ℤ) (w : ℝ) := taper (w-Real.pi*n)

theorem weight_continuous (n : ℤ) : Continuous (weight n) :=
  taper_continuous.comp (continuous_id.sub continuous_const)

theorem weight_le (n : ℤ) (w : ℝ) : weight n w ≤ 1 := taper_le _

theorem weight_pos (n : ℤ) (w : ℝ) : 0 ≤ weight n w := taper_nonneg _

theorem weight_int (n : ℤ) : Integrable (weight n) P.ν := by
  refine (integrable_const (1:ℝ)).mono' (weight_continuous n).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (weight_pos n w)]
  exact weight_le _ _

/-- `power` is given by `∫ w, weight n w ∂P.ν`. -/
def power (n : ℤ) := ∫ w, weight n w ∂P.ν

/-- `mode` is given by `∫ w, (weight n w : ℂ) * P.entry i j w ∂P.ν`. -/
def mode (i j : ι) (n : ℤ) := ∫ w, (weight n w : ℂ) * P.entry i j w ∂P.ν

theorem power_nonneg (n : ℤ) : 0 ≤ P.power n :=
  integral_nonneg (weight_pos n)

theorem power_bound (n : ℤ) : P.power n ≤ M := by
  refine (integral_mono (P.weight_int n) (integrable_const 1) (weight_le n)).trans ?_
  simpa only [integral_const,smul_eq_mul,mul_one] using P.mass

theorem power_total : HasSum P.power (2 * P.ν.real Set.univ) := by
  have hs (w : ℝ) : HasSum (fun n => weight n w) 2 := taper_sum w
  have hh : HasSum P.power (∫ _w, (2:ℝ) ∂P.ν) := by
    refine hasSum_integral_of_dominated_convergence
      weight (fun n => (weight_continuous n).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun w => (Real.norm_of_nonneg (weight_pos n w)).le)
      (Eventually.of_forall fun w => (hs w).summable) ?_ (Eventually.of_forall hs)
    simp_rw [fun w => (hs w).tsum_eq]
    exact integrable_const _
  rwa [integral_const,smul_eq_mul,mul_comm] at hh

theorem mode_le (i j : ι) (n : ℤ) : ‖P.mode i j n‖ ≤ P.power n := by
  refine norm_integral_le_of_norm_le (P.weight_int n) ?_
  filter_upwards [P.entry_le i j] with w hw
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos n w)]
  exact mul_le_of_le_one_right (weight_pos n w) hw

theorem mode_summable (i j : ι) : Summable (P.mode i j) :=
  Summable.of_norm_bounded P.power_total.summable (P.mode_le i j)


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
