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

public import Papers.quantum_learning_and_measurement.LearnBridgeModeFourier

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrated field vectors, complex Gram matrices, and their ordinary trace
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M)

/-- `coefficient` is given by `∫ t in time, tone (-n) t • P.field i t`. -/
def coefficient (i : ι) (n : ℤ) :=
  ∫ t in time, tone (-n) t • P.field i t

theorem coefficient_int (i : ι) (n : ℤ) :
    IntegrableOn (fun t => tone (-n) t • P.field i t) time :=
  ((wave_continuous _).smul (P.field_continuous i)).continuousOn.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self

theorem mode_gram (i j : ι) (n : ℤ) :
    P.mode i j n = inner ℂ (P.coefficient i n) (P.coefficient j n) := by
  have hi : IntegrableOn (fun t => tone n t * P.kernel i j t) lags :=
    ((wave_continuous _).mul (P.kernel_continuous i j)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [P.mode_fourier,coefficient,coefficient,← inner_conj_symm,← integral_inner (P.coefficient_int
      i n),← integral_conj]
  simp only [damped,mul_smul_comm]
  rw [← lag_integral hi]
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  simp_rw [inner_conj_symm,← integral_inner (P.coefficient_int j n),inner_smul_left,
      inner_smul_right,tone_neg,starRingEnd_self_apply,
    P.field_pair,tone,wave_lag,mul_assoc]

theorem mode_diag (i : ι) (n : ℤ) :
    P.mode i i n = (‖P.coefficient i n‖^2 : ℝ) := by
  rw [P.mode_gram,inner_self_eq_norm_sq_to_K]
  norm_cast

theorem mode_int (i j : ι) (n : ℤ) :
    Integrable (fun w => (weight n w : ℂ) * P.entry i j w) P.ν := by
  refine (P.entry_int i j).bdd_mul (c := 1)
    ((weight_continuous n).ofReal.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos n w)]
  exact weight_le _ _

theorem mode_trace (n : ℤ) : ∑ i, P.mode i i n = (P.power n : ℂ) := by
  unfold mode power
  rw [← integral_finsetSum _ (fun i _ => P.mode_int i i n),← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [P.normalized] with w hw
  simp only [← mul_sum,entry,inner_self_eq_norm_sq_to_K]
  have he : ∑ i, (‖P.vector i w‖ : ℂ)^2 = 1 := by exact_mod_cast hw
  exact (congrArg ((weight n w : ℂ) * ·) he).trans (mul_one _)

theorem power_trace (n : ℤ) : ∑ i, ‖P.coefficient i n‖^2 = P.power n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← P.mode_diag]
  exact P.mode_trace n


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
