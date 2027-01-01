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

public import Papers.quantum_learning_and_measurement.LearnBridgeTaperBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact total power of the translated tapers by Parseval on a double period
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}

/-- `windowed` is given by `(Set.Ico (0:ℝ) 1).indicator (wave x)`. -/
def windowed (x : ℝ) := (Set.Ico (0:ℝ) 1).indicator (wave x)

theorem windowed_mem (x : ℝ) :
    MemLp (windowed x) 2 (volume.restrict (Set.Ioc (0:ℝ) 2)) := by
  refine MemLp.of_bound (((wave_continuous x).stronglyMeasurable.indicator
    measurableSet_Ico).aestronglyMeasurable) 1 (Eventually.of_forall fun t => ?_)
  by_cases h : t ∈ Set.Ico (0:ℝ) 1 <;> simp [windowed,Set.indicator,h,wave_norm]

theorem window_power (x : ℝ) :
    (∫ t in (0:ℝ)..2, ‖windowed x t‖^2) = 1 := by
  have he (t : ℝ) : ‖windowed x t‖^2 =
      (Set.Ico (0:ℝ) 1).indicator (fun _ => (1:ℝ)) t := by
    by_cases h : t ∈ Set.Ico (0:ℝ) 1 <;> simp [windowed,Set.indicator,h,wave_norm]
  simp_rw [he]
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right
      (Set.Ico_subset_Ico_right (by norm_num : (1:ℝ) ≤ 2))]
  simp [Measure.real,Real.volume_Ico]

theorem window_coeff (x : ℝ) (n : ℤ) :
    AddCircle.fourierCoeffOn (show (0:ℝ) < 2 by norm_num) (windowed x) n =
      (1/2:ℝ) • gain (x - Real.pi * n) := by
  rw [AddCircle.fourierCoeffOn_eq_integral,sub_zero,
    intervalIntegral.integral_of_le (by norm_num),← integral_Ico_eq_integral_Ioc]
  have he (t : ℝ) :
      AddCircle.fourier (-n) (t : AddCircle (2:ℝ)) • windowed x t =
        (Set.Ico (0:ℝ) 1).indicator (wave (x - Real.pi*n)) t := by
    rw [fourier_tone,tone_neg,windowed]
    by_cases h : t ∈ Set.Ico (0:ℝ) 1
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,smul_eq_mul,wave_sub,mul_comm]
      rfl
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,smul_zero]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right
      (Set.Ico_subset_Ico_right (by norm_num : (1:ℝ) ≤ 2))]
  rfl

theorem taper_sum (x : ℝ) :
    HasSum (fun n : ℤ => taper (x-Real.pi*n)) 2 := by
  have h := (AddCircle.hasSum_sq_fourierCoeffOn
    (show (0:ℝ) < 2 by norm_num) (windowed_mem x)).mul_left 4
  rw [window_power] at h
  simp only [window_coeff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    mul_pow,← mul_assoc] at h
  norm_num [smul_eq_mul] at h
  exact h


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
