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

public import Papers.quantum_learning_and_measurement.LearnBridgeLagWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise Fourier inversion of a triangularly tapered covariance atom
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}

/-- The period of length two is strictly positive. -/
local instance period_pos : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

/-- `damped` is given by `triangular t • f t`. -/
def damped (f : ℝ → ℂ) (t : ℝ) := triangular t • f t

/-- `doubled` in pointwise Fourier inversion of a triangularly tapered covariance atom. -/
def doubled {f : ℝ → ℂ} (hf : Continuous f) : C(AddCircle (2:ℝ),ℂ) where
  toFun := AddCircle.liftIoc 2 (-1) (damped f)
  continuous_toFun := by
    apply AddCircle.liftIoc_continuous
    · norm_num [damped,triangular]
    exact (show Continuous (damped f) by unfold damped triangular; fun_prop).continuousOn

theorem doubled_eq {f : ℝ → ℂ} (hf : Continuous f) (ht : t ∈ lags) :
    doubled hf t = damped f t := by
  exact AddCircle.liftIoc_coe_apply (f := damped f)
    (show t ∈ Set.Ioc (-1:ℝ) (-1+2) by norm_num; exact ht)

theorem doubled_coeff {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) :
    AddCircle.fourierCoeff (doubled hf) n =
      (1/2:ℝ) • ∫ t in lags, tone (-n) t * damped f t := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-1),show (-1:ℝ)+2 = 1 by norm_num,
    intervalIntegral.integral_of_le (by norm_num)]
  refine congrArg (fun z : ℂ => (1/2:ℝ) • z) ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [fourier_tone,doubled_eq hf ht,smul_eq_mul]

theorem atom_coeff (x : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (doubled (wave_continuous x)) n =
      (1/2:ℝ) • (taper (x-Real.pi*n) : ℂ) := by
  rw [doubled_coeff,← taper_lag]
  refine congrArg (fun z : ℂ => (1/2:ℝ) • z) ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [damped,tone_neg,mul_smul_comm,wave_sub,mul_comm]
  rfl

theorem atom_series (x : ℝ) (ht : t ∈ lags) :
    HasSum (fun n : ℤ => ((1/2:ℝ) • (taper (x-Real.pi*n) : ℂ)) * tone n t)
      (triangular t • wave x t) := by
  have hs : Summable (AddCircle.fourierCoeff (doubled (wave_continuous x))) := by
    simp_rw [funext (atom_coeff x)]
    exact ((taper_sum x).mapL Complex.ofRealCLM).summable.const_smul _
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hs
    (t : AddCircle (2:ℝ))
  simpa only [atom_coeff,fourier_tone,smul_eq_mul,doubled_eq _ ht,damped] using h


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
