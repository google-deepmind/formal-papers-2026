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

public import Papers.quantum_learning_and_measurement.LearnBridgeStationaryWave
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Size, tail, and uniform local sensitivity of a translated taper
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}

theorem gain_continuous : Continuous gain := by
  exact continuous_of_dominated (F := wave) (bound := fun _ => 1)
    (fun w => (wave_continuous w).aestronglyMeasurable)
    (fun w => Eventually.of_forall fun t => (wave_norm w t).le)
    (integrable_const _) (Eventually.of_forall fun t => by unfold wave; fun_prop)

theorem taper_continuous : Continuous taper := gain_continuous.norm.pow _

theorem taper_nonneg (x : ℝ) : 0 ≤ taper x := sq_nonneg _

theorem taper_zero : taper 0 = 1 := by simp [taper,gain_zero]

theorem taper_le (x : ℝ) : taper x ≤ 1 := by
  have h : ‖gain x‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [wave_norm,Measure.real,Real.volume_Ico]
  exact pow_le_one₀ (norm_nonneg _) h

theorem taper_tail (hx : x ≠ 0) : taper x ≤ 4/x^2 := by
  rw [taper,closed_gain hx,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans_eq ?_
  rw [Complex.norm_exp_ofReal_mul_I,norm_one]
  norm_num

theorem taper_formula (hx : x ≠ 0) : taper x = 2 * (1 - Real.cos x) / x^2 := by
  rw [taper,closed_gain hx,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]
  simp [Complex.exp_re]
  ring

theorem taper_positive (hx : |x| < 2 * Real.pi) : 0 < taper x := by
  by_cases he : x = 0
  · rw [he,taper_zero]; exact zero_lt_one
  have hz : Complex.exp (x * Complex.I) ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    rw [← mul_assoc] at hk
    have h' : x = (k:ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk
    have hn : k ≠ 0 := fun hk => he (by simpa [hk] using h')
    have hh : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [h',abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hx
    exact hx.not_ge (le_mul_of_one_le_left (by positivity) hh)
  rw [taper,closed_gain he]
  exact sq_pos_of_pos (norm_pos_iff.mpr
    (div_ne_zero (sub_ne_zero.mpr hz) (mul_ne_zero (Complex.ofReal_ne_zero.mpr he)
      Complex.I_ne_zero)))

theorem taper_local : ∃ d > 0, ∀ x : ℝ, |x| ≤ 1+Real.pi/2 → d ≤ taper x := by
  let r := 1+Real.pi/2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (neg_le_self hr.le)) taper_continuous.continuousOn
  have hh : r < 2*Real.pi := by unfold r; linarith [Real.pi_gt_three]
  exact ⟨taper x,taper_positive ((abs_le.mpr hx).trans_lt hh),fun _ hy => hm (abs_le.mp hy)⟩


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
