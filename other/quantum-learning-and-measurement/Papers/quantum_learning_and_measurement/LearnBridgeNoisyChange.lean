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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive background and a logarithmic forward entropy estimate
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open ProductTest

variable {α β δ ρ κ p q b c u v a h e : ℝ} {X : Type} [Fintype X]

namespace Info

open Real

theorem from_bias (hk : 0 < κ) (hp : 0 < p) (hq : 0 < q)
    (h : |q - p| ≤ 4 * √(p * κ) * v) :
    shift q p ≤ 16 * κ * v^2 := by
  refine (shift_chi hq hp).trans ?_
  rw [div_le_iff₀ hp,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hp.le hk.le)]
  ring

theorem from_move (hk : 0 < κ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < ρ) (h₀ : κ * ρ ≤ p) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ c * a) (h : |q - p| ≤ 2 * κ * u) :
    shift q p ≤ 4 * κ * u * ((1+2*c) * log (1+a/ρ)) := by
  refine (shift_le_log hq hp h).trans ?_
  rw [← mul_assoc 2 (2*κ),show 2*(2*κ) = 4*κ by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (b := log (1+2*c*(a/ρ))) ?_ (log_scale (by positivity) (by positivity))
  refine log_le_log (by positivity) (add_le_add le_rfl ?_)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (by positivity :
    0 ≤ 2*κ)) hp.le).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h₀).trans_eq
    (by field_simp)

theorem shift_components (hk : 0 < κ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < ρ) (h₀ : κ * ρ ≤ p) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ c * a) (hv : 0 ≤ v)
    (h : |q - p| ≤ 2 * min κ (√(p * κ)) * v + κ * u) :
    shift q p ≤ 16 * κ * v^2 + 4 * κ * u * ((1+2*c) * log (1+a/ρ)) := by
  have hl := log_nonneg (le_add_of_nonneg_right (div_nonneg ha hr.le))
  rcases le_total (κ*u) (2 * min κ (√(p*κ)) * v) with h₁ | h₁
  · have hh := mul_le_mul_of_nonneg_right
      (min_le_right κ (√(p*κ))) hv
    exact (from_bias hk hp hq (v := v) (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  exact (from_move hk hp hq hr h₀ ha hc hu hu' (by linarith)).trans
    (le_add_of_nonneg_left (by positivity))

theorem log_lower_small (ha : 0 ≤ a) (hr : 0 < ρ) (h : a ≤ ρ) :
    a/ρ ≤ 2*log (1+a/ρ) := by
  have h₁ := div_nonneg ha hr.le
  have h₂ := (div_le_one hr).mpr h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_lower h₁) zero_le_two)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith

theorem log_lower_large (hr : 0 < ρ) (h : ρ ≤ a) :
    1 ≤ 2*log (1+a/ρ) := by
  have hh := (one_le_div hr).mpr h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_lower (zero_le_one.trans hh)) zero_le_two)
  rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
  linarith


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
