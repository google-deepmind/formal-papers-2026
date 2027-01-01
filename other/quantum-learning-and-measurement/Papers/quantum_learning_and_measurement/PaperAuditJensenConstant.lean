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

public import Papers.quantum_learning_and_measurement.PaperAuditJensen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact cost of averaging the first measurement
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging


variable {Z : Type*} [Fintype Z] (R : Law Z)
  {U K : Z → ℝ} {m : ℕ} {D r c : ℝ}

theorem powered (hm : 2 ≤ m) (hD : 0 ≤ D) (hr : 0 < r)
    (hu : ∀ z, 0 ≤ U z) (hmean : R.avg U ≤ r)
    (hlo : r ^ 2 / (2 * Real.exp 1) ≤ R.avg K)
    (h : ∀ z, K z ^ m ≤ D ^ 2 * U z ^ (m - 1)) :
    r^(m+1) ≤ (2*Real.exp 1)^m * D^2 := by
  have hp := hlo.trans (average R hm hD hu hmean h)
  have hh := pow_le_pow_left₀ (by positivity) hp m
  rw [div_pow, power_back (by omega) hD hr.le, div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_right _ (show 0 < r^(m-1) by positivity)
  rw [← pow_add, show m+1+(m-1)=2*m by omega, pow_mul]
  exact hh.trans_eq (by ring)

theorem to_constant (hD : 0 ≤ D) (hr : 0 < r)
    (hc : 0 < c) (hp : r ^ (m + 1) ≤ (2 * Real.exp 1) ^ m * (D / c) ^ 2) :
    c * (2 * Real.exp 1) ^ (-(m : ℝ)/2) * r ^ (((m+1 : ℕ) : ℝ)/2) ≤ D := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hD
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast hr.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),Real.rpow_neg (by positivity),
    Real.rpow_natCast,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  field_simp

end QuantumLearning.ProductTest.Averaging

end

end Papers.quantum_learning_and_measurement
