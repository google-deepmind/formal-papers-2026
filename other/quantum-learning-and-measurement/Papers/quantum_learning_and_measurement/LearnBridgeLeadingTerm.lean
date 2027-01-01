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

public import Papers.quantum_learning_and_measurement.LearnBridgeConvolution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first nonzero degree in a composed instrument
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Series

variable {R S x : ℝ} {m n k : ℕ}
  {A : Type*} [NormedRing A]
  {u v : ℕ → A}

/-- `Begins` is given by `∀ n < k, u n = 0`. -/
def Begins (u : ℕ → A) (k : ℕ) := ∀ n < k, u n = 0

theorem Begins.convolve (hu : Begins u m) (hv : Begins v n) :
    Begins (convolve u v) (m+n) := by
  intro k hk
  unfold Series.convolve
  apply sum_eq_zero
  intro i hi'
  have hi₀ := mem_range.mp hi'
  by_cases hi : i < m
  · rw [hu i hi, zero_mul]
  rw [hv _ (by omega : k-i < n), mul_zero]

theorem leading_product (hu : Begins u m) (hv : Begins v n) :
    convolve u v (m+n) = u m * v n := by
  rw [convolve, sum_eq_single_of_mem m (mem_range.mpr (by omega)), Nat.add_sub_cancel_left]
  intro i hi' hi
  have hi₀ := mem_range.mp hi'
  rcases lt_or_gt_of_ne hi with h | h
  · rw [hu i h, zero_mul]
  rw [hv _ (by omega : m+n-i < n), mul_zero]

theorem convolve_zero (u v : ℕ → A) : convolve u v 0 = u 0 * v 0 := by
  simp [convolve]

theorem convolve_one (u v : ℕ → A) : convolve u v 1 = u 0 * v 1 + u 1 * v 0 := by
  rw [convolve, sum_range_succ, sum_range_one]

/-- `constant` is given by `if n = 0 then c else 0`. -/
def constant (c : A) (n : ℕ) := if n = 0 then c else 0

theorem controlled_constant {c : A} (hc : ‖c‖ ≤ 1) : Controlled (constant c) 0 := by
  intro n
  cases n with
  | zero => simpa [constant, bound] using hc
  | succ n => simp [constant, bound]

theorem value_constant [NormedAlgebra ℂ A] (x : ℝ) (c : A) :
    value (constant c) x = c := by
  unfold value
  rw [tsum_eq_single 0]
  · simp [constant]
  intro i hi
  simp [constant, hi]


end QuantumLearning.Control.Series
end

end Papers.quantum_learning_and_measurement
