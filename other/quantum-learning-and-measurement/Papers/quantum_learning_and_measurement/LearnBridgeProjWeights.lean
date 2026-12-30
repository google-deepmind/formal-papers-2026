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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjAdd

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Power budget for the centered sum recurrence
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable {K : ℕ → ℝ} {x y : ℝ}

open scoped Classical in
/-- `momentCost` in power budget for the centered sum recurrence. -/
def momentCost (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 2^(2*(n+1)) * (momentCost K n * K 1 + K (n+1))

open scoped Classical in
theorem momentCost_nn (hK : ∀ j, 0 ≤ K j) (j : ℕ) : 0 ≤ momentCost K j := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih =>
    rw [momentCost]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih (hK _)) (hK _))

open scoped Classical in
theorem cash (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^j * y ≤ (x+y)^(j+1) - x^(j+1) := by
  rw [le_sub_iff_add_le',pow_succ,← mul_add,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) _)
    (add_nonneg hx hy)

open scoped Classical in
theorem grow (hK : ∀ j, 0 ≤ K j) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    momentCost K (j+1) * x^(j+1) + 2^(2*(j+1)) *
      (momentCost K j * x^j * (K 1 * y) + K (j+1)*y^(j+1)) ≤
        momentCost K (j+1) * (x+y)^(j+1) := by
  rw [← le_sub_iff_add_le',← mul_sub,momentCost,mul_assoc _ (_+_),add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (cash hx hy j)
      (mul_nonneg (momentCost_nn hK j) (hK _))
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr (subadd hx hy (by omega))) (hK _)


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
