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

public import Papers.quantum_learning_and_measurement.UnitaryOutcomes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Returning every lost component to the nominal mode without a flag
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



/-- Last-reset decomposition of the channel which returns every discarded
component to the vacuum. The index counts coherent steps since the last
reset. It is an analysis variable, never read or used for feedback. -/
def renewed (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | m+1, 0 => 1 - ∑ j ∈ Finset.range (m+1), renewed z m j * z (j+1)
  | m+1, j+1 => renewed z m j

variable {z : ℕ → ℝ}

theorem renewed_sum (hz : z 0 = 1) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), renewed z m j * z j = 1 := by
  cases m with
  | zero => simp [renewed,hz]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [renewed,hz,mul_one]
    ring

theorem renewed_nonneg (hz : z 0 = 1) (ht : ∀ j, z (j + 1) ≤ z j) (m j : ℕ) :
    0 ≤ renewed z m j := by
  induction m generalizing j with
  | zero => simp [renewed]; split <;> norm_num
  | succ m ih =>
    cases j with
    | succ j => exact ih j
    | zero =>
      rw [renewed,sub_nonneg]
      exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (ih i)).trans_eq
        (renewed_sum hz m)

theorem renewed_nominal (hz : ∀ j, z j = 1) (m j : ℕ) :
    renewed z m j = if j = m then 1 else 0 := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases j with
    | zero => simp [renewed,hz,ih]
    | succ j => simp [renewed,ih]

theorem renewed_diff {z : ℝ → ℕ → ℝ}
    (hz : ∀ j, HasDerivAt (fun t => z t j) 0 0) (m j : ℕ) :
    HasDerivAt (fun t => renewed (z t) m j) 0 0 := by
  induction m generalizing j with
  | zero => simpa only [renewed] using hasDerivAt_const (0:ℝ) (if j = 0 then (1:ℝ) else 0)
  | succ m ih =>
    cases j with
    | succ j => simpa only [renewed] using ih j
    | zero =>
      have hw := HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun i _ => (ih i).mul (hz (i+1)))
      simpa only [renewed,Pi.mul_apply,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,neg_zero]
        using hw.const_sub 1

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
