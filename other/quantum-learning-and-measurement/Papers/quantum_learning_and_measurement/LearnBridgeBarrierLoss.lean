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

public import Papers.quantum_learning_and_measurement.LearnBridgeBarrierInverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The log-likelihood increment of a batch under the alternative
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Crossing
open ProductTest Samples Real

variable {X I : Type} [Fintype X] [Fintype I] {P Q : Law X}
    {A c p q s δ w : ℝ} {j r k N : ℕ}
    {Z O : Type} {S : Menu Z} {f : I → O → ℝ} {K : Z → I → ℝ}

open scoped Classical in
/-- `bad` is given by `if s < -ratio P Q x then (1:ℝ) else 0`. -/
def bad (P Q : Law X) (s : ℝ) (x : X) := if s < -ratio P Q x then (1:ℝ) else 0

open scoped Classical in
theorem negative_tail (hp : full P) (hq : full Q) (s : ℝ) :
    P.avg (bad P Q s) ≤ exp (-s) := by
  refine le_trans (b := ∑ x, exp (-s) * Q.p x) (sum_le_sum fun x _ => ?_) ?_
  · unfold bad
    split
    next h =>
      rw [mul_one]
      exact ((div_lt_iff₀ (hq x)).mp ((log_lt_iff_lt_exp (div_pos (hp x) (hq x))).mp
        (show ratio P Q x < -s by linarith))).le
    rw [mul_zero]
    exact mul_nonneg (exp_pos _).le (hq x).le
  rw [← mul_sum,Q.total,mul_one]

open scoped Classical in
theorem negative_value (hp : 0 < p) (hq : 0 < q) :
    p * max 0 (-log (p/q)) ≤ q := by
  rw [← log_inv,inv_div]
  rcases le_total (log (q/p)) 0 with h | h
  · rw [max_eq_left h,mul_zero]
    exact hq.le
  rw [max_eq_right h,mul_comm]
  exact (le_div_iff₀ hp).mp (log_le_self (div_pos hq hp).le)

open scoped Classical in
theorem negative_mean (hp : full P) (hq : full Q) :
    P.avg (fun x => max 0 (-ratio P Q x)) ≤ 1 :=
  (sum_le_sum (s := univ) fun x _ => negative_value (hp x) (hq x)).trans_eq Q.total

open scoped Classical in
theorem positive_mean (hp : full P) (hq : full Q) :
    P.avg (fun x => max 0 (ratio P Q x)) ≤ divergence P Q + 1 := by
  have he (x) : max 0 (ratio P Q x) = ratio P Q x + max 0 (-ratio P Q x) := by
    rcases le_total (ratio P Q x) 0 with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
    rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  simp_rw [he]
  rw [Law.add]
  exact add_le_add le_rfl (negative_mean hp hq)


end Crossing
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
