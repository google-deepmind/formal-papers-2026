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

public import Papers.quantum_learning_and_measurement.LearnBridgeScalarResponse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binomial summation, cancellation, and stability of each order
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}
variable {m : ℕ}

theorem choose_div_factorial (hq : q ≤ n) :
    (n.choose q : ℝ) / n.factorial = 1 / ((q.factorial : ℝ) * (n-q).factorial) := by
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hq

theorem moment_empty (M : Bath E a) (K J : Letters 0) (x : Times 0 × Times 0) :
    M.moment K J x = 1 := by
  change inner ℂ M.e M.e = 1
  rw [inner_self_eq_norm_sq_to_K, M.unit]
  simp

namespace Weight
variable (W : Weight)

theorem entries_bound (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (hq : q ≤ n) :
    ‖W.entries T M q (n-q)‖ ≤ (n.choose q : ℝ) * ((3*a*T)^n / n.factorial) := by
  calc
    _ ≤ ∑ K : Letters q, ∑ J : Letters (n-q), ‖W.term T M K J‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ : Letters q, ∑ _ : Letters (n-q),
        (a*T)^(q+(n-q)) / ((q.factorial : ℝ) * (n-q).factorial) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => W.term_bound ha hT _ _ _
    _ = _ := by
      simp only [sum_const, card_univ, list_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hq]
      have he := choose_div_factorial hq
      rw [show 3*a*T = 3*(a*T) by ring, mul_pow 3]
      linear_combination -(3^n*(a*T)^n) * he

theorem layer_bound (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (n : ℕ) :
    ‖W.layer T M n‖ ≤ majorant 1 (6*a*T) n := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun q hq => W.entries_bound ha hT M
    (Nat.lt_succ_iff.mp (mem_range.mp hq)))).trans_eq ?_)
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [majorant, one_mul, ← mul_div_assoc, ← mul_pow]
  ring

theorem layer_zero (T : ℝ) (M : Bath E a) (N : Bath F a) :
    W.layer T M 0 = W.layer T N 0 := by
  simp only [layer, Nat.zero_add, sum_range_one, entries, term, Nat.sub_zero, moment_empty]

theorem layer_difference (ha : 0 < a) (M : Bath E a) (N : Bath F a) (T : ℝ) (n : ℕ) :
    ‖W.layer T M n - W.layer T N n‖ ≤ orderGap T M N n := by
  simp only [layer, entries, orderGap, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun K _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun J _ => W.term_difference ha M N K J T)

end Weight


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
