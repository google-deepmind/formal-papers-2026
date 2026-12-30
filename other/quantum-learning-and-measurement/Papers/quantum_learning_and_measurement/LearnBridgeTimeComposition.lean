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

public import Papers.quantum_learning_and_measurement.LearnBridgeConservation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact composition of Volterra propagators at each intermediate time
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l b r t a x : ℝ} {m n : ℕ}

omit [CompleteSpace E] in
theorem iter_partition (h : Generator F a) (hl : l ≤ b) (hr : b ≤ r) (n : ℕ) :
    iter F l (n+1) r =
      (∫ t in Ico b r, F t * iter F l n t) + iter F l (n+1) b := by
  have hi := (h.integrable l r n).mono_set (Ico_subset_Ico_left hl)
  rw [iter_succ, iter_succ, ← Ico_union_Ico_eq_Ico hl hr,
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico (h.integrable _ _ _) hi, add_comm]

omit [CompleteSpace E] in
theorem v_convolve (h : Generator F a) (b r : ℝ) (v : ℕ → Op E) (n : ℕ) :
    convolve (terms F b r) v (n+1) =
      (∫ t in Ico b r, F t * convolve (terms F b t) v n) + v (n+1) := by
  simp only [convolve, terms, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_range_succ', iter_zero, one_mul, Nat.sub_zero,
    integral_finsetSum _ (fun i _ => Integrable.mul_const (h.integrable b r i) (v (n-i)))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iter_succ, integral_mul_const_of_integrable (h.integrable b r i), Nat.succ_sub_succ]

omit [CompleteSpace E] in
theorem terms_comp (h : Generator F a) (hl : l ≤ b) (hr : b ≤ r) :
    terms F l r = convolve (terms F b r) (terms F l b) := by
  funext n
  induction n generalizing r with
  | zero => rw [convolve_zero]; exact (one_mul (1:Op E)).symm
  | succ n ih =>
    rw [v_convolve h, terms, iter_partition h hl hr]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    exact congrArg (F t * ·) (ih ht.1)

theorem value_comp (h : Generator F a) (hl : l ≤ b) (hr : b ≤ r) (hx : |x| ≤ 1) :
    value (terms F l r) x = value (terms F b r) x * value (terms F l b) x := by
  rw [terms_comp h hl hr, value_convolve (h.controlled ContinuousLinearMap.norm_id_le hr)
    (h.controlled ContinuousLinearMap.norm_id_le hl) hx]


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
