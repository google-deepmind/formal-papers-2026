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

public import Papers.quantum_learning_and_measurement.LearnBridgeSkew

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact conservation by telescoping across a fixed total degree
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l r t a x : ℝ} {m n : ℕ}

omit [CompleteSpace E] in
theorem iter_zero (F : ℝ → Op E) (l r : ℝ) : iter F l 0 r = 1 := rfl

omit [CompleteSpace E] in
theorem iter_succ (F : ℝ → Op E) (l : ℝ) (n : ℕ) (r : ℝ) :
    iter F l (n+1) r = ∫ s in Ico l r, F s * iter F l n s := rfl

theorem flux_product (h : Generator F a) (hs : Skew F) (l r : ℝ) (m n : ℕ) :
    star (iter F l (m+1) r) * iter F l (n+1) r =
      -flux F l r m (n+1) + flux F l r (m+1) n := by
  have hf : IntegrableOn (fun s => star (F s * iter F l m s)) (Ico l r) :=
    (dagger (E := E)).integrable_comp (h.integrable l r m)
  rw [star_iter h, iter_succ F l n, product_rule hf (h.integrable l r n)]
  congr 1
  · rw [flux, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
    rw [star_mul, hs t, mul_neg, neg_mul, iter_succ F l n]
  rw [flux]
  refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
  rw [← star_iter h, mul_assoc]

theorem flux_partial (h : Generator F a) (hs : Skew F) (l r : ℝ) (hm : m ≤ n) :
    (∑ i ∈ Finset.range (m+1), star (iter F l i r) * iter F l (n+1-i) r) =
      flux F l r m (n-m) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, Nat.sub_zero, iter_zero, star_one, one_mul,
      flux_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega),
      show n+1-(m+1) = n-(m+1)+1 by omega, flux_product h hs,
      show n-(m+1)+1 = n-m by omega, add_neg_cancel_left]

theorem flux_cancel (h : Generator F a) (hs : Skew F) (l r : ℝ) (n : ℕ) :
    convolve (adj (terms F l r)) (terms F l r) (n+1) = 0 := by
  unfold convolve adj terms
  simp_rw [← ContinuousLinearMap.star_eq_adjoint]
  rw [Finset.sum_range_succ, flux_partial h hs l r (le_refl n), Nat.sub_self, Nat.sub_self,
    iter_zero, mul_one, flux_last h hs, add_neg_cancel]


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
