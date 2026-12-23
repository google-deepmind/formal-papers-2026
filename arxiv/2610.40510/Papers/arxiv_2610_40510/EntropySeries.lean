module

/-
Formalization of Eq. (5) and Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to
the Replica Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A common entropy expansion for the Ising and coloring edge factors

The constant and linear terms cancel when one compares two message laws with the
same mean. The remaining expansion has nonnegative coefficients.
-/

public section
namespace Papers.arxiv_2610_40510

/-- Taylor expansion of the entropy of `1 - x` after adding back the linear term. -/
lemma shiftedEntropy_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ (n + 2) / (((n : ℝ) + 1) * (n + 2)))
      ((1 - x) * Real.log (1 - x) + x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one] at h'
  have hs := (h.mul_left x).sub h'
  rw [show x * -Real.log (1 - x) - (-Real.log (1 - x) - x) =
    (1 - x) * Real.log (1 - x) + x by ring] at hs
  refine hs.congr_fun fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one, show n + 1 + 1 = n + 2 by rfl]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, pow_succ' x (n + 1)]
  field_simp
  ring

end Papers.arxiv_2610_40510
