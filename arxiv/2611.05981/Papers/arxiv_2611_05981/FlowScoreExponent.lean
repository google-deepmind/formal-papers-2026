module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.FlowScoreLaw

/-!
# Radius-dependent rate in the exponential tail bound
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset Augmentation LocalRepair Neighborhood TreeFlow SoftField CoreLaw
open ProbabilityTheory
open scoped Topology NNReal

variable {k L : ℕ}

/-- A polynomial Lipschitz bound at the actual radius L. -/
@[expose] def costBound (k L : ℕ) : ℝ := (k : ℝ) ^ (14 * (L + 1))

theorem cost_le (hk : 2 ≤ k) (L : ℕ) :
    ((2 * k * ballBound k (k ^ 4) L : ℕ) : ℝ) ≤ costBound k L := by
  have hs : ballBound k (k ^ 4) L ≤ (L + 2) * (k ^ 5) ^ (L + 2) := by
    unfold ballBound
    rw [← pow_succ']
    calc
      _ ≤ ∑ _i ∈ range (L + 2), (k ^ 5) ^ (L + 2) :=
        sum_le_sum fun i hi ↦ Nat.pow_le_pow_right (by positivity) (mem_range.mp hi).le
      _ = _ := by simp
  have ht : L + 2 ≤ k ^ (L + 2) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk _)
  have hc : 2 * k * ballBound k (k ^ 4) L ≤ k ^ (14 * (L + 1)) := by
    calc
      _ ≤ k * k * (k ^ (L + 2) * (k ^ 5) ^ (L + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) (hs.trans (Nat.mul_le_mul_right _ ht))
      _ = k ^ (2 + ((L + 2) + 5 * (L + 2))) := by
        rw [pow_add k 2, pow_two k, pow_add k (L + 2), pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  unfold costBound
  exact_mod_cast hc

/-- The exponent coefficient of Lemma 4.11(ii), with absolute constant 40. -/
@[expose] def exponent (k L : ℕ) : ℝ := exp (-40 * ((L : ℝ) + 1) * log k)

theorem exponent_le (hk : 128 ≤ k) (L : ℕ) :
    exponent k L ≤ (1 / (k : ℝ)) ^ 2 /
      (128 * ((k : ℝ) ^ 2 + 1 + 1) * costBound k L ^ 2) := by
  have hk' : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by positivity
  have ho : 1 ≤ (k : ℝ) := by linarith only [hk']
  have ha : 128 * ((k : ℝ) ^ 2 + 1 + 1) ≤ (k : ℝ) ^ 4 := by
    have ht := pow_le_pow_left₀ (by norm_num) hk' 2
    nlinarith only [ht, mul_le_mul_of_nonneg_left ht (sq_nonneg (k : ℝ))]
  have he : exponent k L = ((k : ℝ) ^ (40 * (L + 1)))⁻¹ := by
    rw [exponent, show -40 * ((L : ℝ) + 1) * log k =
        -(((40 * (L + 1) : ℕ) : ℝ) * log k) by push_cast; ring,
      exp_neg, exp_nat_mul, exp_log hp]
  rw [he, one_div, inv_pow, div_eq_mul_inv, ← mul_inv,
    inv_le_inv₀ (by positivity) (by unfold costBound; positivity)]
  calc
    _ ≤ (k : ℝ) ^ 2 * (k ^ 4 * costBound k L ^ 2) := by
      gcongr
    _ = (k : ℝ) ^ (2 + (4 + (14 * (L + 1)) * 2)) := by
      rw [pow_add, pow_add, pow_mul _ _ 2, costBound]
    _ ≤ _ := pow_le_pow_right₀ ho (by omega)

theorem exponent_mul (hk : 128 ≤ k) (L n : ℕ) :
    -((1 / (k : ℝ)) ^ 2 * n) /
        (128 * ((k : ℝ) ^ 2 + 1 + 1) * costBound k L ^ 2) ≤ -exponent k L * n := by
  rw [neg_div, mul_div_right_comm, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (exponent_le hk L) (Nat.cast_nonneg _))

end

end

end Papers.arxiv_2611_05981.FlowScore
