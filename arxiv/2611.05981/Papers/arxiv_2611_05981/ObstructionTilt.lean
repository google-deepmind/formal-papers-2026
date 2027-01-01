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

public import Papers.arxiv_2611_05981.ObstructionCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential weighting of the finite union bound
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open LocalRepair

variable {n k m r q : ℕ} {a : ℝ}

/-- The exponential weighting parameter for occurrences outside the tree. -/
@[expose] def tilt (k : ℕ) : ℝ := exp 1 * sqrt k

theorem choose_mul_exp (m r : ℕ) (ha : 0 ≤ a) :
    (m.choose r : ℝ) * a ^ r ≤ (m : ℝ) ^ r * exp a := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r m) (pow_nonneg ha r)) ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp a ha r) (by positivity)

theorem choose_exp (m r : ℕ) (ha : 0 ≤ a) :
    (m.choose r : ℝ) * a ^ r ≤ exp (m * a) := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r m) (pow_nonneg ha r)) ?_
  rw [div_mul_eq_mul_div, ← mul_pow]
  exact pow_div_factorial_le_exp _ (by positivity) _

/-- The label choices for both variables and clauses cancel the two powers of j per edge. -/
theorem edge_choices (ha : 0 ≤ a) (n k m r j : ℕ) :
    (n.choose r : ℝ) * m.choose r * (a * pairRate n k j) ^ r ≤
      exp (j : ℝ) ^ 2 * (a * k * forcingMean n k m * exp (-(k : ℝ) / 4)) ^ r := by
  let z := a * ((k : ℝ) / n) ^ 2 / 2 ^ k * exp (-(k : ℝ) / 4)
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 := choose_mul_exp n r (Nat.cast_nonneg (α := ℝ) j)
  have h2 := choose_mul_exp m r (Nat.cast_nonneg (α := ℝ) j)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (pow_nonneg hz r)
  have h3 : a * pairRate n k j = (j : ℝ) * j * z := by unfold pairRate z; ring
  have h4 : a * k * forcingMean n k m * exp (-(k : ℝ) / 4) = n * (m : ℝ) * z := by
    unfold forcingMean z
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  rw [h3, h4, mul_pow, mul_pow, mul_pow, mul_pow]
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

theorem extra_choices (ha : 0 ≤ a) (n k m q j : ℕ) :
    (m.choose q : ℝ) * (a * singleRate n k j) ^ q ≤
      exp (a * forcingMean n k m) ^ j := by
  have hb := choose_exp m q (mul_nonneg ha (single_nonneg n k j))
  rw [← exp_nat_mul]
  exact hb.trans_eq (congrArg exp (by unfold singleRate forcingMean; ring))

theorem count_weighted (ha : 0 ≤ a) (n k m r q : ℕ) :
    a ^ (r + q) * countTerm n k m r q ≤
      (2 * exp 2 * exp (a * forcingMean n k m)) ^ (r + 1) *
        (a * k * forcingMean n k m * exp (-(k : ℝ) / 4)) ^ r := by
  have h := edge_choices ha n k m r (r + 1)
  have g := extra_choices ha n k m q (r + 1)
  have hs := single_nonneg n k (r + 1)
  have hm : 0 ≤ forcingMean n k m := by unfold forcingMean; positivity
  have he := mul_le_mul_of_nonneg_left (mul_le_mul h g (by positivity) (by positivity))
    (show 0 ≤ (2 : ℝ) ^ (r + 1) by positivity)
  have ha' : exp ((r + 1 : ℕ) : ℝ) ^ 2 = exp 2 ^ (r + 1) := by
    rw [← exp_nat_mul, ← exp_nat_mul, Nat.cast_ofNat, mul_comm]
  rw [ha', mul_pow a (pairRate n k (r + 1)), mul_pow a (singleRate n k (r + 1))] at he
  rw [pow_add, countTerm, mul_pow (2 * exp 2), mul_pow (2 : ℝ) (exp 2)]
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end

end

end Papers.arxiv_2611_05981.Obstruction
