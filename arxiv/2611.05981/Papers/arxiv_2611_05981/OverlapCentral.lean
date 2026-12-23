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

public import Papers.arxiv_2611_05981.OverlapScale
public import Papers.arxiv_2611_05981.WeightedOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central overlaps and a global bound on the clause-weight deviation

The two pointwise estimates are separated from the recurrence of the sampled
products and from the probability distribution of the assignment pair.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset

variable {n k m : ℕ} {R t X : ℝ}

/-- Fourth-power bound after the change of variables `X = n R^2`. -/
private theorem fourth_power (hn : 0 < n) (hk : 1 ≤ k) :
    (n : ℝ) ^ 2 * (|R| + Real.sqrt (2 * (k : ℝ) / n)) ^ 4 ≤
      32 * (k : ℝ) ^ 2 * (((n : ℝ) * R ^ 2) ^ 2 + 1) := by
  let s := Real.sqrt (2 * (k : ℝ) / n)
  have hs : (n : ℝ) * s ^ 2 = 2 * k := by
    unfold s
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have h : (n : ℝ) * (|R| + s) ^ 2 ≤ 2 * (n * R ^ 2) + 4 * k := by
    have hd := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (|R| - s))
    rw [sub_sq, sq_abs] at hd
    rw [add_sq, sq_abs]
    linarith only [hd, hs]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk'
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  change (n : ℝ) ^ 2 * (|R| + s) ^ 4 ≤ _
  linarith only [hsq, sq_nonneg (2 * (n * R ^ 2) - 4 * k),
    mul_le_mul_of_nonneg_right hkk (sq_nonneg (n * R ^ 2)), sq_nonneg (n * R ^ 2)]

private theorem central_prefactor (hk : 16 ≤ k) (hm : (m : ℝ) ≤ 2 ^ k * (n : ℝ)) :
    (m : ℝ) * (((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2) ≤ 4 * n / (2 : ℝ) ^ k := by
  have hc := center_lower hk
  have hc' : 0 < center k := by linarith
  have hs : 1 ≤ 4 * center k ^ 2 := by nlinarith
  field_simp
  linarith only [hm, mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2 : ℝ) ^ k * n)]

/-- Conversion of the sampled-product estimate into the bound on `m |f(R)|`. -/
theorem central_weight (hk : 16 ≤ k) (hkn : k ≤ n) (hm : (m : ℝ) ≤ 2 ^ k * (n : ℝ))
    (x y : Assignment n) {H : ℕ → ℝ}
    (hid : deviation hkn x y = (((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2) *
      ∑ j ∈ Icc 4 k, (k.choose j : ℝ) * H j)
    (ht : |bias (agreement x y)| + Real.sqrt (2 * (k : ℝ) / n) ≤ 3 / 4)
    (hH : ∀ j ≤ k, |H j| ≤ (|bias (agreement x y)| + Real.sqrt (2 * (k : ℝ) / n)) ^ j) :
    m * |deviation hkn x y| ≤ centralScale k * (energy x y ^ 2 + 1) / n := by
  have hn : 0 < n := by omega
  let t := |bias (agreement x y)| + Real.sqrt (2 * (k : ℝ) / n)
  have ht0 : 0 ≤ t := by unfold t; positivity
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2),
    ← mul_assoc]
  refine (mul_le_mul (central_prefactor hk hm) (high_sum_le ht0 ht hH)
    (abs_nonneg _) (by positivity)).trans ?_
  have hf : (n : ℝ) ^ 2 * t ^ 4 ≤ 32 * (k : ℝ) ^ 2 * (energy x y ^ 2 + 1) :=
    fourth_power hn (by omega)
  calc
    _ = 16 * (7 / 8 : ℝ) ^ k * ((n : ℝ) ^ 2 * t ^ 4) / n := by
      rw [show (7 / 8 : ℝ) = (7 / 4) / 2 by norm_num, div_pow (7 / 4 : ℝ) 2]
      field_simp
      ring
    _ ≤ 16 * (7 / 8 : ℝ) ^ k * (32 * (k : ℝ) ^ 2 * (energy x y ^ 2 + 1)) / n := by
      gcongr
    _ = _ := by unfold centralScale; ring

open BooleanFunction (walshChar)

/-- Without any condition on the overlap, a Walsh sum is bounded by the
number of its terms. This is sharp at equal assignments. -/
theorem deviation_global (hk : 16 ≤ k) (hkn : k ≤ n) (x y : Assignment n) :
    |deviation hkn x y| ≤ ((2 : ℝ) ^ k)⁻¹ / center k := by
  have hc : 0 < center k := by linarith [center_lower hk]
  have hn : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  let f (s : Scope n k) (A : Finset ↥s.val) :=
    walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)
  have hs (s : Scope n k) : |∑ A ∈ high s, f s A| ≤ 2 ^ k * center k := by
    rw [center_eq_card s, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have he (A : Finset ↥s.val) : |f s A| = 1 := by
      unfold f
      rcases BooleanFunction.walshChar_eq_one_or_neg_one A (forbiddenSigns s x) with h | h <;>
        rcases BooleanFunction.walshChar_eq_one_or_neg_one A (forbiddenSigns s y) with g | g <;>
        rw [h, g] <;> norm_num
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [he]
  have ht : |∑ s : Scope n k, ∑ A ∈ high s, f s A| ≤ n.choose k * (2 ^ k * center k) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ ↦ hs s).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, card_scope]
  rw [deviation_eq hk hkn, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2), abs_div, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hn.le)
    (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2)).trans_eq ?_
  field_simp

end

end Papers.arxiv_2611_05981.Weighted
