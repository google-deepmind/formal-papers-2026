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

public import Papers.arxiv_2611_05981.WeightedFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted moment ratio in Lemma 2.8

The first three nonconstant Fourier levels have `(k ^ 3 + 5 * k) / 6` monomials.
For widths at least sixteen the center of the clause weight is at least one half.
An estimate for one clause then gives the ratio bound for every clause count.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

variable {k : ℕ}

/-- The exact number of monomials of degrees one through three. -/
theorem low_identity (k : ℕ) :
    6 * (low k : ℝ) = (k : ℝ) ^ 3 + 5 * k := by
  by_cases hk : 2 ≤ k
  · have h₂ : k.choose 2 * 2 = k * (k - 1) := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq k 1
    have h₃ : k.choose 3 * 3 = k.choose 2 * (k - 2) := Nat.choose_succ_right_eq k 2
    have h₂' : (k.choose 2 : ℝ) * 2 = k * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h₂
    have h₃' : (k.choose 3 : ℝ) * 3 = k.choose 2 * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h₃
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h₂'
    rw [Nat.cast_sub hk, Nat.cast_ofNat] at h₃'
    rw [low, Nat.cast_add, Nat.cast_add, Nat.choose_one_right]
    linarith only [h₂', h₃', congrArg (fun x : ℝ => x * k) h₂']
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · norm_num [low, Nat.choose]
    · norm_num [low, Nat.choose]

/-- Estimate for the three low levels used in the weighted moment ratio. -/
theorem two_low_le (hk : 2 ≤ k) : 2 * (low k : ℝ) ≤ (k : ℝ) ^ 3 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 4 ≤ (k : ℝ) ^ 2 := by nlinarith
  linarith only [low_identity k, hk', mul_le_mul_of_nonneg_right hs
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem cube_plus_two_le (hk : 16 ≤ k) : (k : ℝ) ^ 3 + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
    have hp := sub_nonneg.mpr hk'
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    linarith only [ih, hk', mul_nonneg hp (sq_nonneg (k : ℝ)),
      mul_nonneg hp (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Lower bound on the expected clause weight. -/
theorem center_lower (hk : 16 ≤ k) : 1 / 2 ≤ center k := by
  have h : ((2 : ℝ) ^ k)⁻¹ * (1 + low k) ≤ 1 / 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith only [cube_plus_two_le hk, two_low_le (show 2 ≤ k by omega)]
  rw [center]
  linarith

private theorem one_clause (hk : 16 ≤ k) :
    (1 - ((2 : ℝ) ^ k)⁻¹) * (center k * (center k + ((2 : ℝ) ^ k)⁻¹)) ≤
      Real.exp ((k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2) * center k ^ 2 := by
  let ε := ((2 : ℝ) ^ k)⁻¹
  have hw := center_lower hk
  have hw0 : 0 < center k := by linarith
  have hs : (low k : ℝ) ≤ (k : ℝ) ^ 3 * center k := by
    linarith only [two_low_le (show 2 ≤ k by omega),
      mul_le_mul_of_nonneg_left hw (show 0 ≤ (k : ℝ) ^ 3 by positivity)]
  calc
    _ = center k ^ 2 + ε ^ 2 * low k * center k := by unfold ε center; ring
    _ ≤ center k ^ 2 + ε ^ 2 * ((k : ℝ) ^ 3 * center k) * center k := by gcongr
    _ = ((k : ℝ) ^ 3 * ε ^ 2 + 1) * center k ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)

/-- Weighted ratio bound in the proof of Lemma 2.8, with the positive denominator
cleared and `Γ n = m k ^ 3 ε₀ ^ 2`. -/
theorem ratio_bound (hk : 16 ≤ k) (n m : ℕ) :
    (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m *
        (2 ^ n * (center k * (center k + ((2 : ℝ) ^ k)⁻¹)) ^ m) ≤
      Real.exp (m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2) * (2 ^ n * center k ^ m) ^ 2 := by
  have hw : 0 < center k := by linarith [center_lower hk]
  have he : 0 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have h := pow_le_pow_left₀ (by positivity) (one_clause hk) m
  rw [mul_pow, mul_pow (Real.exp _), ← Real.exp_nat_mul, ← mul_assoc (m : ℝ)] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (show 0 ≤ ((2 : ℝ) ^ n) ^ 2 by positivity)).trans ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

end

end Papers.arxiv_2611_05981.Weighted
