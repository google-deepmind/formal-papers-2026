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

public import Papers.arxiv_2611_05981.CoreBounds
public import Papers.arxiv_2611_05981.ObstructionTilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Paying for every proposed set of exceptional vertices
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift

variable {n k a s : ℕ}

/-- Minimum test size used in the union bound. -/
@[expose] def floorSize (n k : ℕ) := (n : ℝ) / k ^ 24

/-- Enlarge only the numerical cutoff when the starting set is tiny. -/
@[expose] def cutoffSize (n k a : ℕ) := max (a : ℝ) (floorSize n k)

theorem entropy (hk : Large k) (n a : ℕ) :
    (n.choose a : ℝ) ≤ exp (k * cutoffSize n k a) := by
  let x := 24 * log k
  have h := Obstruction.choose_exp n a (exp_pos (-x)).le
  have hp := hk.kpos
  have ht : exp (-x) = ((k : ℝ) ^ 24)⁻¹ := by
    rw [exp_neg, show x = (↑(24 : ℕ) : ℝ) * log k by norm_num [x], exp_nat_mul, exp_log hp]
  rw [← exp_nat_mul, ht, ← div_eq_mul_inv, mul_neg, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _), ← exp_add] at h
  have hl := hk.hl
  have hb := hk.hlk
  have h1 : (1 : ℝ) + x ≤ k := by unfold x; nlinarith only [hl, hb]
  have h2 : 0 ≤ x := by unfold x; linarith
  refine h.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ cutoffSize n k a + cutoffSize n k a * x :=
      add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)
    _ ≤ _ := by
      have ha : 0 ≤ cutoffSize n k a := le_max_of_le_left (Nat.cast_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right h1 ha]

theorem many_choices (hk : Large k) (n a s : ℕ)
    (hs : 2 * (k : ℝ) ^ 4 * cutoffSize n k a ≤ s) :
    (n.choose a : ℝ) * exp (-(s : ℝ) / (k : ℝ) ^ 3) ≤ exp (-floorSize n k) := by
  have hp := hk.kpos
  have ht : floorSize n k ≤ (k : ℝ) * cutoffSize n k a :=
    le_trans (le_max_right _ _) (le_mul_of_one_le_left
      (le_max_of_le_left (Nat.cast_nonneg _)) (by linarith only [wide hk]))
  refine (mul_le_mul_of_nonneg_right (entropy hk n a) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, neg_div, ← sub_eq_add_neg, sub_le_iff_le_add,
    ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [hs, mul_le_mul_of_nonneg_right ht (pow_pos hp 3).le]

theorem two_small (hk : Large k) (hn : 0 < n) (ha : (a : ℝ) ≤ 2 * n / (k : ℝ) ^ 13) :
    (4 * (k : ℝ) ^ 5 * a / n) ^ 2 ≤ a / (n : ℝ) * exp (-2) := by
  have hp := hk.kpos
  have hn' : (0 : ℝ) < n := by positivity
  have hw := wide hk
  have h1 : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
  have he : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith only [h1, exp_pos 1]
  have hx : 32 * exp 2 ≤ (k : ℝ) ^ 3 :=
    by linarith only [he, hw, pow_le_pow_right₀ (show (1 : ℝ) ≤ k by linarith) (by decide : 1 ≤ 3)]
  have hy : 16 * (k : ℝ) ^ 10 * a * exp 2 ≤ n := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16 * (k : ℝ) ^ 10))
      (exp_pos _).le).trans ?_
    field_simp
    linarith only [hx]
  rw [exp_neg]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) a)]

theorem double_choices (hk : Large k) (hn : 0 < n) (hl : floorSize n k ≤ a)
    (ha : (a : ℝ) ≤ 2 * n / (k : ℝ) ^ 13) :
    (n.choose a : ℝ) * ((4 * (k : ℝ) ^ 5 * a / n) ^ 2) ^ a ≤ exp (-floorSize n k) := by
  have ht := Obstruction.choose_exp n a (show (0 : ℝ) ≤ a / (n : ℝ) by positivity)
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] at ht
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (two_small hk hn ha) a) (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc, ← exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [hl]

end

end

end Papers.arxiv_2611_05981.CoreLaw
