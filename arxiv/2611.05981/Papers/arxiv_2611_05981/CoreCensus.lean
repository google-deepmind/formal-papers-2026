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

public import Papers.arxiv_2611_05981.CoreSurvival
public import Papers.arxiv_2611_05981.CoreDeviation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sufficient frequency estimates for the two core bounds
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {s : ℕ}

/-- A size at which at most the comparison fraction has been removed. -/
@[expose] def Enough (k n s : ℕ) := (1 - fraction k) * n ≤ (s : ℝ)

/-- Observations at a level in the nested model, over all n rows. -/
@[expose] def checkAt (s : ℕ) (j : Fin 3) (i : Fin n) (y : Row n) :=
  y.degree (segment i (s - 1)) = j

/-- The two simultaneous frequency checks. -/
@[expose] def Accurate (k s : ℕ) (r : Fin n → Row n) :=
  (tally (checkAt s 0) r : ℝ) < fraction k * n ∧
    (tally (checkAt s 1) r : ℝ) < (1 / (k : ℝ) + margin k) * n

theorem rate_gap (hk : Large k) :
    (1 / (k : ℝ) + margin k) * (k - 1 : ℝ) ≤ 1 - 1 / (2 * k : ℝ) := by
  have hp := hk.kpos
  have hw := wide hk
  have ht : margin k ≤ 1 / (2 * (k : ℝ) ^ 2) := by
    have hh : 2 ≤ (k : ℝ) ^ 4 := le_trans (by linarith only [hw])
      (le_self_pow₀ (by linarith only [hw]) (by decide : (4 : ℕ) ≠ 0))
    exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht)
    (by linarith only [hw] : (0 : ℝ) ≤ k - 1)).trans ?_
  field_simp
  linarith

theorem count_gap (hk : Large k) (hn : 8 * k ≤ n) (hs : Enough k n s) :
    (1 - 1 / (2 * k : ℝ)) * n ≤ (1 - 1 / (8 * k : ℝ)) * (s - 1 : ℝ) := by
  have hp := hk.kpos
  have hw := wide hk
  have hx := fraction_upper hk
  have hl : 8 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 ≤ 1 / (8 * k : ℝ) * n := by field_simp; exact hl
  have ht : fraction k ≤ 1 / (8 * k : ℝ) :=
    hx.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have ha : (1 - 2 * (1 / (8 * k : ℝ))) * n ≤ (s : ℝ) - 1 := by
    unfold Enough at hs
    linarith only [hm, hs, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)]
  have hb : 0 ≤ 1 - 1 / (8 * k : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hb)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  field_simp
  linarith

theorem enough_many (hk : Large k) (hn : 0 < n) (hs : Enough k n s) :
    (1 - 3 / (2 * k * log k)) * n < (s : ℝ) := by
  have hp := hk.kpos
  have hl := hk.lpos
  have hb : fraction k < 3 / (2 * k * log k) := by
    rw [fraction, div_lt_div_iff₀ hk.factor_pos (by positivity), ForcingDrift.factor]
    unfold base
    nlinarith only [mul_pos hp hl, mul_pos hp hk.bpos]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (sub_lt_sub_left hb _) (by positivity)) hs

theorem enough_few (hk : Large k) (hn : 8 * k ≤ n) (hs : Enough k n s)
    (ha : Accurate k s r) :
    (tally (checkAt s 1) r : ℝ) * (k - 1 : ℝ) ≤ (1 - 1 / (8 * k : ℝ)) * (s - 1 : ℝ) := by
  refine (mul_le_mul_of_nonneg_right ha.2.le
    (by linarith only [wide hk] : (0 : ℝ) ≤ k - 1)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (rate_gap hk) (Nat.cast_nonneg _)).trans
    (count_gap hk hn hs)

end

end

end Papers.arxiv_2611_05981.CoreLaw
