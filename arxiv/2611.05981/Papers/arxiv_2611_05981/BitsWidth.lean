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

public import Papers.arxiv_2611_05981.BitsCollision
public import Papers.arxiv_2611_05981.BitsDecode
import Mathlib.Tactic.Linarith

/-!
# Fixed bit lengths for the ideal formula and schedule experiment
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

section

open Finset

variable {n k m t r : ℕ}

/-- Number of bits sufficient for a crude upper bound on the size of the ideal tape space. -/
@[expose] def tapeExponent (n k m t : ℕ) := (n + k) * m + (n + 1) * t

/-- A key length large enough to use two attempts without any probability slack. -/
@[expose] def width (n k m t : ℕ) := 1 + tapeExponent n k m t + (m + t + 2 * n)

theorem tape_card (n k m t : ℕ) : Fintype.card (Tape n k m t) ≤ 2 ^ tapeExponent n k m t := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    card_randomClause, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, tapeExponent,
    pow_add, pow_mul, pow_mul, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow n k)) _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)

theorem tape_pos (hn : 0 < n) (hk : k ≤ n) (m t : ℕ) :
    0 < Fintype.card (Tape n k m t) := by
  rw [Fintype.card_prod]
  refine Nat.mul_pos (card_formulaDraw_pos hk) ?_
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  positivity

theorem width_bound (n k m t : ℕ) :
    2 * Fintype.card (Tape n k m t) * ((m + t) * n ^ 2) ≤ 2 ^ width n k m t := by
  rw [width, pow_add, pow_add, pow_one, pow_add, mul_comm 2 n, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (tape_card n k m t))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

theorem good_freq (n k m t r : ℕ) :
    freq (good n k m t r) = freq (distinct n r) ^ (m + t) := by
  rw [good, freq_prod, freq_pi, freq_pi, freq_prod, freq_prod, freq_univ, freq_univ,
    mul_one, pow_add]

theorem good_loss (hn : 0 < n) (hk : k ≤ n) (m t : ℕ) :
    1 - 1 / (2 * (Fintype.card (Tape n k m t) : ℝ)) ≤
      freq (good n k m t (width n k m t)) := by
  let N := Fintype.card (Tape n k m t)
  let w := width n k m t
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (tape_pos hn hk m t)
  have hh : 2 * (N : ℝ) * (((m + t : ℕ) : ℝ) * (n : ℝ) ^ 2) ≤ 2 ^ w := by
    exact_mod_cast width_bound n k m t
  have hd : ((m + t : ℕ) : ℝ) * (n ^ 2 / (2 : ℝ) ^ w) ≤ 1 / (2 * (N : ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact hh
  rw [good_freq]
  have ha : -1 ≤ freq (distinct n w) := le_trans (by norm_num) (freq_nonneg _)
  refine le_trans ?_ (one_add_mul_sub_le_pow ha (m + t))
  have hq := mul_le_mul_of_nonneg_left (distinct_freq n w) (Nat.cast_nonneg (α := ℝ) (m + t))
  change 1 - 1 / (2 * (N : ℝ)) ≤ 1 + ((m + t : ℕ) : ℝ) * (freq (distinct n w) - 1)
  linarith only [hq, hd]

end

end

end Papers.arxiv_2611_05981.FairBits
