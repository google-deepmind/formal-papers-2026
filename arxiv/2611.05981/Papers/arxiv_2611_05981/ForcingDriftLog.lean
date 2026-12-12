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

public import Papers.arxiv_2611_05981.ForcingDriftScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound for the logarithmic recurrence of Lemma 3.3

A second-order bound for the probability that every child fails and a
lower bound on the logarithm suffice. Completing the square about 1 gives
an explicit uniform comparison without a Taylor remainder.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

private theorem miss_bound {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    (1 - p) ^ d ≤ 1 - d * p + (d * p) ^ 2 / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp.2)).trans ?_
    linarith only [mul_nonneg (sq_nonneg ((d : ℝ) * p)) hp.1, sq_nonneg p]

private theorem log_one_add_lower {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 ≤ log (1 + t) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 + t by positivity))
  rw [Real.log_inv] at h
  have he : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    field_simp
    linarith only [show 0 ≤ t ^ 3 by positivity]
  linarith only [he, h]

private theorem mean_gap (h : Large k) :
    -1 - 1 / (2 * log k) + 5 * eps k ≤ log (factor k) - mean k := by
  have hL := h.lpos
  have hb := h.bpos
  have hA : base k = log k * (1 + log (log k) / log k) := by
    unfold base
    field_simp
  have ht := log_one_add_lower (div_nonneg hb.le hL.le)
  rw [factor, Real.log_mul h.kpos.ne' (show 0 < base k from add_pos hL hb).ne', hA,
    Real.log_mul hL.ne' (by positivity)]
  unfold mean base eps
  field_simp at ht ⊢
  linarith only [ht]

private theorem quadratic_cost {L b K z : ℝ} (hL : 1000 ≤ L) (hb : 10 ≤ b)
    (hK : L ^ 2 ≤ K) (hz : 0 ≤ z) :
    1 / (2 * L) - 1 / (2 * (L + b)) + 2 * z / K + z ^ 2 / (L + b) ^ 2 +
      (z - 1) ^ 2 / (2 * (L + b)) ≤ b ^ 2 / L ^ 2 + (z - 1) ^ 2 / L := by
  have h0 : 0 < L := by linarith
  have hb0 : 0 < b := by linarith
  have hA : L ≤ L + b := le_add_of_nonneg_right hb0.le
  have h1 : 1 / (2 * L) - 1 / (2 * (L + b)) ≤ b / (2 * L ^ 2) := by
    field_simp
    linarith only [sq_nonneg b]
  have h2 := div_le_div_of_nonneg_left (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hz)
    (by positivity) hK
  have h3 := div_le_div_of_nonneg_left (sq_nonneg z) (by positivity)
    (pow_le_pow_left₀ h0.le hA 2)
  have h4 := div_le_div_of_nonneg_left (sq_nonneg (z - 1)) (by positivity)
    (show 2 * L ≤ 2 * (L + b) by linarith)
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg (z - 1)),
    mul_le_mul_of_nonneg_right hb hb0.le, hb, sq_nonneg (z - 2), sq_nonneg (z - 1)]

private theorem mean_gain (h : Large k) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let z := factor k * p
    1 / (2 * log k) - eps k + z - (z - 1) ^ 2 / log k ≤
      mean k * (1 - (1 - p) ^ (k - 1)) := by
  let A := base k
  let z := factor k * p
  have hL := h.lpos
  have hA : 0 < A := add_pos hL h.bpos
  have hk := h.kpos
  have hp0 := hp.1
  have hz : 0 ≤ z := mul_nonneg h.factor_pos.le hp0
  have h1 : 1 / (2 * log k) - eps k + z - (z - 1) ^ 2 / log k ≤
      z + z / A - 2 * z / k - (z ^ 2 / (2 * A) + z ^ 2 / A ^ 2) := by
    have he := quadratic_cost h.hl h.hb h.hlk hz
    change 1 / (2 * log k) - 1 / (2 * A) + 2 * z / k + z ^ 2 / A ^ 2 +
      (z - 1) ^ 2 / (2 * A) ≤ eps k + (z - 1) ^ 2 / log k at he
    rw [show (z - 1) ^ 2 / (2 * A) =
      z ^ 2 / (2 * A) - z / A + 1 / (2 * A) by ring] at he
    linarith only [he]
  have hm := miss_bound hp (k - 1)
  rw [Nat.cast_sub (by have := h.hk; omega), Nat.cast_one] at hm
  have h2 : z + z / A - 2 * z / k ≤ mean k * ((k - 1 : ℝ) * p) := by
    have hx := mul_le_mul_of_nonneg_right h.mean_bounds.1
      (mul_nonneg (show (0 : ℝ) ≤ k - 1 by have := h.hl; nlinarith [h.hlk]) hp0)
    change (A + 1) * _ ≤ _ at hx
    change (k : ℝ) * A * p + (k * A * p) / A - 2 * (k * A * p) / k ≤ _
    field_simp
    have hA1 : 1 ≤ A := by unfold A base; linarith only [h.hl, h.bpos]
    linarith only [hx, mul_le_mul_of_nonneg_right hA1 hp0]
  have h3 : mean k * (((k - 1 : ℝ) * p) ^ 2 / 2) ≤
      z ^ 2 / (2 * A) + z ^ 2 / A ^ 2 := by
    have hs : 0 ≤ (k - 1 : ℝ) * p := by
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := h.hk; omega)
      exact mul_nonneg (sub_nonneg.mpr h1) hp0
    refine (mul_le_mul h.mean_bounds.2 (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hs (show (k - 1 : ℝ) * p ≤ k * p by linarith only [hp0]) 2)
      (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)
      (show 0 ≤ base k + 2 from add_nonneg hA.le (by norm_num))).trans ?_
    change (A + 2) * _ ≤ ((k : ℝ) * A * p) ^ 2 / (2 * A) + ((k : ℝ) * A * p) ^ 2 / A ^ 2
    field_simp
    exact le_of_eq (by ring)
  exact h1.trans (by linarith only [h2, h3, mul_le_mul_of_nonneg_left hm h.mean_pos.le])

/-- Uniform lower comparison for the scaled success update. -/
theorem Large.update_lower (h : Large k) {μ p : ℝ} (hμ : μ ≤ mean k)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let z := factor k * p
    exp (z - 1 + 4 * eps k - (z - 1) ^ 2 / log k) ≤ factor k * update k μ p := by
  dsimp only [update]
  conv_rhs => lhs; rw [← Real.exp_log h.factor_pos]
  rw [← Real.exp_add]
  apply Real.exp_monotone
  have hm := mul_le_mul_of_nonneg_right hμ (pow_nonneg (sub_nonneg.mpr hp.2) (k - 1))
  linarith only [mean_gap h, mean_gain h hp, hm]

end

end

end Papers.arxiv_2611_05981.ForcingDrift
