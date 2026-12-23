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

public import Papers.arxiv_2611_05981.ForcingDriftSuccess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of the conditional size recurrence in Lemma 3.3

To control the multiplicative factors in the recurrence, compare one factor
with the squared ratio of two successive shifted positive parts. This ratio
telescopes up to an exponential of the number of levels times the error scale.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

/-- Number of clauses per level in the conditional size recurrence. -/
@[expose] def rate (k : ℕ) (μ p : ℝ) := μ * (1 - (1 - p) ^ (k - 1))

/-- Conditional expected size recurrence for the first-success choice rule. -/
@[expose] def weight (k : ℕ) (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => 1 + rate k μ (prob k μ i) * weight k μ i

theorem rate_bounds {μ p : ℝ} (hμ : 0 ≤ μ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rate k μ p ∈ Set.Icc (0 : ℝ) μ := by
  have ht := sub_nonneg.mpr hp.2
  exact ⟨mul_nonneg hμ (sub_nonneg.mpr (pow_le_one₀ ht (sub_le_self _ hp.1))),
    mul_le_of_le_one_right hμ (sub_le_self _ (pow_nonneg ht _))⟩

theorem weight_pos (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) : 0 < weight k μ i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (rate_bounds (k := k) hμ (prob_mem k hμ i)).1 ih.le)

private theorem hit_bound {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    1 - (1 - p) ^ d ≤ d * p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_right
      (pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self 1 hp.1) (n := d)) hp.1]

theorem Large.rate_le (h : Large k) {μ p : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : rate k μ p ≤ (1 + delta k) * (factor k * p) := by
  have hb : mean k ≤ (1 + delta k) * base k := by
    have hx := mul_le_mul_of_nonneg_left (show log k ≤ base k from
      le_add_of_nonneg_right h.bpos.le) h.delta_pos.le
    rw [h.delta_mul] at hx
    linarith only [h.mean_bounds.2, hx, h.hb]
  have ht : 1 - (1 - p) ^ (k - 1) ≤ k * p :=
    (hit_bound hp _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le k 1)) hp.1)
  refine (mul_le_mul_of_nonneg_left ht hμ.1).trans ?_
  rw [factor]
  linarith only [mul_le_mul_of_nonneg_right (hμ.2.trans hb) (mul_nonneg h.kpos.le hp.1)]

/-- Shifted positive part of the centered success probability. -/
@[expose] def gauge (k : ℕ) (p : ℝ) := delta k + max (factor k * p - 1) 0

theorem delta_le_gauge (k : ℕ) (p : ℝ) : delta k ≤ gauge k p :=
  le_add_of_nonneg_right (le_max_right _ _)

private theorem gauge_ratio {d u v : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (hu : 0 ≤ u) (huv : (1 - 10 * d) * u ^ 2 ≤ 2 * (v - u)) :
    (1 + d) * (u + 1) * (d + u) ^ 2 ≤ exp (14 * d) * (d + v) ^ 2 := by
  have h1 : (u - 11 * d * (u + 1)) * (d + u) ≤ 2 * (v - u) := by
    linarith only [huv, mul_nonneg hd.le (sq_nonneg u), mul_nonneg (sq_nonneg d) hu,
      mul_nonneg hd.le hu, sq_nonneg d]
  have h2 : (1 - 11 * d) * (u + 1) * (d + u) ^ 2 ≤ (d + v) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right h1 (add_nonneg hd.le hu), sq_nonneg (v - u)]
  have h3 : 1 + d ≤ exp (14 * d) * (1 - 11 * d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
      (by linarith : 0 ≤ 1 - 11 * d))
    linarith only [hd, mul_le_mul_of_nonneg_left hd' hd.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  linarith only [mul_le_mul_of_nonneg_right h3
    (show 0 ≤ (u + 1) * (d + u) ^ 2 by positivity)]

/-- One factor in the size recursion is bounded by a ratio that telescopes. -/
theorem Large.rate_gauge (h : Large k) {μ p : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : factor k * p ≤ 4 * log (log k)) :
    rate k μ p * gauge k p ^ 2 ≤ exp (14 * delta k) * gauge k (update k μ p) ^ 2 := by
  refine (mul_le_mul_of_nonneg_right (h.rate_le hμ hp) (sq_nonneg _)).trans ?_
  rcases le_total 1 (factor k * p) with hz | hz
  · have hd := h.drift hμ.2 hp hu
    have hn : 0 ≤ factor k * update k μ p - 1 := by
      linarith only [hd, hz, sq_nonneg (delta k), sq_nonneg (factor k * p - 1)]
    rw [gauge, gauge, max_eq_left (sub_nonneg.mpr hz), max_eq_left hn]
    have ht := gauge_ratio h.delta_pos h.delta_le (sub_nonneg.mpr hz)
      (v := factor k * update k μ p - 1) (by
        rw [sub_sub_sub_cancel_right]
        exact h.drift_above hμ.2 hp hz hu)
    rwa [sub_add_cancel] at ht
  · rw [gauge, max_eq_right (sub_nonpos.mpr hz), add_zero]
    have hd := h.delta_pos
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hz).trans
      ((show 1 + delta k ≤ 14 * delta k + 1 by linarith).trans (Real.add_one_le_exp _)))
      (pow_le_pow_left₀ hd.le (delta_le_gauge _ _) 2) (sq_nonneg _) (Real.exp_pos _).le

end

end

end Papers.arxiv_2611_05981.ForcingDrift
