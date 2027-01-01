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

public import Papers.arxiv_2611_05981.ForcingDriftLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drift past the slow region of the complete forcing tree recurrence

A global quadratic bound gives progress on both sides of the comparison
point. Above it, a sharper quadratic coefficient controls growth of the
selected tree's conditional expected size.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

/-- The square root of the error parameter. -/
@[expose] def delta (k : ℕ) := log (log k) / log k

theorem Large.delta_pos (h : Large k) : 0 < delta k := div_pos h.bpos h.lpos

theorem Large.delta_le (h : Large k) : delta k ≤ 1 / 1000 :=
  (div_le_iff₀ h.lpos).mpr (by linarith only [h.hbl])

theorem delta_sq (k : ℕ) : delta k ^ 2 = eps k := by rw [delta, div_pow, eps]

theorem Large.delta_mul (h : Large k) : delta k * log k = log (log k) :=
  div_mul_cancel₀ _ h.lpos.ne'

theorem Large.inv_le_delta (h : Large k) : 1 / log k ≤ delta k :=
  div_le_div_of_nonneg_right (by linarith only [h.hb]) h.lpos.le

private theorem quadratic_lower {w : ℝ} (hw : -2 ≤ w) :
    1 + w + w ^ 2 / 4 ≤ exp w := by
  have hs := pow_le_pow_left₀ (show 0 ≤ w / 2 + 1 by linarith)
    (Real.add_one_le_exp (w / 2)) 2
  rw [sq (exp _), ← Real.exp_add, add_halves] at hs
  linarith only [hs]

private theorem log_loss (h : Large k) {u : ℝ} (hu : u ≤ 4 * log (log k)) :
    u * (u ^ 2 / log k) ≤ 4 * delta k * u ^ 2 := by
  have ht := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  have := h.lpos
  unfold delta
  field_simp
  linarith only [ht]

private theorem drift_left (h : Large k) {u : ℝ} (hu : -1 ≤ u) (hn : u ≤ 0) :
    (delta k ^ 2 + u ^ 2) / 8 ≤
      exp (u + 4 * eps k - u ^ 2 / log k) - (u + 1) := by
  rw [delta_sq]
  have ht : u ^ 2 / log k ≤ u ^ 2 / 1000 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h.hl
  have hs : u ^ 2 ≤ 1 := by nlinarith only [hu, hn]
  have hp := h.eps_pos
  have hw : -2 ≤ u + 4 * eps k - u ^ 2 / log k := by linarith
  linarith only [quadratic_lower hw, hp, ht, sq_nonneg u,
    mul_le_mul_of_nonneg_right hu hp.le,
    mul_nonpos_of_nonpos_of_nonneg hn (div_nonneg (sq_nonneg u) h.lpos.le),
    sq_nonneg (4 * eps k - u ^ 2 / log k)]

private theorem drift_right (h : Large k) {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 4 * log (log k)) :
    4 * delta k ^ 2 + (1 / 2 - 5 * delta k) * u ^ 2 ≤
      exp (u + 4 * eps k - u ^ 2 / log k) - (u + 1) := by
  rw [delta_sq]
  have ht : u ^ 2 / log k ≤ delta k * u ^ 2 := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h.inv_le_delta (sq_nonneg _)
  have hw : 0 ≤ u + 4 * eps k - u ^ 2 / log k := by
    have ha : u / log k ≤ 4 * delta k := by
      rw [delta, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hu h.lpos.le
    rw [sq, mul_div_assoc]
    linarith only [h.eps_pos, hp, mul_le_mul_of_nonneg_left
      (ha.trans (show 4 * delta k ≤ 1 by linarith only [h.delta_le])) hp]
  linarith only [Real.quadratic_le_exp_of_nonneg hw, ht, log_loss h hu,
    mul_nonneg hp h.eps_pos.le, sq_nonneg (4 * eps k - u ^ 2 / log k)]

/-- The rescaled success probability gains at least a quadratic increment
until reaching four times the iterated logarithm. -/
theorem Large.drift (h : Large k) {μ p : ℝ} (hμ : μ ≤ mean k) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : factor k * p ≤ 4 * log (log k)) :
    (delta k ^ 2 + (factor k * p - 1) ^ 2) / 8 ≤
      factor k * update k μ p - factor k * p := by
  let u := factor k * p - 1
  have hv : u + 1 = factor k * p := sub_add_cancel _ _
  have he := h.update_lower hμ hp
  change exp (u + 4 * eps k - u ^ 2 / log k) ≤ _ at he
  change (delta k ^ 2 + u ^ 2) / 8 ≤ _
  rcases le_total u 0 with hn | hn
  · have hm : -1 ≤ u := by linarith only [hv, mul_nonneg h.factor_pos.le hp.1]
    linarith only [hv, he, drift_left h hm hn]
  · have hm : u ≤ 4 * log (log k) := by linarith only [hv, hu]
    linarith only [hv, he, drift_right h hn hm, sq_nonneg u, sq_nonneg (delta k),
      mul_le_mul_of_nonneg_right h.delta_le (sq_nonneg u)]

/-- The sharper one-sided drift keeps the leading quadratic coefficient. -/
theorem Large.drift_above (h : Large k) {μ p : ℝ} (hμ : μ ≤ mean k) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hn : 1 ≤ factor k * p) (hu : factor k * p ≤ 4 * log (log k)) :
    (1 - 10 * delta k) * (factor k * p - 1) ^ 2 ≤
      2 * (factor k * update k μ p - factor k * p) := by
  have ht := drift_right h (sub_nonneg.mpr hn)
    (show factor k * p - 1 ≤ 4 * log (log k) by linarith only [hu])
  linarith only [h.update_lower hμ hp, ht, sq_nonneg (delta k)]

end

end

end Papers.arxiv_2611_05981.ForcingDrift
