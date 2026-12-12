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

public import Papers.arxiv_2611_05981.ForcingDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth required for the success probability to escape in Lemma 3.3

A bounded increasing function of the centered probability gains a fixed
multiple of the error scale per step. The extra linear term controls steps
starting more than one unit away from the center.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

/-- Success recurrence on the forward Poisson forcing tree. -/
@[expose] def prob (k : ℕ) (μ : ℝ) : ℕ → ℝ
  | 0 => exp (-μ)
  | i + 1 => update k μ (prob k μ i)

theorem prob_mem (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    prob k μ i ∈ Set.Icc (0 : ℝ) 1 := by
  induction i with
  | zero => exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hμ)⟩
  | succ i ih =>
    rw [prob, update]
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hμ) (pow_nonneg (sub_nonneg.mpr ih.2) _))⟩

private def potential (d u : ℝ) := u / (d + |u|) + d * u

private theorem frac_gain {d u v : ℝ} (hd : 0 < d) (huv : u ≤ v) :
    d * (v - u) / ((d + |u|) * (d + |v|)) ≤ v / (d + |v|) - u / (d + |u|) := by
  have h : u * |v| ≤ v * |u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h.trans huv), mul_comm]
    rcases le_total v 0 with h' | h'
    · rw [abs_of_nonpos h', abs_of_nonpos h, mul_neg, mul_neg, mul_comm]
    exact (mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg _)).trans
      (mul_nonneg h' (abs_nonneg _))
  field_simp
  linarith only [h]

private theorem gain {d u v : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hj : (d ^ 2 + u ^ 2) / 8 ≤ v - u) :
    d / 32 ≤ potential d v - potential d u := by
  have huv : u ≤ v := by linarith only [hj, sq_nonneg d, sq_nonneg u]
  have hf := frac_gain hd huv
  unfold potential
  by_cases h : |u| ≤ 1
  · have hv : |v| ≤ |u| + (v - u) := by
      simpa only [add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr huv)] using
        abs_add_le u (v - u)
    have hs : (d + |u|) * (d + |v|) ≤ 32 * (v - u) := by
      have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ d + |u| by positivity)
      have he := mul_le_mul_of_nonneg_right (show d + |u| ≤ 2 by linarith only [h, hd'])
        (sub_nonneg.mpr huv)
      linarith only [hv', he, hj, sq_nonneg (d - |u|), sq_abs u, huv]
    have ht : d / 32 ≤ d * (v - u) / ((d + |u|) * (d + |v|)) := by
      field_simp
      linarith only [hs]
    linarith only [ht, hf, mul_le_mul_of_nonneg_left huv hd.le]
  · have hs : 1 ≤ u ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2
    have he : 1 / 8 ≤ v - u := by linarith only [hj, hs, sq_nonneg d]
    have ht : 0 ≤ v / (d + |v|) - u / (d + |u|) :=
      le_trans (div_nonneg (mul_nonneg hd.le (sub_nonneg.mpr huv)) (by positivity)) hf
    linarith only [ht, hd, mul_le_mul_of_nonneg_left he hd.le]

theorem Large.loglog_sq (h : Large k) : log (log k) ^ 2 ≤ log k := by
  have ht := Real.quadratic_le_exp_of_nonneg (div_nonneg h.bpos.le (show (0 : ℝ) ≤ 2 by norm_num))
  have hs : log (log k) ≤ exp (log (log k) / 2) := by
    linarith only [ht, h.hb, mul_le_mul_of_nonneg_right h.hb h.bpos.le]
  have he := pow_le_pow_left₀ h.bpos.le hs 2
  rwa [sq (exp _), ← Real.exp_add, add_halves, Real.exp_log h.lpos] at he

private theorem potential_bounds (h : Large k) {u : ℝ} (hl : -1 ≤ u)
    (hu : u ≤ 4 * log (log k)) : potential (delta k) u ∈ Set.Icc (-2 : ℝ) 5 := by
  have hp := h.delta_pos
  have hr : |u / (delta k + |u|)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < delta k + |u| by positivity)]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hp.le)
  have ht : delta k * log (log k) ≤ 1 := by
    rw [delta, div_mul_eq_mul_div, ← sq]
    exact (div_le_one h.lpos).mpr h.loglog_sq
  unfold potential
  constructor
  · linarith only [(abs_le.mp hr).1, mul_le_mul_of_nonneg_left hl hp.le, h.delta_le]
  · linarith only [(abs_le.mp hr).2, mul_le_mul_of_nonneg_left hu hp.le, ht]

/-- A first passage in a number of levels linear in the inverse error scale. -/
theorem Large.escape (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k)) :
    ∃ i : ℕ, i * delta k ≤ 257 ∧ 4 * log (log k) ≤ factor k * prob k μ i ∧
      ∀ j < i, factor k * prob k μ j < 4 * log (log k) := by
  let N := ⌈256 / delta k⌉₊
  have hp := h.delta_pos
  have hl : 256 ≤ N * delta k := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : N * delta k ≤ 257 := by
    have hs := Nat.ceil_lt_add_one (show 0 ≤ 256 / delta k by positivity)
    have ht := mul_le_mul_of_nonneg_right hs.le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at ht
    linarith only [ht, h.delta_le]
  have hx : ∃ i : ℕ, i ≤ N ∧ 4 * log (log k) ≤ factor k * prob k μ i := by
    by_contra! hfail
    let u (i : ℕ) := factor k * prob k μ i - 1
    have hb (i : ℕ) (hi : i ≤ N) := potential_bounds h
      (u := u i) (by unfold u; linarith only [mul_nonneg h.factor_pos.le (prob_mem k hμ.1 i).1])
      (by unfold u; linarith only [hfail i hi])
    have he (i : ℕ) (hi : i ≤ N) : i * delta k / 32 - 2 ≤ potential (delta k) (u i) := by
      induction i with
      | zero => simpa only [Nat.cast_zero, zero_mul, zero_div, zero_sub] using (hb 0 hi).1
      | succ i ih =>
        have hj : i ≤ N := by omega
        have ht := gain hp (show delta k ≤ 1 by linarith only [h.delta_le])
          (u := u i) (v := u (i + 1)) (by
            unfold u
            rw [prob, sub_sub_sub_cancel_right]
            exact h.drift hμ.2 (prob_mem k hμ.1 i) (hfail i hj).le)
        rw [Nat.cast_succ]
        linarith only [ht, ih hj]
    linarith only [he N le_rfl, (hb N le_rfl).2, hl]
  obtain ⟨hi, hx'⟩ := Nat.find_spec hx
  refine ⟨Nat.find hx, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp.le).trans hu,
    hx', fun j hj ↦ lt_of_not_ge ?_⟩
  exact fun h' ↦ Nat.find_min hx hj ⟨(le_of_lt hj).trans hi, h'⟩

end

end

end Papers.arxiv_2611_05981.ForcingDrift
