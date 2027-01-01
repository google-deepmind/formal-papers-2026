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

public import Papers.arxiv_2611_05981.ForcingDriftDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Last two generations of the success recurrence

Once the scaled iterate reaches four times the iterated logarithm, the
next step is already large on the scale of a single clause. One further
level makes the probability of a failed root less than one sixty-fourth.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

theorem update_mono {μ p q : ℝ} (k : ℕ) (hμ : 0 ≤ μ) (hpq : p ≤ q) (hq : q ≤ 1) :
    update k μ p ≤ update k μ q := by
  apply Real.exp_monotone
  exact mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hq) (by linarith) _) (neg_nonpos.mpr hμ)

private theorem threshold_step (h : Large k) {μ p : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    (hp : p ≤ 1) (he : 4 * log (log k) ≤ factor k * p) :
    log k ^ 2 / (2 * k) ≤ update k μ p := by
  let q := 4 * log (log k) / factor k
  have hL := h.lpos
  have hb := h.bpos
  have hs := h.factor_pos
  have hq : q ≤ p := (div_le_iff₀ hs).mpr (by rwa [mul_comm p])
  refine le_trans ?_ (update_mono k hμ.1 hq hp)
  have ht := h.update_lower hμ.2 (show q ∈ Set.Icc (0 : ℝ) 1 from
    ⟨div_nonneg (by positivity) hs.le, hq.trans hp⟩)
  have hq' : factor k * q = 4 * log (log k) := mul_div_cancel₀ _ hs.ne'
  dsimp only at ht
  rw [hq'] at ht
  have h1 : (4 * log (log k) - 1) ^ 2 / log k ≤ log (log k) / 2 := by
    rw [div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right h.hbl hb.le, h.hb, sq_nonneg (log (log k))]
  have h2 : log k ^ 3 ≤ factor k * update k μ q := by
    rw [← Real.exp_log (by positivity : 0 < log k ^ 3), Real.log_pow, Nat.cast_ofNat]
    exact le_trans (Real.exp_monotone (by linarith only [h1, h.hb, h.eps_pos])) ht
  apply le_of_mul_le_mul_left _ hs
  refine le_trans ?_ h2
  have hk := h.kpos
  unfold factor base
  field_simp
  linarith only [h.hbl, hL]

private theorem final_step (h : Large k) {μ p : ℝ} (hμ : μ ≤ mean k)
    (hp : p ≤ 1) (he : log k ^ 2 / (2 * k) ≤ p) :
    63 / 64 ≤ update k μ p := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h.hk
  have hk' := h.kpos
  have hL := h.lpos
  have hexp : (1 - p) ^ (k - 1) ≤ exp (-(log k ^ 2 / 4)) := by
    have ht := pow_le_pow_left₀ (sub_nonneg.mpr hp)
      (show 1 - p ≤ exp (-p) by linarith only [Real.add_one_le_exp (-p)]) (k - 1)
    rw [← Real.exp_nat_mul, Nat.cast_sub (by have := h.hk; omega), Nat.cast_one] at ht
    refine ht.trans (Real.exp_monotone ?_)
    have hp0 := le_trans (by positivity : 0 ≤ log k ^ 2 / (2 * k)) he
    rw [div_le_iff₀ (by positivity)] at he
    linarith only [he, mul_le_mul_of_nonneg_right hk hp0]
  have hsmall : 2 * log k * exp (-(log k ^ 2 / 4)) ≤ 1 / 64 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (log k ^ 2 / 4), mul_le_mul_of_nonneg_right h.hl hL.le,
      h.hl]
  have ha := (mul_le_mul (hμ.trans h.mean_le) hexp
    (pow_nonneg (sub_nonneg.mpr hp) _) (by positivity)).trans hsmall
  unfold update
  exact le_trans (by linarith only [ha]) (Real.add_one_le_exp _)

/-- Two successive updates suffice after the first passage. -/
theorem Large.after_escape (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    {i : ℕ} (he : 4 * log (log k) ≤ factor k * prob k μ i) :
    63 / 64 ≤ prob k μ (i + 2) :=
  final_step h hμ.2 (prob_mem k hμ.1 (i + 1)).2
    (threshold_step h hμ (prob_mem k hμ.1 i).2 he)

/-- An explicit logarithmic depth for a high success probability. -/
theorem Large.success (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k)) :
    ∃ t : ℕ, t ≤ 26 * log k ∧ 63 / 64 ≤ prob k μ t := by
  obtain ⟨i, hi, he, _⟩ := h.escape hμ
  refine ⟨i + 2, ?_, h.after_escape hμ he⟩
  rw [Nat.cast_add, Nat.cast_ofNat]
  have ht := mul_le_mul_of_nonneg_right hi h.lpos.le
  rw [mul_assoc, h.delta_mul] at ht
  linarith only [h.hl, ht, mul_le_mul_of_nonneg_left h.hb (Nat.cast_nonneg i)]

end

end

end Papers.arxiv_2611_05981.ForcingDrift
