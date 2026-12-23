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

public import Papers.arxiv_2611_05981.SoftFieldPrediction
public import Papers.arxiv_2611_05981.ConnectivityPlanted
public import Papers.arxiv_2611_05981.RepairMean
import Mathlib.Tactic.Linarith

/-!
# Uniform analytic lower bound in the remaining density interval
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter Connectivity Escape LocalRepair

variable {k n m r : ℕ} {a : ℝ}

theorem Width.layers (h : Width k a)
    (hr : (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * a) :
    r + 1 ≤ 2 * k + 4 ∧ r + 1 ≤ ⌈log k ^ 6⌉₊ := by
  have hb := h.big
  have hl : 1 ≤ log k := by linarith only [h.lge, hb.one]
  have he : ((r + 1 : ℕ) : ℝ) ≤ log k := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ a ^ 2 := hr.trans ((mul_le_mul_of_nonneg_right hb.depth hb.pos.le).trans_eq
        (pow_two a).symm)
      _ ≤ a ^ 16 := pow_le_pow_right₀ hb.one (by decide)
      _ ≤ log k := by linarith only [h.bound, pow_nonneg hb.pos.le 16]
  have hk : r + 1 ≤ k := by exact_mod_cast he.trans (log_le_self h.kpos.le)
  have hc : log k ≤ log k ^ 6 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ hl (by decide))
  refine ⟨by omega, ?_⟩
  exact_mod_cast (he.trans hc).trans (Nat.le_ceil (log k ^ 6))

theorem Width.spare (h : Width k a) :
    8 * entropyTolerance k ≤ log k ^ 10 / k := by
  have hl : 1000 ≤ log k := by linarith only [h.lge, h.big.one]
  have he : 8 * 8192 ≤ log k ^ 2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hl 2]
  rw [entropyTolerance, ite_eq_left (by have := h.degree; omega), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ h.kpos.le
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg h.lpos.le 8)]

theorem Width.params (h : Width k a) (hlo : entropyDensity k < (m : ℝ) / n)
    (hhi : (m : ℝ) / n ≤ endpoint k) :
    ∃ P, RateRange k a P ∧ P.rate = forcingMean n k m := by
  have hk := h.kpos
  have hl : log k / 2 ≤ forcingMean n k m := by
    have he : log k - 8 * log (log k) - log 32768 ≤ forcingMean n k m := by
      rw [entropyDensity, ite_eq_left (by have := h.degree; omega)] at hlo
      unfold forcingMean
      rw [div_mul_eq_mul_div] at hlo
      exact (le_div_iff₀ (by positivity)).mpr (by
        have hh := (div_lt_iff₀ hk).mp hlo
        linarith only [hh])
    linarith only [he, h.bound, h.scale, h.big.base, h.big.power (m := 16) (by decide),
      log_le_self (by norm_num : (0 : ℝ) ≤ 32768)]
  have hu : forcingMean n k m ≤ log k + log (log k) + gammaStar - 1 / a := by
    rw [endpoint, connectivityDensity, ite_eq_left h.degree, h.root,
      div_mul_eq_mul_div] at hhi
    unfold forcingMean
    exact (div_le_iff₀ (by positivity)).mpr (by
      have hh := (le_div_iff₀ hk).mp hhi
      linarith only [hh])
  have hp := h.lpos
  have hd : 0 < k - 1 := by have := h.degree; omega
  exact ⟨⟨k - 1, forcingMean n k m, a ^ 12, hd, lt_of_lt_of_le (by positivity) hl⟩,
    ⟨h, rfl, rfl, hl, hu.trans (le_add_of_nonneg_right (by positivity))⟩, rfl⟩

/-- This concerns the analytic functional. The equality to the free-size
payoff on the planted reveal tree is a separate distributional step. -/
theorem eventual_prediction :
    ∀ᶠ k : ℕ in atTop, ∀ n m : ℕ, entropyDensity k < (m : ℝ) / n →
      (m : ℝ) / n ≤ endpoint k →
      ∃ (P : Params) (r : ℕ) (θ : ℝ), P.d = k - 1 ∧ P.rate = forcingMean n k m ∧
        P.T = (max 1 (log (log k))) ^ (3 / 4 : ℝ) ∧ P.rate ≤ 2 * log k ∧
        θ ∈ Set.Icc (0 : ℝ) 1 ∧ r + 1 ≤ 2 * k + 4 ∧ r + 1 ≤ ⌈log k ^ 6⌉₊ ∧
        8 * entropyTolerance k ≤ P.predicted r θ := by
  filter_upwards [eventual_width] with k hw
  obtain ⟨a, ha⟩ := hw
  intro n m hlo hhi
  obtain ⟨P, h, he⟩ := ha.params hlo hhi
  obtain ⟨r, θ, ht, hr, hu⟩ := h.predicted
  obtain ⟨h₁, h₂⟩ := ha.layers hr
  exact ⟨P, r, θ, h.d, he, h.T.trans ha.radius.symm, h.rate_le, ht, h₁, h₂, ha.spare.trans hu⟩

end

end

end Papers.arxiv_2611_05981.SoftField
