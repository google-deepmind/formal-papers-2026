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

public import Papers.arxiv_2611_05981.SquareVariance
public import Papers.arxiv_2611_05981.TreeFlowGain

/-!
# Uniform accuracy at the escape depth
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary Filter

variable {k r : ℕ} {L a : ℝ} {P : Params}

theorem allowance_exp (P : Params) (r : ℕ) :
    allowance P r ≤ 4 * exp (r * (2 * P.rate) + P.rate + P.d * (-(1 / 10))) := by
  have hp := P.pos
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 2 * P.rate)
    (show 1 + 2 * P.rate ≤ exp (2 * P.rate) by linarith only [add_one_le_exp (2 * P.rate)]) r
  have hh : eta P.d ≤ exp (-(1 / 10)) ^ P.d :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by linarith only [add_one_le_exp (-(1 / 10))]) P.d
  unfold allowance
  have hn := eta_pos P.d
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [exp_add, exp_add, exp_nat_mul, exp_nat_mul]
  ring

theorem allowance_small (hw : Width k a) (hk : log k ^ 2 ≤ (k : ℝ) / 1000)
    (hd : P.d = k - 1) (hL : P.rate ≤ 2 * log k)
    (hr : (r : ℝ) ≤ (2 * (depthConstant + 1) + 3) * a) : allowance P r ≤ 1 / 2 := by
  have hr' : (r : ℝ) ≤ log k := by
    have ht := mul_le_mul_of_nonneg_right hw.big.depth hw.big.pos.le
    linarith only [hr, ht, pow_le_pow_right₀ hw.big.one (show 2 ≤ 16 by decide),
      hw.bound, pow_nonneg hw.big.pos.le 16]
  have ht : (P.d : ℝ) = k - 1 := by
    rw [hd, Nat.cast_sub (by have := hw.degree; omega), Nat.cast_one]
  have hl : 1 ≤ log k := by linarith only [hw.lge, hw.big.one]
  have hu := mul_le_mul hr' (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 2))
    (mul_nonneg (by norm_num) P.pos.le) hw.lpos.le
  have hg : r * (2 * P.rate) + P.rate + P.d * (-(1 / 10)) ≤ -7 := by
    linarith only [hu, ht, hk, hL, hl, pow_le_pow_right₀ hl (show 1 ≤ 2 by decide)]
  refine (allowance_exp P r).trans ((mul_le_mul_of_nonneg_left (exp_monotone hg)
    (by norm_num)).trans ?_)
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp 7]

/-- Choice of a bounded depth and a thinning probability, independent of cutoff. -/
theorem select_depth (hw : Width k a) (hk : log k ^ 2 ≤ (k : ℝ) / 1000)
    (hd : P.d = k - 1) (hT : P.T = a ^ 12)
    (hL : P.rate ≤ log k + log (log k) + gammaStar - 1 / a) :
    ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * a ∧
      log k ^ 10 / k ≤ P.predicted r θ ∧ allowance P (r + 1) ≤ 1 / 2 := by
  rcases le_total P.rate (log k / 2) with h | h
  · have ht := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 2 * (depthConstant + 1) + 3 by linarith only [depthConstant_pos]) hw.big.one
    refine ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simpa using ht,
      (TreeFlow.low_rate hw h).trans (TreeFlow.depth_one P ?_), ?_⟩
    · rw [hT]
      exact pow_nonneg hw.big.pos.le _
    exact allowance_small hw hk hd (by linarith only [h, hw.lpos]) (by simpa using ht)
  have hp : RateRange k a P := ⟨hw, hd, hT, h,
    hL.trans (le_add_of_nonneg_right (one_div_pos.mpr hw.lpos).le)⟩
  obtain ⟨r, θ, hθ, hr, hpred⟩ := hp.predicted
  exact ⟨r, θ, hθ, hr, hpred, allowance_small hw hk hd hp.rate_le (by simpa using hr)⟩

end

end

end Papers.arxiv_2611_05981.Square
