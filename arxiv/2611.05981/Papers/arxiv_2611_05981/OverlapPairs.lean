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

public import Papers.arxiv_2611_05981.OverlapCentral
public import Papers.arxiv_2611_05981.OverlapIdentity
public import Papers.arxiv_2611_05981.OverlapRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pointwise overlap estimates in Appendix A

The central estimate exploits cancellation at small bias. Away from the
center, a bound on the exponent by `n/32` suffices. At the densities of
Theorem 1.1 this last bound holds for all pairs.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

variable {n k m : ℕ}

theorem central_deviation (hk : 16 ≤ k) (hkn : k ≤ n) (hn : 32 * k ≤ n)
    (hm : (m : ℝ) ≤ 2 ^ k * (n : ℝ)) (x y : Assignment n)
    (hr : |bias (agreement x y)| ≤ 1 / 2) :
    m * |deviation hkn x y| ≤ centralScale k * (energy x y ^ 2 + 1) / n := by
  have hk' : 1 ≤ k := by omega
  exact central_weight hk hkn hm x y (deviation_average hk hkn x y)
    (overlap_t_le hk' hn hr) (fun _ hj ↦ averageProd_bound (abs_agreement x y) hk' hn hr hj)

/-- Pointwise domination by an integrable envelope for the pair sum. -/
theorem pair_exp_le (hk : 16 ≤ k) (hkn : k ≤ n) (hn : 32 * k ≤ n)
    (hn' : 4096000 ≤ n) (ha : centralScale k ≤ 1 / 1000000)
    (hm : (m : ℝ) ≤ 2 ^ k * (n : ℝ)) (x y : Assignment n)
    (hfar : 1 / 2 < |bias (agreement x y)| → (m : ℝ) * |deviation hkn x y| ≤ n / 32) :
    Real.exp (m * |deviation hkn x y|) - 1 ≤ 1 / (2000 * n) * Real.exp (energy x y / 4) := by
  rcases le_or_gt |bias (agreement x y)| (1 / 2) with hr | hr
  · exact central_exp (by exact_mod_cast (show 1 ≤ n by omega))
      (by unfold energy; positivity) (energy_le x y) ha (central_deviation hk hkn hn hm x y hr)
  · refine far_exp (by exact_mod_cast hn') ?_ (hfar hr)
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le 2
    rw [sq_abs] at hh
    unfold energy
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- At connectivity densities the coarse uniform bound alone is sufficient
to treat large biases. -/
theorem connectivity_exponent (hk : 16 ≤ k) (hkn : k ≤ n)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) (x y : Assignment n) :
    (m : ℝ) * |deviation hkn x y| ≤ n / 32 := by
  have hn : 0 < n := by omega
  have hc := center_lower hk
  have hc' : 0 < center k := by linarith
  have hm := (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp hα
  refine (mul_le_mul hm (deviation_global hk hkn x y) (abs_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith

end

end Papers.arxiv_2611_05981.Weighted
