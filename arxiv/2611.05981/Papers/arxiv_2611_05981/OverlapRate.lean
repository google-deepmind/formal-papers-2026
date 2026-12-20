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

public import Papers.arxiv_2611_05981.ConnectivityOverlap
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing coefficient in the normalized overlap bound

For any fixed positive integer multiplier, the scaled endpoint of Theorem 1.1
eventually lies below the solution-count threshold. Bernoulli's inequality
then transfers the Appendix A bound at the amplified count back to the
original count, dividing its coefficient by the multiplier.
-/

namespace Papers.arxiv_2611_05981

public section

open Filter Finset

namespace Weighted

/-- Amplifying the number of clauses by a natural factor multiplies the
exponential test by at least the same factor. -/
theorem pairMean_exp_mul_le {n k : ℕ} (hkn : k ≤ n) (m L : ℕ) :
    L * pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) ≤
      pairMean (fun x y ↦ Real.exp (↑(L * m) * |deviation hkn x y|) - 1) := by
  rw [pairMean, pairMean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  rw [Nat.cast_mul, mul_assoc, Real.exp_nat_mul _ L, le_sub_iff_add_le']
  exact one_add_mul_sub_le_pow ((neg_nonpos.mpr zero_le_one).trans (Real.exp_pos _).le) L

end Weighted

namespace Connectivity

open SoftField Weighted

/-- Any fixed multiple of the connectivity endpoint eventually lies in the
range of the weighted second moment. -/
theorem eventual_mul_endpoint (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * endpoint k ≤ countDensity k := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually_ge_atTop 4,
    (hr.const_mul (2 * (L : ℝ))).eventually_le_const (by norm_num :
      2 * (L : ℝ) * 0 < 1 / 4)] with k hk hl h
  change 4 ≤ Real.log k at hl
  change 2 * (L : ℝ) * (Real.log k / k) ≤ 1 / 4 at h
  have hp : 0 < Real.log k := by linarith
  have hsub := div_nonneg zero_le_one
    (Real.rpow_nonneg (Real.log_nonneg (show 1 ≤ Real.log k by linarith)) (1 / 16 : ℝ))
  have hc : 1 / 4 ≤ Real.log 2 - 1 / Real.log k := by
    linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num),
      one_div_le_one_div_of_le (by norm_num) hl]
  rw [endpoint, connectivityDensity, ite_eq_left hk, countDensity, ite_eq_left (by omega),
    div_mul_eq_mul_div, mul_div_assoc, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.trans hc)) (by positivity)
  rw [mul_comm 2 (L : ℝ), mul_assoc, ← mul_div_assoc 2]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by linarith only [Real.log_le_sub_one_of_pos hp, gammaStar_bounds.2, hsub])
    (Nat.cast_nonneg k)) (Nat.cast_nonneg L)

/-- The relative variance and exponential overlap test are uniformly bounded
by any prescribed positive multiple of `1 / n` at the full endpoint, taking
the width large first and the number of variables large second. -/
theorem eventual_endpoint_overlap_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ endpoint k →
      n * relativeVariance hkn m ≤
        n * pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) ∧
      n * pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) ≤ ε := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
  have hL0 := lt_trans (by positivity : 0 < 1 / ε) hL
  filter_upwards [eventual_overlap, eventual_mul_endpoint L, eventually_ge_atTop 16]
    with k ho hα hk
  filter_upwards [ho, eventually_ge_atTop k] with n hn hkn
  refine ⟨hkn, ?_⟩
  intro m hm
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hd : ((L * m + 1 : ℕ) : ℝ) / n ≤ countDensity k + 1 := by
    rw [Nat.cast_succ, add_div, Nat.cast_mul, mul_div_assoc]
    exact add_le_add ((mul_le_mul_of_nonneg_left hm hL0.le).trans hα)
      (div_le_one_of_le₀ hn1 (by positivity))
  refine ⟨mul_le_mul_of_nonneg_left (relativeVariance_le hk hkn m) (Nat.cast_nonneg _), ?_⟩
  apply le_of_mul_le_mul_left _ hL0
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ((pairMean_exp_mul_le hkn m L).trans
    (pairMean_exp_lt hk hkn (hn hkn _ hd)).le) (Nat.cast_nonneg _)).trans ?_
  have hn0 := zero_lt_one.trans_le hn1
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith only [hn0, mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hL) hn0]

end Connectivity

end

end Papers.arxiv_2611_05981
