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

public import Papers.arxiv_2611_05981.OverlapBound
public import Papers.arxiv_2611_05981.OverlapAgreement
public import Papers.arxiv_2611_05981.OverlapNear
public import Papers.arxiv_2611_05981.OverlapDensity
public import Papers.arxiv_2611_05981.CountThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overlap bound and the two conclusions of Lemma 2.8

Away from almost identical pairs, either the central estimate or the full
Walsh sum suffices. For the remaining pairs we count the Hamming ball with a
generating function and use the maximum possible clause correlation. This
establishes the bound uniformly up to the solution-count density plus one.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Filter
open scoped Topology

variable {n k m : ℕ}

namespace Weighted

private theorem near_small (hk : 16 ≤ k) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((Real.log 2 - 1 / (2 * Real.log k)) * n) ≤
      (2 : ℝ) ^ n / (20 * n) := by
  have hl := Real.log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hr : 0 < 1 / (2 * Real.log k) := by positivity
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(1 / (2 * Real.log k)) * n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hr).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_le_const (show (0 : ℝ) < 1 / 20 by norm_num),
    eventually_gt_atTop 0] with n h hn
  rw [sub_eq_add_neg, add_mul, Real.exp_add, mul_comm (Real.log 2), Real.exp_nat_mul,
    Real.exp_log (by norm_num), le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ n)]

private theorem near_row (hk : 16 ≤ k) (hkn : k ≤ n)
    (hd : (countDensity k + 1) * (((2 : ℝ) ^ k)⁻¹ / center k) + 8 * Real.log k / k +
      1 / (k : ℝ) ≤ Real.log 2 - 1 / (2 * Real.log k))
    (hn : Real.exp ((Real.log 2 - 1 / (2 * Real.log k)) * n) ≤ (2 : ℝ) ^ n / (20 * n))
    (hm : (m : ℝ) ≤ (countDensity k + 1) * n) (x : Assignment n) :
    (∑ y : Assignment n with (1 - 8 / (k : ℝ)) * n < ((agreements x y).card : ℝ),
      Real.exp (m * |deviation hkn x y|)) ≤ (2 : ℝ) ^ n / (20 * n) := by
  have hc : 0 < center k := by linarith [center_lower hk]
  let c := ((2 : ℝ) ^ k)⁻¹ / center k
  have he (y : Assignment n) :
      Real.exp (m * |deviation hkn x y|) ≤ Real.exp (m * c) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_left (deviation_global hk hkn x y)
      (Nat.cast_nonneg m))
  refine (sum_le_sum fun y _ ↦ he y).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (near_pair_count hk x) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine le_trans (Real.exp_monotone ?_) hn
  have hmc := mul_le_mul_of_nonneg_right hm (by unfold c; positivity : 0 ≤ c)
  unfold c at *
  linarith only [hmc, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The overlap bound of Appendix A for all sufficiently large widths,
with the threshold in `n` independent of the number of clauses. -/
theorem eventual_overlap :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ countDensity k + 1 → OverlapBound hkn m := by
  filter_upwards [eventual_overlap_density, eventual_centralScale] with k hd ha
  obtain ⟨hk, hlow, hcount, hd⟩ := hd
  filter_upwards [near_small hk, eventually_ge_atTop (32 * k), eventually_ge_atTop 4096000]
    with n hs hn hn'
  intro hkn m hα
  have hn0 : 0 < n := by omega
  have hm := (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp hα
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg n))
  refine overlap_of_rows hk hkn hn hn' ha hm' _ (near_row hk hkn hd hs hm) ?_
  intro x y hy _
  have hxy : ((agreements x y).card : ℝ) ≤ (1 - 8 / (k : ℝ)) * n :=
    le_of_not_gt fun h ↦ hy (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (mul_le_mul hm' (deviation_away hk hkn x y hxy hlow) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  field_simp

end Weighted

open scoped Classical in
/-- Lemma 2.8, including an arbitrary vanishing additive slack in the density.
Both conclusions hold simultaneously throughout the indicated range. -/
theorem solution_count_lower :
    ∀ᶠ k : ℕ in atTop, ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ countDensity k + δ n →
        1 - 1 / (2 * (n : ℝ)) ≤
          (∑ d : FormulaDraw n k m with CountCut d, drawMass hkn d) ∧
        Real.exp ((n : ℝ) / (2 * Real.log k)) ≤
          (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) / cutoffFactor n k m := by
  filter_upwards [Weighted.eventual_overlap, eventual_cutoff_lower_of_tendsto,
    eventually_ge_atTop 16] with k hov hcut hk
  intro δ hδ
  filter_upwards [hov, hcut δ hδ, hδ.eventually_le_const zero_lt_one, eventually_ge_atTop k]
    with n ho hc hs hkn
  refine ⟨hkn, fun m hm ↦ ⟨?_, hc m hm⟩⟩
  have h := Weighted.cutoff_of_overlap hk hkn (ho hkn m (hm.trans (add_le_add_right hs _)))
  have ht := sum_filter_add_sum_filter_not univ (CountCut (n := n) (k := k) (m := m))
    (drawMass hkn)
  rw [sum_drawMass] at ht
  linarith only [ht, h]

end

end Papers.arxiv_2611_05981
