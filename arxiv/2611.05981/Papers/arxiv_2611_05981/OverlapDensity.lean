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

public import Papers.arxiv_2611_05981.ConnectivityDensity
public import Papers.arxiv_2611_05981.WeightedRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density bounds for noncentral overlaps in Appendix A

We retain the fixed extra unit of density allowed by the deterministic estimate
in Lemma 2.8. The correction from the weight's center uses at most one quarter
of the logarithmic gap to `log 2`. The overlap count uses another quarter.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Filter

private theorem eventual_center_error :
    ∀ᶠ k : ℕ in atTop,
      ((2 : ℝ) ^ k)⁻¹ * (1 + low k) ≤ (1 / Real.log k) / 256 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually_le_const (show (0 : ℝ) < 1 / 512 by positivity)] with k hk h
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hL := Real.log_pos hk'
  have hk0 := zero_lt_one.trans hk'
  rw [inv_pow] at h
  have hK : 1 + (low k : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by
    linarith only [two_low_le hk, one_le_pow₀ hk'.le (n := 3)]
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hL]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity))
      (Real.log_le_self hk0.le) hL.le (by positivity)) ?_
  linarith only [h]

private theorem eventual_count_cost :
    ∀ᶠ k : ℕ in atTop, 8 * Real.log k / k + 1 / (k : ℝ) ≤ (1 / Real.log k) / 4 := by
  have ht := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    ht.eventually_le_const (show (0 : ℝ) < 1 / 36 by positivity)] with k hk hL h
  change 1 ≤ Real.log k at hL
  have hL0 := zero_lt_one.trans_le hL
  change Real.log k ^ 2 / k ≤ 1 / 36 at h
  rw [div_le_iff₀ (by positivity)] at h
  field_simp
  linarith only [h, le_self_pow₀ hL (show (2 : ℕ) ≠ 0 by decide)]

private theorem density_adjustment {A u r w : ℝ} (hw : 0 ≤ w) (hu : u ≤ w)
    (hr : w ≤ r / 256) (hw' : w ≤ 1 / 256) (hA : A * u = Real.log 2 - r + u) :
    A * u ≤ 1 ∧ A * (u / (1 - w)) ≤ Real.log 2 - 3 * r / 4 := by
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hB : Real.log 2 - 3 * r / 4 ≤ 1 := by linarith
  refine ⟨by linarith, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by linarith), mul_one_sub]
  linarith only [hA, hr, hu, hw, mul_le_of_le_one_left hw hB]

/-- The noncentral-overlap estimates hold uniformly up to the density threshold
of Lemma 2.8 plus one. The last bound keeps a gap of `1 / (2 * log k)`. -/
theorem eventual_overlap_density :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧ 1 + (low k : ℝ) ≤ (2 : ℝ) ^ k / 256 ∧
      countDensity k + 1 ≤ (2 : ℝ) ^ k ∧
      (countDensity k + 1) * (((2 : ℝ) ^ k)⁻¹ / center k) + 8 * Real.log k / k +
        1 / (k : ℝ) ≤ Real.log 2 - 1 / (2 * Real.log k) := by
  filter_upwards [eventually_ge_atTop 16, eventual_center_error, eventual_count_cost,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with k hk hw hcost hL
  change 1 ≤ Real.log k at hL
  have hw' : ((2 : ℝ) ^ k)⁻¹ * (1 + low k) ≤ 1 / 256 := by
    refine hw.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact one_div_le_one_div_of_le zero_lt_one hL |>.trans_eq (div_one _)
  have heq : (countDensity k + 1) * ((2 : ℝ) ^ k)⁻¹ =
      Real.log 2 - 1 / Real.log k + ((2 : ℝ) ^ k)⁻¹ := by
    rw [countDensity, ite_eq_left (by omega), add_mul, one_mul, mul_comm ((2 : ℝ) ^ k),
      mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  obtain ⟨hd, hratio⟩ := density_adjustment (by positivity)
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      hw hw' heq
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [inv_mul_eq_div, div_le_iff₀ (by positivity)] at hw'
    linarith only [hw']
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at hd
    exact hd
  · rw [center, show 1 / (2 * Real.log k) = (1 / Real.log k) / 2 by ring]
    linarith only [hratio, hcost]

end

end Papers.arxiv_2611_05981.Weighted
