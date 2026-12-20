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

public import Papers.arxiv_2611_05981.SoftFieldCost
import Mathlib.Tactic.Linarith

/-!
# Uniform product bound up to the first crossing of potential 13
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {γ δ : ℝ} {s r : ℕ}

/-- Positive log amplification incurred by the (r+2)-nd update. -/
@[expose] def logGain (γ : ℝ) (r : ℕ) := max 0 (H γ (r + 1) - γ)

/-- Ignore variation below the starting scale in the logarithmic estimate. -/
@[expose] def levelLog (γ δ : ℝ) (r : ℕ) := log (max (δ / 2) (H γ r - γ))

theorem logGain_step (hδ : 0 < δ) (hγ : γ ≤ 1) (hh : H γ (r + 1) ≤ 13) :
    logGain γ r ≤ δ + 8 * (levelLog γ δ (r + 1) - levelLog γ δ r) +
      riseCost * (H γ (r + 1) - H γ r) := by
  have h := growth_cost hδ (sub_le_sub (H_mono γ (Nat.le_succ r)) (le_refl γ))
    (log_mass_le hh) (fun u hu hc hm ↦ by
      rw [sub_sub_sub_cancel_right]
      exact log_mass_drift hγ r hu hc hm)
    (fun hu hc ↦ by
      rw [sub_sub_sub_cancel_right]
      exact log_mass_drift_sharp hγ r hu hc le_rfl)
  rwa [sub_sub_sub_cancel_right (H γ (r + 1)) (H γ r) γ] at h

theorem logGain_sum (hδ : 0 < δ) (hγ : γ ≤ 1) (hh : H γ s ≤ 13) :
    ∑ r ∈ range s, logGain γ r ≤ s * δ + 8 * (levelLog γ δ s - levelLog γ δ 0) +
      riseCost * H γ s := by
  induction s with
  | zero => simp [H_zero]
  | succ s ih =>
    have hi := ih ((H_mono γ (Nat.le_succ s)).trans hh)
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [hi, logGain_step hδ hγ hh]

theorem levelLog_diff (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : H γ s ≤ 13) :
    levelLog γ δ s - levelLog γ δ 0 ≤ log 27 - log δ := by
  let a := max (δ / 2) (H γ 0 - γ)
  let b := max (δ / 2) (H γ s - γ)
  have ha : 0 < a := (half_pos hδ).trans_le (le_max_left _ _)
  have hb : 0 < b := (half_pos hδ).trans_le (le_max_left _ _)
  have hu : b ≤ a + 13 := by
    have hl : δ / 2 ≤ a := le_max_left _ _
    have hr : H γ 0 - γ ≤ a := le_max_right _ _
    exact max_le (by linarith only [hl]) (by linarith only [hr, hh, H_zero γ])
  change log b - log a ≤ _
  rw [← log_div hb.ne' ha.ne', ← log_div (by norm_num : (27 : ℝ) ≠ 0) hδ.ne']
  apply log_le_log (div_pos hb ha)
  rw [div_le_div_iff₀ ha hδ]
  have hm : δ / 2 ≤ a := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_right hu hδ.le,
    mul_le_of_le_one_right ha.le h1, hm]

/-- Product appearing in the stability estimate from depth one onward. -/
@[expose] def amplification (γ : ℝ) (s : ℕ) := ∏ r ∈ range s, max 1 (M γ (r + 2))

theorem amplification_eq (γ : ℝ) (s : ℕ) :
    amplification γ s = exp (∑ r ∈ range s, logGain γ r) := by
  rw [amplification, exp_sum]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [M_step, logGain, exp_monotone.map_max, exp_zero]

/-- An absolute constant for the bound in Lemma 4.7. -/
@[expose] def amplificationConstant := exp (depthConstant + 8 * log 27 + riseCost * 13)

theorem amplification_bound (hδ : 0 < δ) (h1 : δ ≤ 1) (hγ : γ ≤ gammaStar - δ)
    (hh : H γ s ≤ 13) : amplification γ s ≤ amplificationConstant / δ ^ 8 := by
  have hlog := logGain_sum hδ (show γ ≤ 1 by linarith only [hδ, hγ, gammaStar_lt_one]) hh
  rw [amplification_eq, amplificationConstant, ← exp_log (pow_pos hδ 8), ← exp_sub,
    exp_le_exp, log_pow]
  norm_num only [Nat.cast_ofNat]
  have hc := mul_le_mul_of_nonneg_left hh ((by norm_num : (0 : ℝ) ≤ 9).trans riseCost_ge)
  linarith only [hlog, depth_bound hδ h1 hγ hh, levelLog_diff hδ h1 hh, hc]

/-- Lemma 4.7 with explicit uniform constants. The first escape depth
is s+1 and the product includes the update achieving that crossing. -/
theorem near_critical_escape (hδ : 0 < δ) (h1 : δ ≤ 1) (hγ : γ ≤ gammaStar - δ) :
    ∃ s : ℕ, (∀ r ≤ s, H γ r ≤ 13) ∧ 13 < H γ (s + 1) ∧
      (s + 1 : ℝ) ≤ (depthConstant + 1) / δ ∧
      amplification γ s ≤ amplificationConstant / δ ^ 8 := by
  obtain ⟨s, hs, he, ht⟩ := first_escape hδ h1 hγ
  exact ⟨s, fun _ h ↦ (H_mono γ h).trans hs, he, (le_div_iff₀ hδ).mpr ht,
    amplification_bound hδ h1 hγ hs⟩

end

end

end Papers.arxiv_2611_05981.SoftField
