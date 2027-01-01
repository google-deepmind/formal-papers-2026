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

public import Papers.arxiv_2611_05981.ReconstructionGuess
public import Papers.arxiv_2611_05981.ReconstructionBelow
public import Papers.arxiv_2611_05981.SquareMargin

/-!
# Quantitative reconstruction and prediction above the transition
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw LocalLaw

open Filter
open scoped Topology

open Comparison

variable {k d : ℕ} {α ε : ℝ}

/-- Absolute error bound at the upper side of the transition. -/
@[expose] def risk (k : ℕ) := 1 / ((k : ℝ) * log k)

theorem risk_small :
    ∀ᶠ k : ℕ in atTop, 0 < 1 / 4 - risk k := by
  filter_upwards [eventually_ge_atTop 8,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with k hk hl
  have hk' : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 8 ≤ (k : ℝ) * log k := hk'.trans (le_mul_of_one_le_right (by positivity) hl)
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) (by linarith : 4 < k * log k))

theorem prediction_transfer (h : Regime d α)
    (ht : ∀ᶠ K : ℕ in atTop, ∀ t r : ℕ,
      (model h r (t, K)).test errorRate ≤ risk (d + 1) ∧
        1 / 4 - risk (d + 1) ≤ (model h r (t, K)).test shiftSize) :
    1 / 4 - risk (d + 1) ≤ R (d + 1) α ∧
      ∀ r, UpperLimit atTop (predictionError (d + 1) α r) (risk (d + 1)) := by
  constructor
  · refine le_ciInf fun r ↦ radius_lower h ?_
    exact eventually_curry_iff.mpr (Eventually.of_forall fun t ↦
      ht.mono fun _ hK ↦ (hK t r).2)
  intro r
  rw [prediction_eq]
  refine upper h ⟨_, error_control⟩ ?_
  exact eventually_curry_iff.mpr (Eventually.of_forall fun t ↦
    ht.mono fun _ hK ↦ (hK t r).1)

theorem reconstruction (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ α : ℝ, line k ε ≤ α → α ≤ countDensity k →
      Tendsto (unsat k α) atTop (𝓝 0) ∧ 0 < R k α ∧ 1 / 4 - risk k ≤ R k α ∧
        ∀ r, UpperLimit atTop (predictionError k α r) (risk k) := by
  filter_upwards [eventually_ge_atTop 3, line_range ε, risk_small, Square.tree_prediction he,
    (tendsto_sub_atTop_nat 1).eventually regime_eventual] with k hk h₁ hr h₂ h₃ α hl hu
  cases k with
  | zero => omega
  | succ d =>
    have h : Regime d α := h₃ _ (h₁.1.trans hl) hu
    have hD : 0 ≤ rate d (intensity d α) := by rw [← intensity_eq]; exact h.window.rate
    have hv := h₂ (intensity d α) (intensity_above hl) (intensity_upper h hu)
    have ht := prediction_transfer h (by
      filter_upwards [hv] with K hK t r
      rw [model_eq h _ _ hD]
      exact hK t r h.dpos hD)
    exact ⟨sat_limit h, hr.trans_le ht.1, ht⟩

theorem error_remainder {r : ℕ}
    (h : UpperLimit atTop (predictionError k α r) (risk k)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n, 0 ≤ e n ∧ predictionError k α r n ≤ risk k + e n := by
  have ht := h.max_tendsto.sub_const (risk k)
  rw [sub_self] at ht
  refine ⟨_, ht, fun n ↦ ⟨sub_nonneg.mpr (le_max_right _ _), ?_⟩⟩
  rw [add_sub_cancel]
  exact le_max_left _ _

end

end

end Papers.arxiv_2611_05981.Reconstruction
