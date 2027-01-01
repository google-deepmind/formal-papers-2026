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

public import Papers.arxiv_2611_05981.WeakStationary
public import Papers.arxiv_2611_05981.ReconstructionAbove

/-!
# Variance and prediction bounds on the limiting tree
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open GraphLaw LocalLaw Ordinary Comparison Square SoftField

/-- Lemma 6.6. The common depth is bounded independently of the density. -/
theorem depth_variance :
    ∀ᶠ d : ℕ in atTop,
      (level (d + 1) : ℝ) ≤ (2 * (depthConstant + 1) + 3) *
        log (log (d + 1 : ℕ)) ^ (1 / 16 : ℝ) ∧
      ∀ α : ℝ, ∀ h : Regime d α, 0 < α → α ≤ Connectivity.endpoint (d + 1) →
        ∀ s, seed (d + 1) ≤ mean (pairLaw h (level (d + 1) + s))
          (fun x ↦ post x * (1 - post x)) := by
  have ht := tendsto_add_atTop_nat 1
  filter_upwards [eventually_ge_atTop 2, ht.eventually eventual_width, ht.eventually tree_seed]
    with d hd hw he
  obtain ⟨a, hw⟩ := hw
  refine ⟨level_le hw, ?_⟩
  intro α h hα hu s
  have := tree_live
  have hi : 0 < intensity d α := by unfold intensity; positivity
  have hD : 0 ≤ rate d (intensity d α) := by rw [← intensity_eq]; exact h.window.rate
  have hr := he _ hi (Reconstruction.intensity_below (by omega) hu)
  have hc := continuous_post.mul ((continuous_const (y := (1 : ℝ))).sub continuous_post)
  refine ge_of_tendsto (mean_tendsto (tree_limit h _) hc) (eventually_curry_iff.mpr
    (Eventually.of_forall fun t ↦ ?_))
  filter_upwards [hr] with K hK
  rw [Reconstruction.model_eq h _ _ hD, mean_experiment]
  exact (hK t s h.dpos hD).1

/-- Lemma 6.7 with the original bound `1/(2dλ)` for every depth. -/
theorem prediction_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, ∀ h : Regime d α, α ≤ countDensity (d + 1) →
      Reconstruction.center (d + 1) + ε ≤ intensity d α →
      ∀ r, mean (pairLaw h r) (fun x ↦ min (post x) (1 - post x)) ≤
        1 / (2 * (d * intensity d α)) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (Square.margin he), eventual_precision]
    with d hm hp α h hu hl r
  have := tree_live
  obtain ⟨hlog, hb⟩ := hm _ hl (Reconstruction.intensity_upper h hu)
  have hi : 0 < intensity d α := (log_pos (show 1 < ((d + 1 : ℕ) : ℝ) by
    exact_mod_cast h.width)).trans_le hlog
  have hd := h.dpos
  have hs : intensity d α ∈ Set.Icc (0 : ℝ) (d + 1) :=
    ⟨hi.le, by simpa only [Nat.cast_succ] using Reconstruction.intensity_upper h hu⟩
  have hc := continuous_post.min ((continuous_const (y := (1 : ℝ))).sub continuous_post)
  refine le_of_tendsto (mean_tendsto (tree_limit h r) hc) (eventually_curry_iff.mpr
    (Eventually.of_forall fun t ↦ ?_))
  filter_upwards [hp _ hs] with K hK
  rw [Reconstruction.model_eq h _ _ hK.window.rate, mean_experiment,
    le_div_iff₀ (by positivity), mul_comm]
  exact hK.prediction hb t r

end

end

end Papers.arxiv_2611_05981.Weak
