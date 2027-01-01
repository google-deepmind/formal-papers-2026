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

public import Papers.arxiv_2611_05981.ReconstructionFloor
public import Papers.arxiv_2611_05981.ReconstructionRange
public import Papers.arxiv_2611_05981.SquareSeed

/-!
# Non-reconstruction throughout the connectivity range
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw LocalLaw

open Filter
open scoped Topology

open Comparison Square SoftField

variable {k d : ℕ} {α D : ℝ}

theorem degree_zero (X : Signal) (hd : 0 < d) : (step X hd 0).test shiftSize = 0 := by
  simp only [Signal.test, step, root, posterior_empty, shiftSize, sub_self, abs_zero]
  exact E_const _ _

theorem rate_zero (X : Signal) (hd : 0 < d) (hD : 0 ≤ D) (K : ℕ) (he : D = 0) :
    (advance X hd hD K).test shiftSize = 0 := by
  subst D
  rw [advance_test, avg_eq]
  rw [degree_zero, mul_zero, zero_add]
  refine sum_eq_zero fun i _ ↦ ?_
  cases i with
  | zero => rw [degree_zero, mul_zero]
  | succ i => simp [pois]

theorem empty_limit (h : Regime d 0) : R (d + 1) 0 = 0 := by
  apply le_antisymm _ (parameter_nonneg d 0)
  refine (parameter_le d 0 1).trans (radius_upper h (Eventually.of_forall fun j ↦ ?_))
  rw [show 1 = 0 + 1 from rfl, model_succ, rate_zero _ _ _ _ (mul_zero _)]

theorem model_eq (h : Regime d α) (j : GraphLaw.Params) (r : ℕ)
    (hD : 0 ≤ rate d (intensity d α)) :
    model h r j = Ordinary.boundary h.dpos hD j.2 j.1 r := by
  unfold model
  congr 1
  exact intensity_eq d α

theorem vanishing (h : Regime d α) (t : ℕ)
    (hb : ∀ᶠ K : ℕ in atTop, ∀ j s : ℕ,
      ((model h (t + s) (j, K)).test shiftSize) ^ 2 ≤ 2 * (1 / 2) ^ s) :
    R (d + 1) α = 0 := by
  have he (s : ℕ) : R (d + 1) α ≤ √(2 * (1 / (2 : ℝ)) ^ s) := by
    refine (parameter_le d α (t + s)).trans (radius_upper h ?_)
    refine eventually_curry_iff.mpr (Eventually.of_forall fun j ↦ ?_)
    filter_upwards [hb] with K hK
    exact le_sqrt_of_sq_le (hK j s)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2).sqrt
  rw [mul_zero, sqrt_zero] at ht
  exact le_antisymm (ge_of_tendsto' ht he) (parameter_nonneg _ _)

theorem non_reconstruction :
    ∀ᶠ k : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ Connectivity.endpoint k →
      Tendsto (unsat k α) atTop (𝓝 0) ∧ R k α = 0 := by
  filter_upwards [eventually_ge_atTop 3, eventual_density gammaStar_bounds.2, tree_seed,
    (tendsto_sub_atTop_nat 1).eventually regime_eventual] with k hk h₁ h₂ h₃ α hα hu
  cases k with
  | zero => omega
  | succ d =>
    have h : Regime d α := h₃ _ hα (hu.trans h₁.2.2)
    refine ⟨sat_limit h, ?_⟩
    rcases hα.eq_or_lt with h0 | hp
    · subst α
      exact empty_limit h
    have hi : 0 < intensity d α := by unfold intensity; positivity
    have hD : 0 ≤ rate d (intensity d α) := by rw [← intensity_eq]; exact h.window.rate
    refine vanishing h (Square.level (d + 1)) ?_
    filter_upwards [h₂ _ hi (intensity_below hk hu)] with K hK j s
    rw [model_eq h _ _ hD]
    exact (hK j s h.dpos hD).2

end

end

end Papers.arxiv_2611_05981.Reconstruction
