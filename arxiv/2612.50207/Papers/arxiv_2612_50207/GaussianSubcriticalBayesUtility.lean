/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPriorSubcriticalGap
public import Papers.arxiv_2612_50207.SphericalBayesUtility
import Mathlib.Tactic

/-! # Vanishing optimal expected utility below the detection threshold in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory Filter
open scoped Topology

/-- In the subcritical spherical Gaussian experiment the expected posterior optimum
vanishes. So does the supremum of the expected utilities of all measurable rules,
whether the rule observes the raw rows or the sample-centered rows. -/
theorem spherical_subcritical_optimal_expected_utility
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hsub : (ρ ^ 2) ^ 2 < g * k) :
    Tendsto (fun n ↦ ∫ d, sphericalOptimalUtility n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0) ∧
    ∀ c : Bool, Tendsto (fun n ↦ sphericalDecisionValue n (p n) (q n) ρ c) atTop (𝓝 0) := by
  obtain ⟨m, hm, hf⟩ := spherical_prior_subcritical_eigenvalue_floor hFSW p q hρ hρ₁ hg hk hp hq hsub
  have hc : 0 < m / 2 := half_pos hm
  have hfull := spherical_expected_optimal_utility_tendsto_zero_of_floor p q ρ
    (by rwa [abs_of_nonneg hρ]) hc (by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hf (m / 2) (half_lt_self hm)) (fun _ ↦ zero_le)
      intro n
      apply measure_mono
      intro d hd
      change (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d).1 ≤ m / 2 at hd
      exact ⟨false, by simpa only [sphericalAnalysisSample_false] using hd⟩)
  exact ⟨hfull, fun c ↦ squeeze_zero (fun n ↦ (sphericalDecisionValue_bounds n (p n) (q n) ρ c).1)
    (fun n ↦ (sphericalDecisionValue_bounds n (p n) (q n) ρ c).2) hfull⟩

end Papers.arxiv_2612_50207
