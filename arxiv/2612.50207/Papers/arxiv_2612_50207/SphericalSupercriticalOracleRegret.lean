/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPriorSupercriticalGap
public import Papers.arxiv_2612_50207.SphericalPriorGramBound
public import Papers.arxiv_2612_50207.OraclePenaltyMetricBounds
public import Papers.arxiv_2612_50207.SphericalOracleUnitAction
import Mathlib.Tactic

/-! # Supercritical oracle regret with known means in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g * k < (ρ ^ 2) ^ 2)

include hFSW hρ hρ₁ hg hk hp hq hthr

/-- In the known-means spherical model the least posterior eigenvalue tends to zero and
the full event needed for the conditional regret comparison has probability tending to one. -/
theorem spherical_prior_supercritical_oracle_event :
    let P := fun n ↦ sphericalDataLaw n (p n) (q n) ρ
    ∃ G > (0 : ℝ), ∃ M > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ℓ > (0 : ℝ),
      TendsToZeroInProbability P
        (fun n d ↦ (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d).1) ∧
      Tendsto (fun n ↦ P n (sphericalOracleSpectralEvent n (p n) (q n) ρ G M C ℓ)ᶜ)
        atTop (𝓝 0) := by
  intro P
  obtain ⟨m, hm, hspec⟩ :=
    spherical_prior_supercritical_posterior_eigenvalues hFSW p q hρ hρ₁ hg hk hp hq hthr
  let κ := fun n (d : SphericalSample n (p n) (q n)) ↦
    sphericalPosteriorLowEigenvalues n (p n) (q n) ρ d
  let G := m / 2
  have hfirst : TendsToZeroInProbability P (fun n d ↦ (κ n d).1) := by
    simpa only [sphericalAnalysisSample_false] using (hspec false).1
  have hgap : Tendsto (fun n ↦ P n {d | (κ n d).2 - (κ n d).1 < G}) atTop (𝓝 0) := by
    simpa only [sphericalAnalysisSample_false] using ((hspec false).2 G (half_lt_self hm)).2
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ₁.le
  obtain ⟨C, hC, hGram⟩ := spherical_prior_gram_norm_bound p q hρabs hg hk hp hq
  obtain ⟨M, hM, ℓ, hℓ, η, hη, hmetric⟩ :=
    eventually_oracle_shifted_metric_bounds p q hρ hρ₁ hg hk hC hp hq
  refine ⟨G, half_pos hm, M, hM, C, hC, ℓ, hℓ, hfirst, ?_⟩
  let S := fun n (d : SphericalSample n (p n) (q n)) ↦ empiricalGram (fun i ↦ (d i).ofLp)
  let A := fun n ↦ {d | C < ‖S n d‖}
  let B := fun n ↦ {d | η ≤ |(κ n d).1|}
  let D := fun n ↦ {d | (κ n d).2 - (κ n d).1 < G}
  have hbad : Tendsto (fun n ↦ P n (A n) + P n (B n) + P n (D n)) atTop (𝓝 0) := by
    simpa only [zero_add] using (hGram.add (hfirst η hη)).add hgap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ ↦ zero_le)
  filter_upwards [hmetric] with n hn
  refine (measure_mono (t := (A n ∪ B n) ∪ D n) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro d h
  by_cases ha : C < ‖S n d‖
  · exact Or.inl (Or.inl ha)
  by_cases hb : η ≤ |(κ n d).1|
  · exact Or.inl (Or.inr hb)
  by_cases hd : (κ n d).2 - (κ n d).1 < G
  · exact Or.inr hd
  obtain ⟨hBM, hx, hy⟩ := hn d (le_of_not_gt ha) (lt_of_not_ge hb)
  have hsep : (κ n d).1 + G ≤ (κ n d).2 := by linarith only [le_of_not_gt hd]
  exact (h ⟨hsep, hBM, le_of_not_gt ha, hx, hy⟩).elim

/-- Above the detection threshold, with known means, the conditional product-utility
regret of the fit at the original oracle penalties vanishes in probability and in mean. -/
theorem spherical_prior_supercritical_expected_oracle_regret :
    let P := fun n ↦ sphericalDataLaw n (p n) (q n) ρ
    TendsToZeroInProbability P (fun n ↦ sphericalOracleRegret n (p n) (q n) ρ) ∧
      Tendsto (fun n ↦ ∫ d, sphericalOracleRegret n (p n) (q n) ρ d ∂P n)
        atTop (𝓝 0) := by
  obtain ⟨G, hG, M, hM, C, hC, ℓ, hℓ, hfirst, hgood⟩ :=
    spherical_prior_supercritical_oracle_event hFSW p q hρ hρ₁ hg hk hp hq hthr
  exact spherical_gaussian_expected_oracle_regret_tendsto_zero p q ρ G M C ℓ
    hρ hρ₁ hG hM hC hℓ hfirst hgood

/-- The same Bayes comparison holds for a measurable rule taking values in the two
unit spheres on every sample, including those with a zero fitted coefficient block. -/
theorem spherical_prior_supercritical_unit_oracle_regret :
    let P := fun n ↦ sphericalDataLaw n (p n) (q n) ρ
    TendsToZeroInProbability P (fun n ↦ sphericalOracleUnitRegret n (p n) (q n) ρ) ∧
      Tendsto (fun n ↦ ∫ d, sphericalOracleUnitRegret n (p n) (q n) ρ d ∂P n)
        atTop (𝓝 0) := by
  obtain ⟨hprob, hmean⟩ :=
    spherical_prior_supercritical_expected_oracle_regret hFSW p q hρ hρ₁ hg hk hp hq hthr
  exact ⟨sphericalOracleUnitRegret_prob_tendsto_of_oracleRegret p q ρ hprob,
    sphericalOracleUnitRegret_mean_tendsto_of_oracleRegret p q ρ hmean⟩

end Papers.arxiv_2612_50207
