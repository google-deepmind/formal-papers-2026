/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredOracleRegretComparison
public import Papers.arxiv_2612_50207.SphericalOracleFitGap
import Mathlib.Tactic

/-! # Supercritical expected regret of the sample-centered oracle fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory
open scoped Topology

/-- With `m+1` observed Gaussian pairs, centering leaves `m` independent contrasts.
The centered fit uses divisor `m+1` throughout. Its regret relative to the posterior
optimum given the centered observations vanishes in probability and in expectation. -/
theorem spherical_prior_supercritical_centered_expected_oracle_regret
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2) :
    let P := fun m ↦ sphericalDataLaw (m+1) (p (m+1)) (q (m+1)) ρ
    let R := fun m ↦ sphericalCenteredOracleRegret m (p (m+1)) (q (m+1)) ρ
    TendsToZeroInProbability P R ∧ Tendsto (fun m ↦ ∫ d, R m d ∂P m) atTop (𝓝 0) := by
  intro P R
  let u := fun m ↦ p (m+1)
  let v := fun m ↦ q (m+1)
  let Q := fun m ↦ sphericalDataLaw m (u m) (v m) ρ
  let E := fun m ↦ {z | sphericalOracleFitGap m (u m) (v m) ρ z ≤ 0}
  have hu := aspect_ratio_contrast_count p hp
  have hv := aspect_ratio_contrast_count q hq
  obtain ⟨hprob, hmean⟩ :=
    spherical_prior_supercritical_unit_oracle_regret hFSW u v hρ hρ₁ hg hk hu hv hthr
  have hgap : Tendsto (fun m ↦ Q m (E m)) atTop (𝓝 0) :=
    spherical_prior_supercritical_fit_gap hFSW u v hρ hρ₁ hg hk hu hv hthr
  exact contrast_regret_tendsto_of_bounds P Q R _ E
    (fun m ↦ sphericalCenteredOracleRegret_nonneg m (u m) (v m) ρ) hprob hmean hgap
    (fun m hm ↦ spherical_centered_regret_comparison m (u m) (v m) ρ hm hρ hρ₁)

/-- The result also holds for Gaussian observations with arbitrary deterministic
row means. At each sample size the same mean is added to all rows. -/
theorem spherical_prior_supercritical_centered_regret_add_mean
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g*k < (ρ^2)^2)
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1))) :
    let P := fun m ↦ sphericalDataLaw (m+1) (p (m+1)) (q (m+1)) ρ
    let R := fun m (d : SphericalSample (m+1) (p (m+1)) (q (m+1))) ↦
      sphericalCenteredOracleRegret m (p (m+1)) (q (m+1)) ρ (fun i ↦ d i + μ (m+1))
    TendsToZeroInProbability P R ∧ Tendsto (fun m ↦ ∫ d, R m d ∂P m) atTop (𝓝 0) := by
  intro P R
  have heq : R = fun m ↦ sphericalCenteredOracleRegret m (p (m+1)) (q (m+1)) ρ := by
    funext m d
    dsimp only [R, sphericalCenteredOracleRegret]
    rw [spherical_centering_add_mean]
  rw [heq]
  exact spherical_prior_supercritical_centered_expected_oracle_regret hFSW p q hρ hρ₁ hg hk hp hq hthr

end Papers.arxiv_2612_50207
