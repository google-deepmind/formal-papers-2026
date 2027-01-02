/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPriorSupercriticalGap
public import Papers.arxiv_2612_50207.SupercriticalJointEvent

/-! # Simultaneous isolation of the least posterior eigenvalue under the spherical prior -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory
open scoped Topology

/-- Above the detection threshold, both centering conventions have exactly one eigenvalue
near zero and a positive gap to the rest of the spectrum with probability tending to one.
The gap threshold is common to both matrices. -/
theorem spherical_prior_supercritical_joint_spectral_event
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g * k < (ρ ^ 2) ^ 2) :
    let κ := fun c n (d : SphericalSample n (p n) (q n)) ↦
      sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (sphericalAnalysisSample c d)
    ∃ m > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ s < m, Tendsto (fun n ↦
      sphericalDataLaw n (p n) (q n) ρ {d | ∀ c : Bool,
        |(κ c n d).1| < ε ∧ s ≤ (κ c n d).2 ∧ s ≤ (κ c n d).2 - (κ c n d).1}ᶜ)
      atTop (𝓝 0) := by
  intro κ
  let P := fun n ↦ sphericalDataLaw n (p n) (q n) ρ
  obtain ⟨m, hm, hκ⟩ :=
    spherical_prior_supercritical_posterior_eigenvalues hFSW p q hρ hρ₁ hg hk hp hq hthr
  exact ⟨m, hm, fun _ hε _ hs ↦ supercritical_joint_spectral_event P κ hκ hε hs⟩

end Papers.arxiv_2612_50207
