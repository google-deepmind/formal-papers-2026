/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSubcriticalPosteriorGap
public import Papers.arxiv_2612_50207.SphericalPosteriorRotation
public import Papers.arxiv_2612_50207.SphericalSpectrumMeasurability
import Mathlib.Tactic

/-! # The two smallest posterior eigenvalues under the spherical prior -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Filter Metric
open scoped Topology

/-- An event determined by the low eigenvalues under either centering convention has the
same probability under the spherical prior as at any fixed pair of population directions. -/
theorem sphericalDataLaw_lowEigenvalues_event_eq
    (n p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1) (θ : SphericalParameters p q)
    (E : Set (SphericalSample n p q)) (hE : MeasurableSet E)
    (hinv : ∀ d z : SphericalSample n p q,
      (∀ c : Bool, sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c d) =
        sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c z)) →
        (d ∈ E ↔ z ∈ E)) :
    sphericalDataLaw n p q ρ E = sphericalSamplingKernel n p q ρ θ E := by
  rw [sphericalDataLaw, dataParameterLaw, Measure.fst_map_swap, Measure.snd_apply hE,
    Measure.compProd_apply (measurable_snd hE)]
  change (∫⁻ a, sphericalSamplingKernel n p q ρ a E ∂sphericalDirectionPrior p q) = _
  calc
    _ = ∫⁻ _ : SphericalParameters p q, sphericalSamplingKernel n p q ρ θ E
        ∂sphericalDirectionPrior p q := lintegral_congr fun a ↦
      sphericalSamplingKernel_lowEigenvalues_event_eq n p q ρ hρ a θ E hE hinv
    _ = _ := by simp

/-- Below the detection threshold, both posterior matrices have a common positive spectral
lower bound with probability tending to one under the spherical prior. -/
theorem spherical_prior_subcritical_eigenvalue_floor
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {ρ g k : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (hsub : (ρ^2)^2 < g*k) :
    ∃ m > (0 : ℝ), ∀ s < m, Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ
      {d | ∃ c : Bool, (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ
        (sphericalAnalysisSample c d)).1 ≤ s}) atTop (𝓝 0) := by
  classical
  let θ (n : ℕ) : SphericalParameters (p n) (q n) := Classical.arbitrary _
  let P (n : ℕ) := sphericalSamplingKernel n (p n) (q n) ρ (θ n)
  let R (n : ℕ) (i : Fin n) (d : SphericalSample n (p n) (q n)) := d i
  let u (n : ℕ) := (θ n).1.val
  let v (n : ℕ) := (θ n).2.val
  have hγ := SphericalDesign.gaussian_subcritical_posterior_eigenvalue_floor hFSW P R
    (fun _ ↦ 0) u v (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) hρ hρ₁
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2) hg hk hp hq hsub
  obtain ⟨m, hm, h⟩ := hγ
  refine ⟨m, hm, fun s hs ↦ (h s hs).congr ?_⟩
  intro n
  let E : Set (SphericalSample n (p n) (q n)) := {d | ∃ c : Bool,
    (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (sphericalAnalysisSample c d)).1 ≤ s}
  change P n E = sphericalDataLaw n (p n) (q n) ρ E
  have hE : MeasurableSet E := by
    rw [show E = ⋃ c : Bool, {d | (sphericalPosteriorLowEigenvalues n (p n) (q n) ρ
      (sphericalAnalysisSample c d)).1 ≤ s} by ext d; simp [E]]
    exact MeasurableSet.iUnion (measurableSet_spherical_lowEigenvalues_le n (p n) (q n) ρ s)
  apply (sphericalDataLaw_lowEigenvalues_event_eq n (p n) (q n) ρ
    (by rwa [abs_of_nonneg hρ]) (θ n) E hE ?_).symm
  intro d z he
  change (∃ c : Bool, _ ≤ _) ↔ ∃ c : Bool, _ ≤ _
  exact exists_congr fun c ↦ by rw [he c]

end Papers.arxiv_2612_50207
