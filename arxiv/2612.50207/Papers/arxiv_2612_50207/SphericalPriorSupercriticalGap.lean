/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianInformativePosteriorGap
public import Papers.arxiv_2612_50207.SphericalPriorSubcriticalGap
import Mathlib.Tactic

/-! # Supercritical posterior eigenvalues under the spherical prior -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Above the detection threshold the least posterior eigenvalue converges to zero
under the spherical prior. A common positive constant bounds both the second
eigenvalue and the gap above the least eigenvalue with high probability, for
known means and sample centering. Both matrices use the original divisor `n`. -/
theorem spherical_prior_supercritical_posterior_eigenvalues
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {ρ g k : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hthr : g * k < (ρ ^ 2) ^ 2) :
    let P := fun n ↦ sphericalDataLaw n (p n) (q n) ρ
    let κ := fun c n (d : SphericalSample n (p n) (q n)) ↦
      sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (sphericalAnalysisSample c d)
    ∃ m > (0 : ℝ), ∀ c : Bool, TendsToZeroInProbability P (fun n d ↦ (κ c n d).1) ∧
      ∀ s < m, Tendsto (fun n ↦ P n {d | (κ c n d).2 < s}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ P n {d | (κ c n d).2 - (κ c n d).1 < s}) atTop (𝓝 0) := by
  classical
  intro P κ
  let θ (n : ℕ) : SphericalParameters (p n) (q n) := Classical.arbitrary _
  let Q (n : ℕ) := sphericalSamplingKernel n (p n) (q n) ρ (θ n)
  let R (n : ℕ) (i : Fin n) (d : SphericalSample n (p n) (q n)) := d i
  obtain ⟨_, hfixed⟩ := SphericalDesign.gaussian_supercritical_posterior_eigenvalues hFSW Q R
    (fun _ ↦ 0) (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) hρ hρ₁
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2)
  obtain ⟨_, _, m, hm, h⟩ := hfixed hg hk hp hq hthr
  have transfer (c : Bool) (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
      (hQ : Tendsto (fun n ↦ Q n ((κ c n) ⁻¹' E)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ P n ((κ c n) ⁻¹' E)) atTop (𝓝 0) := by
    apply hQ.congr
    intro n
    have hκ : Measurable (κ c n) :=
      (measurable_sphericalPosteriorLowEigenvalues n (p n) (q n) ρ).comp
        (measurable_sphericalAnalysisSample n (p n) (q n) c)
    apply (sphericalDataLaw_lowEigenvalues_event_eq n (p n) (q n) ρ
      (by rwa [abs_of_pos hρ]) (θ n) _ (hκ hE) ?_).symm
    intro d z he
    change κ c n d ∈ E ↔ κ c n z ∈ E
    exact iff_of_eq (congrArg (· ∈ E) (he c))
  refine ⟨m, hm, fun c ↦ ⟨?_, fun s hs ↦ ⟨?_, ?_⟩⟩⟩
  · intro t ht
    have hmag : Measurable (fun z : ℝ × ℝ ↦ |z.1|) := by
      simpa only [Real.norm_eq_abs] using
        (measurable_fst.norm : Measurable (fun z : ℝ × ℝ ↦ ‖z.1‖))
    exact transfer c {z | t ≤ |z.1|} (measurableSet_le measurable_const hmag) ((h c).2.1 t ht)
  · exact transfer c {z | z.2 < s} (measurableSet_lt measurable_snd measurable_const)
      ((h c).2.2 s hs).1
  · exact transfer c {z | z.2 - z.1 < s}
      (measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const) ((h c).2.2 s hs).2

end Papers.arxiv_2612_50207
