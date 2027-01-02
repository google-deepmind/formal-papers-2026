/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCenteringContrast
public import Papers.arxiv_2612_50207.GaussianPosteriorResidualLimit
public import Papers.arxiv_2612_50207.SphericalAnalysisSample
import Mathlib.Tactic

/-! # The spherical Gaussian experiment in contrast coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Metric

variable {m p q : ℕ} {ρ : ℝ}
local notation "Θ" => SphericalParameters p q
local notation "D" => SphericalSample (m+1) p q
local notation "Z" => SphericalSample m p q
local notation "J(" n ")" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

/-- The contrast vector is a measurable function of the observed rows. -/
theorem measurable_sphericalContrastRows (O : Matrix (Fin (m+1)) (Fin m) ℝ) :
    Measurable (contrastRows O : D → Z) := by
  apply Measurable.of_eval
  intro i
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro j
  change Measurable (fun d : D ↦ ∑ k, O k i * d k j)
  fun_prop

/-- Express the contrast rows in the original observation coordinates. -/
noncomputable def sphericalContrastReconstruction
    (O : Matrix (Fin (m+1)) (Fin m) ℝ) (z : Z) : D :=
  fun i ↦ toLp 2 ((O * Matrix.of (fun k j ↦ z k j)) i)

theorem measurable_sphericalContrastReconstruction (O : Matrix (Fin (m+1)) (Fin m) ℝ) :
    Measurable (sphericalContrastReconstruction (p := p) (q := q) O) := by
  apply Measurable.of_eval
  intro i
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro j
  change Measurable (fun z : Z ↦ ∑ k, O i k * z k j)
  fun_prop

variable {O : Matrix (Fin (m+1)) (Fin m) ℝ}

/-- Reconstruction gives exactly the centered observations, with the sample mean removed. -/
theorem IsCenteringContrast.spherical_centered_reconstruction (hO : IsCenteringContrast O)
    (d : D) : sphericalContrastReconstruction O (contrastRows O d) =
      sphericalAnalysisSample true d := by
  let X := Matrix.of fun i j ↦ d i j
  have h : O * (Oᵀ * X) = sampleCenter (m+1) * X := by rw [← Matrix.mul_assoc, hO.2]
  exact congrArg (fun A : Matrix _ _ ℝ ↦ fun i ↦ toLp 2 (A i)) h

/-- Projecting reconstructed rows onto the contrast basis recovers all contrasts. -/
theorem IsCenteringContrast.spherical_contrasts_reconstruction (hO : IsCenteringContrast O)
    (z : Z) : contrastRows O (sphericalContrastReconstruction O z) = z := by
  let X := Matrix.of fun i j ↦ z i j
  have h : Oᵀ * (O * X) = X := by rw [← Matrix.mul_assoc, hO.1, Matrix.one_mul]
  exact congrArg (fun A : Matrix _ _ ℝ ↦ fun i ↦ toLp 2 (A i)) h

/-- Computing contrasts before or after sample centering gives the same observations. -/
theorem IsCenteringContrast.spherical_contrasts_centered (hO : IsCenteringContrast O)
    (d : D) : contrastRows O (sphericalAnalysisSample true d) = contrastRows O d := by
  rw [← hO.spherical_centered_reconstruction d, hO.spherical_contrasts_reconstruction]

/-- For each pair of signal directions the contrasts have the product law of m Gaussian rows. -/
theorem IsCenteringContrast.spherical_sampling_contrasts (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) (θ : Θ) : MeasurePreserving (contrastRows O)
      (sphericalSamplingKernel (m+1) p q ρ θ) (sphericalSamplingKernel m p q ρ θ) :=
  hO.measurePreserving_gaussianRows 0 _
    (posterior_spherical_covariance_posSemidef θ.1.val θ.2.val ρ
      (mem_sphere_zero_iff_norm.mp θ.1.property) (mem_sphere_zero_iff_norm.mp θ.2.property) hρ)

/-- The contrasts and latent directions jointly have the m-row spherical experiment law. -/
theorem IsCenteringContrast.spherical_joint_contrasts (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) : MeasurePreserving (fun x : D × Θ ↦ (contrastRows O x.1, x.2))
      J(m+1) J(m) := by
  let f := fun x : D × Θ ↦ (contrastRows O x.1, x.2)
  have hf : Measurable f := ((measurable_sphericalContrastRows O).comp measurable_fst).prodMk
    measurable_snd
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, dataParameterLaw, dataParameterLaw,
    Measure.map_apply measurable_swap (hf hs), Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (measurable_swap (hf hs)), Measure.compProd_apply (measurable_swap hs)]
  apply lintegral_congr
  intro θ
  let t := (fun z : Z ↦ (z, θ)) ⁻¹' s
  have ht : MeasurableSet t := (measurable_id.prodMk measurable_const) hs
  change sphericalSamplingKernel (m+1) p q ρ θ ((contrastRows O) ⁻¹' t) =
    sphericalSamplingKernel m p q ρ θ t
  rw [← Measure.map_apply (measurable_sphericalContrastRows O) ht,
    (hO.spherical_sampling_contrasts hρ θ).map_eq]

/-- The prior predictive law of the contrast data is the m-row prior predictive law. -/
theorem IsCenteringContrast.spherical_data_contrasts (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) : MeasurePreserving (contrastRows O)
      (sphericalDataLaw (m+1) p q ρ) (sphericalDataLaw m p q ρ) := by
  have h := hO.spherical_joint_contrasts (p := p) (q := q) hρ
  refine ⟨measurable_sphericalContrastRows O, ?_⟩
  change ((J(m+1)).map Prod.fst).map (contrastRows O) = (J(m)).map Prod.fst
  rw [Measure.map_map (measurable_sphericalContrastRows O) measurable_fst, ← h.map_eq,
    Measure.map_map measurable_fst h.measurable]
  rfl

end Papers.arxiv_2612_50207
