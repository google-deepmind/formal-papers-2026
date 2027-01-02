/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalContrastLaw
public import Papers.arxiv_2612_50207.PosteriorReconstruction

/-! # The spherical posterior given the sample-centered observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

/-- The joint law of the sample-centered observations and the population directions. -/
noncomputable def sphericalCenteredJointLaw (m p q : ℕ) (ρ : ℝ) :
    Measure (SphericalSample (m+1) p q × SphericalParameters p q) :=
  J[m+1,p,q,ρ].map (Prod.map (sphericalAnalysisSample true) id)

instance (m p q : ℕ) (ρ : ℝ) : IsProbabilityMeasure (sphericalCenteredJointLaw m p q ρ) := by
  unfold sphericalCenteredJointLaw
  infer_instance

/-- Sample centering removes an arbitrary mean common to all observed rows. -/
theorem spherical_centering_add_mean {m p q : ℕ} (d : SphericalSample (m+1) p q)
    (μ : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) :
    sphericalAnalysisSample true (fun i ↦ d i + μ) = sphericalAnalysisSample true d := by
  have h := sampleCenter_add_mean (Nat.zero_lt_succ m) (Matrix.of fun i j ↦ d i j) μ.ofLp
  exact congrArg (fun A : Matrix _ _ ℝ ↦ fun i ↦ WithLp.toLp 2 (A i)) h

/-- An unknown common mean leaves the joint law of the centered data and the
population directions unchanged. -/
theorem spherical_centered_jointLaw_add_mean (m p q : ℕ) (ρ : ℝ)
    (μ : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) :
    (J[m+1,p,q,ρ].map (Prod.map (fun d i ↦ d i + μ) id)).map
      (Prod.map (sphericalAnalysisSample true) id) = sphericalCenteredJointLaw m p q ρ := by
  have ht : Measurable (fun (d : SphericalSample (m+1) p q) i ↦ d i + μ) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
  rw [Measure.map_map ((measurable_sphericalAnalysisSample _ _ _ true).prodMap measurable_id)
    (ht.prodMap measurable_id)]
  unfold sphericalCenteredJointLaw
  congr 1
  funext z
  exact Prod.ext (spherical_centering_add_mean z.1 μ) rfl

/-- The first marginal of the centered joint law is the distribution of the observed
centered rows in the original sample space. -/
theorem spherical_centering_measurePreserving (m p q : ℕ) (ρ : ℝ) :
    MeasurePreserving (sphericalAnalysisSample true) (sphericalDataLaw (m+1) p q ρ)
      (sphericalCenteredJointLaw m p q ρ).fst :=
  ⟨measurable_sphericalAnalysisSample _ _ _ true,
    (fst_map_observation _ (measurable_sphericalAnalysisSample _ _ _ true)).symm⟩

/-- Compute the posterior from the independent contrasts of the centered observation. -/
noncomputable def sphericalCenteredPosterior {m : ℕ}
    (O : Matrix (Fin (m+1)) (Fin m) ℝ) (p q : ℕ) (ρ : ℝ) :
    Kernel (SphericalSample (m+1) p q) (SphericalParameters p q) :=
  J[m,p,q,ρ].condKernel.comap (contrastRows O) (measurable_sphericalContrastRows O)

instance {m : ℕ} (O : Matrix (Fin (m+1)) (Fin m) ℝ) (p q : ℕ) (ρ : ℝ) :
    IsMarkovKernel (sphericalCenteredPosterior O p q ρ) := by
  unfold sphericalCenteredPosterior
  infer_instance

@[simp] theorem sphericalCenteredPosterior_apply {m : ℕ} (O : Matrix (Fin (m+1)) (Fin m) ℝ)
    (p q : ℕ) (ρ : ℝ) (d : SphericalSample (m+1) p q) :
    sphericalCenteredPosterior O p q ρ d = J[m,p,q,ρ].condKernel (contrastRows O d) := rfl

variable {m p q : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ} {ρ : ℝ}

/-- Reconstructing the centered rows from the independent contrasts preserves
the entire joint law, including the unknown directions. -/
theorem IsCenteringContrast.spherical_centered_joint_eq (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) :
    sphericalCenteredJointLaw m p q ρ =
      J[m,p,q,ρ].map (Prod.map (sphericalContrastReconstruction O) id) := by
  have hc := hO.spherical_joint_contrasts (p := p) (q := q) hρ
  rw [← hc.map_eq, Measure.map_map ((measurable_sphericalContrastReconstruction O).prodMap
    measurable_id) hc.measurable]
  unfold sphericalCenteredJointLaw
  congr 1
  funext z
  exact Prod.ext (hO.spherical_centered_reconstruction z.1).symm rfl

/-- Disintegration of the actual sample-centered joint law by the contrast posterior. -/
theorem IsCenteringContrast.sphericalCenteredPosterior_disintegrates (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) :
    (sphericalCenteredJointLaw m p q ρ).fst ⊗ₘ sphericalCenteredPosterior O p q ρ =
      sphericalCenteredJointLaw m p q ρ := by
  rw [hO.spherical_centered_joint_eq hρ]
  exact posterior_disintegration_of_leftInverse J[m,p,q,ρ]
    (measurable_sphericalContrastReconstruction O) (measurable_sphericalContrastRows O)
    hO.spherical_contrasts_reconstruction

/-- The contrast posterior is a version of the conditional law given the centered rows. -/
theorem IsCenteringContrast.sphericalCenteredPosterior_ae_eq (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) :
    ∀ᵐ z ∂(sphericalCenteredJointLaw m p q ρ).fst,
      sphericalCenteredPosterior O p q ρ z = (sphericalCenteredJointLaw m p q ρ).condKernel z :=
  eq_condKernel_of_measure_eq_compProd _ (hO.sphericalCenteredPosterior_disintegrates hρ).symm

/-- On the original sample space the canonical posterior given the centered rows is
almost surely the ordinary posterior evaluated on the independent contrasts. -/
theorem IsCenteringContrast.spherical_centered_condKernel_ae (hO : IsCenteringContrast O)
    (hρ : |ρ| ≤ 1) :
    ∀ᵐ d ∂sphericalDataLaw (m+1) p q ρ,
      (sphericalCenteredJointLaw m p q ρ).condKernel (sphericalAnalysisSample true d) =
        J[m,p,q,ρ].condKernel (contrastRows O d) := by
  have hm := spherical_centering_measurePreserving m p q ρ
  have h := hO.sphericalCenteredPosterior_ae_eq (p := p) (q := q) hρ
  rw [← hm.map_eq] at h
  filter_upwards [ae_of_ae_map hm.measurable.aemeasurable h] with d hd
  simpa only [sphericalCenteredPosterior_apply, hO.spherical_contrasts_centered] using hd.symm

end Papers.arxiv_2612_50207
