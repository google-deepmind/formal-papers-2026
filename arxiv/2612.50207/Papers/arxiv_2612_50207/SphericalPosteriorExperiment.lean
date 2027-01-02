/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UniformSphere
public import Papers.arxiv_2612_50207.SphericalGaussianRows
public import Mathlib.Probability.Kernel.Defs
import Mathlib.Tactic

/-! # The spherical prior and Gaussian sampling kernel in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix Metric
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The pair of unknown unit population directions. -/
abbrev SphericalParameters (p q : ℕ) :=
  sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1

/-- The observed, mean-zero Gaussian rows indexed by observation. -/
abbrev SphericalSample (n p q : ℕ) :=
  Fin n → EuclideanSpace ℝ (Fin (p + 1) ⊕ Fin (q + 1))

/-- Independent uniform priors on the two spheres. -/
noncomputable def sphericalDirectionPrior (p q : ℕ) : Measure (SphericalParameters p q) :=
  (uniformSphereMeasure (p + 1)).prod (uniformSphereMeasure (q + 1))

instance (p q : ℕ) : IsProbabilityMeasure (sphericalDirectionPrior p q) := by
  unfold sphericalDirectionPrior
  infer_instance

instance (p q : ℕ) : Nonempty (SphericalParameters p q) :=
  nonempty_of_isProbabilityMeasure (sphericalDirectionPrior p q)

variable (n p q : ℕ) (ρ : ℝ)
local notation "I" => Fin (p + 1) ⊕ Fin (q + 1)
local notation "E" => EuclideanSpace ℝ I
local notation "Θ" => SphericalParameters p q
local notation "D" => SphericalSample n p q

private theorem measurable_sampling_covariance :
    Measurable (fun θ : Θ ↦ SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j) <;>
    simp [SphericalDesign.covariance, Matrix.fromBlocks, Matrix.vecMulVec] <;> fun_prop

/-- The sample law is measurable in its directions. On a rectangle its probability
is the product of the Gaussian probabilities of its sides. -/
theorem measurable_spherical_sample_law :
    Measurable (fun θ : Θ ↦ Measure.pi fun _ : Fin n ↦
      multivariateGaussian 0 (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp)) := by
  have hrow : Measurable (fun θ : Θ ↦ multivariateGaussian (0 : E)
      (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp)) :=
    measurable_multivariateGaussian.comp
      ((measurable_const (a := (0 : E))).prodMk (measurable_sampling_covariance p q ρ))
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_pi (α := fun _ : Fin n ↦ E)).symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ ↦
    (Measure.measurable_coe (show MeasurableSet (s i) from hs i (Set.mem_univ i))).comp hrow

/-- Given the latent directions, draw n independent rows with their spherical covariance. -/
noncomputable def sphericalSamplingKernel : Kernel Θ D where
  toFun θ := Measure.pi fun _ : Fin n ↦
    multivariateGaussian 0 (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp)
  measurable' := measurable_spherical_sample_law n p q ρ

@[simp] theorem sphericalSamplingKernel_apply (θ : Θ) :
    sphericalSamplingKernel n p q ρ θ = Measure.pi (fun _ : Fin n ↦
      multivariateGaussian 0 (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp)) := rfl

instance : IsMarkovKernel (sphericalSamplingKernel n p q ρ) where
  isProbabilityMeasure θ := by rw [sphericalSamplingKernel_apply]; infer_instance

/-- The conditional row independence and the marginal law required by the radial moment theorem. -/
theorem sphericalSamplingKernel_rows (θ : Θ) :
    iIndepFun (fun (i : Fin n) (d : D) ↦ d i) (sphericalSamplingKernel n p q ρ θ) ∧
      ∀ i : Fin n, HasLaw (fun d : D ↦ d i)
        (multivariateGaussian 0 (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp))
        (sphericalSamplingKernel n p q ρ θ) := by
  rw [sphericalSamplingKernel_apply]
  exact ⟨iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id),
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ multivariateGaussian (0 : E)
      (SphericalDesign.covariance ρ θ.1.val.ofLp θ.2.val.ofLp)) i).hasLaw⟩

end Papers.arxiv_2612_50207
