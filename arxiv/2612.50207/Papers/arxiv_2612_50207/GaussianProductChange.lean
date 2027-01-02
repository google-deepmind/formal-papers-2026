/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianProjectionMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! # Changes of Gaussian score products when their directions change -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The population mean of a product of centered Gaussian projections is the
covariance bilinear form, also for singular covariance matrices. -/
theorem gaussian_projection_product_mean {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (u v : E) :
    (∫ z : E, ⟪u, z⟫ * ⟪v, z⟫ ∂(multivariateGaussian 0 S)) = u ⬝ᵥ (S *ᵥ v) := by
  calc
    _ = covarianceBilin (multivariateGaussian 0 S) u v := by
      rw [covarianceBilin_apply IsGaussian.memLp_two_id]
      simp
    _ = _ := covarianceBilin_multivariateGaussian hS u v

/-- The Lipschitz bound for the means uses only the covariance operator norm. -/
theorem gaussian_projection_product_mean_change {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : ‖S‖ ≤ M) (u v u' v' : E) (hv : ‖v‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    |(∫ z : E, ⟪u, z⟫ * ⟪v, z⟫ ∂(multivariateGaussian 0 S)) -
      ∫ z : E, ⟪u', z⟫ * ⟪v', z⟫ ∂(multivariateGaussian 0 S)| ≤
      M * (‖u-u'‖ + ‖v-v'‖) := by
  let T := toEuclideanCLM (𝕜 := ℝ) S
  have bound (a b : E) : |⟪a, T b⟫| ≤ ‖a‖ * (M * ‖b‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((T.le_opNorm b).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))
  rw [gaussian_projection_product_mean hS, gaussian_projection_product_mean hS,
    ← inner_toEuclideanCLM S u v, ← inner_toEuclideanCLM S u' v']
  change |⟪u, T v⟫ - ⟪u', T v'⟫| ≤ _
  have he : ⟪u, T v⟫ - ⟪u', T v'⟫ = ⟪u-u', T v⟫ + ⟪u', T (v-v')⟫ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hM0 := (norm_nonneg S).trans hM
  rw [he]
  calc
    _ ≤ |⟪u-u', T v⟫| + |⟪u', T (v-v')⟫| := abs_add_le _ _
    _ ≤ ‖u-u'‖ * (M*‖v‖) + ‖u'‖ * (M*‖v-v'‖) :=
      add_le_add (bound _ _) (bound _ _)
    _ ≤ ‖u-u'‖ * (M*1) + 1 * (M*‖v-v'‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hM0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hu' (mul_nonneg hM0 (norm_nonneg _)))
    _ = _ := by ring

/-- Decomposing a change of two directions into two product terms gives a bound
on its second moment that is uniform in the dimension. -/
theorem gaussian_projection_product_change {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : ‖S‖ ≤ M) (u v u' v' : E) (hv : ‖v‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    (∫ z : E, (⟪u, z⟫*⟪v, z⟫ - ⟪u', z⟫*⟪v', z⟫)^2 ∂(multivariateGaussian 0 S)) ≤
      6*M^2*(‖u-u'‖^2 + ‖v-v'‖^2) := by
  let μ := multivariateGaussian 0 S
  let f (z : E) := ⟪u-u', z⟫ * ⟪v, z⟫
  let g (z : E) := ⟪u', z⟫ * ⟪v-v', z⟫
  have hf := gaussian_projection_product_moment hS hM (u-u') v
  have hg := gaussian_projection_product_moment hS hM u' (v-v')
  have hfg (z : E) : ⟪u, z⟫*⟪v, z⟫ - ⟪u', z⟫*⟪v', z⟫ = f z + g z := by
    dsimp [f,g]
    simp only [inner_sub_left]
    ring
  have hdom (z : E) : (f z+g z)^2 ≤ 2 * (f z^2 + g z^2) := by
    nlinarith only [sq_nonneg (f z-g z)]
  have hb₁ : 3*M^2*‖u-u'‖^2*‖v‖^2 ≤ 3*M^2*‖u-u'‖^2*1 := by
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg v]) (by positivity)
  have hb₂ : 3*M^2*‖u'‖^2*‖v-v'‖^2 ≤ 3*M^2*1*‖v-v'‖^2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg u']) (by positivity)) (sq_nonneg _)
  have hdomint : Integrable (fun z : E ↦ 2 * (f z^2 + g z^2)) μ := (hf.1.add hg.1).const_mul 2
  have hdiffint : Integrable (fun z : E ↦ (f z + g z)^2) μ :=
    hdomint.mono_nonneg (by dsimp [f, g]; fun_prop) (.of_forall fun z ↦ sq_nonneg _)
      (.of_forall hdom)
  simp_rw [hfg]
  calc
    _ ≤ ∫ z, 2 * (f z^2 + g z^2) ∂μ :=
      integral_mono hdiffint hdomint hdom
    _ = 2 * ((∫ z, f z^2 ∂μ) + ∫ z, g z^2 ∂μ) := by
      rw [integral_const_mul, integral_add hf.1 hg.1]
    _ ≤ 2 * (3*M^2*‖u-u'‖^2*1 + 3*M^2*1*‖v-v'‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hf.2.trans hb₁) (hg.2.trans hb₂)) (by norm_num)
    _ = _ := by ring

end Papers.arxiv_2612_50207
