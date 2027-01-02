/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2612_50207.FiniteProductDensity
import Mathlib.Tactic

/-! # Gaussian likelihood relative to the standard Gaussian

In Euclidean coordinates the standard Gaussian is the product of its scalar densities.
An invertible square root of the covariance transports that measure to the desired
Gaussian. The determinant gives the Jacobian and the inverse covariance gives the
quadratic term in the likelihood.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

private theorem map_pullback_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {T : X → Y} (hT : Measurable T) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun x ↦ f (T x))).map T = (μ.map T).withDensity f := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_map hφ hT]
  change (∫⁻ x, (φ ∘ T) x ∂μ.withDensity (f ∘ T)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp hT) (hφ.comp hT),
    lintegral_withDensity_eq_lintegral_mul _ hf hφ, lintegral_map (hf.mul hφ) hT]
  rfl

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private noncomputable def standardDensity (z : E) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(z.ofLp ⬝ᵥ z.ofLp) / 2)

private theorem standardDensity_nonneg (z : E) : 0 ≤ standardDensity z := by
  unfold standardDensity
  positivity

private theorem standardDensity_measurable : Measurable (fun z : E ↦ ENNReal.ofReal (standardDensity z)) := by
  unfold standardDensity dotProduct
  fun_prop

private theorem prod_gaussianPDF (x : ι → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) = ENNReal.ofReal (standardDensity (toLp 2 x)) := by
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 3
  simp only [dotProduct, sq, ← Finset.sum_div, Finset.sum_neg_distrib]

private theorem standardGaussian_volume_density :
    stdGaussian E = volume.withDensity (fun z : E ↦ ENNReal.ofReal (standardDensity z)) := by
  have hpdf := gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  let : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← hpdf]
    infer_instance
  rw [← map_pi_eq_stdGaussian, hpdf,
    pi_withDensity_product (fun _ : ι ↦ (volume : Measure ℝ)) (fun _ ↦ gaussianPDF 0 1)
      (fun _ ↦ measurable_gaussianPDF _ _)]
  simp_rw [prod_gaussianPDF]
  change (volume.withDensity _).map (toLp 2) = _
  rw [map_pullback_density volume (PiLp.volume_preserving_toLp ι).measurable
    standardDensity_measurable, (PiLp.volume_preserving_toLp ι).map_eq]

variable [DecidableEq ι]

/-- The likelihood of a centered nonsingular Gaussian relative to the standard Gaussian. -/
theorem gaussian_covariance_likelihood (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    multivariateGaussian 0 S = (stdGaussian E).withDensity (fun z : E ↦
      ENNReal.ofReal ((Real.sqrt S.det)⁻¹ *
        Real.exp ((z.ofLp ⬝ᵥ ((1 - S⁻¹) *ᵥ z.ofLp)) / 2))) := by
  let A := CFC.sqrt S
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let V := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
  have hdet : A.det = Real.sqrt S.det := by simpa [A] using hS.posSemidef.det_sqrt
  have hpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (hdet ▸ hpos.ne')
  have hinv (x : E) : V (T x) = x := by
    apply (WithLp.ofLp_injective 2)
    change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]
  have hsym : (A⁻¹)ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (((CFC.sqrt_nonneg S).posSemidef.isHermitian.inv : (A⁻¹).IsHermitian).eq)
  have hsq : A⁻¹ * A⁻¹ = S⁻¹ := by
    rw [show A⁻¹ = CFC.sqrt S⁻¹ from hS.posSemidef.inv_sqrt, ← sq,
      CFC.sq_sqrt S⁻¹ hS.posSemidef.inv.nonneg]
  have hquad (z : E) :
      (V z).ofLp ⬝ᵥ (V z).ofLp = z.ofLp ⬝ᵥ (S⁻¹ *ᵥ z.ofLp) := by
    change (A⁻¹ *ᵥ z.ofLp) ⬝ᵥ (A⁻¹ *ᵥ z.ofLp) = _
    rw [← dotProduct_transpose_mulVec A⁻¹ z.ofLp (A⁻¹ *ᵥ z.ofLp), hsym, mulVec_mulVec, hsq]
  have hvol : (volume : Measure E).map T = ENNReal.ofReal (Real.sqrt S.det)⁻¹ • volume := by
    have hlin : T.toLinearMap.det = A.det := LinearMap.det_toLpLin 2 A
    change (volume : Measure E).map T.toLinearMap = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hlin ▸ hunit.ne_zero),
      hlin, hdet, abs_of_pos (inv_pos.mpr hpos)]
  let f := fun z : E ↦ ENNReal.ofReal (standardDensity (V z))
  let g := fun z : E ↦ ENNReal.ofReal ((Real.sqrt S.det)⁻¹ *
    Real.exp ((z.ofLp ⬝ᵥ ((1 - S⁻¹) *ᵥ z.ofLp)) / 2))
  have hf : Measurable f := standardDensity_measurable.comp V.continuous.measurable
  have hg : Measurable g := by
    unfold g dotProduct Matrix.mulVec
    fun_prop
  change (stdGaussian E).map (fun x ↦ 0 + T x) = (stdGaussian E).withDensity g
  simp only [zero_add]
  rw [standardGaussian_volume_density]
  have hcomp : (fun x : E ↦ ENNReal.ofReal (standardDensity x)) = fun x ↦ f (T x) := by
    funext x
    simp [f, hinv]
  conv_lhs => rw [hcomp, map_pullback_density volume T.continuous.measurable hf, hvol,
    withDensity_smul_measure, ← withDensity_smul _ hf]
  rw [← withDensity_mul volume standardDensity_measurable hg]
  congr 1
  funext z
  change ENNReal.ofReal _ * ENNReal.ofReal (standardDensity (V z)) =
    ENNReal.ofReal (standardDensity z) * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ← ENNReal.ofReal_mul (standardDensity_nonneg z)]
  congr 1
  unfold standardDensity
  rw [hquad, sub_mulVec, one_mulVec, dotProduct_sub]
  rw [show -(z.ofLp ⬝ᵥ (S⁻¹ *ᵥ z.ofLp)) / 2 = -(z.ofLp ⬝ᵥ z.ofLp) / 2 +
      (z.ofLp ⬝ᵥ z.ofLp - z.ofLp ⬝ᵥ (S⁻¹ *ᵥ z.ofLp)) / 2 by ring, Real.exp_add]
  ring

end Papers.arxiv_2612_50207
