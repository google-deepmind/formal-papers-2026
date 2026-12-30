/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.MeasurementStatements

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance

/-!
# One-row Gaussian measurement reduction

The clean covariance can be singular. Positive measurement variance makes the
observed covariance invertible.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace NNReal ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

private noncomputable def attenuation (D : Covariance p) (c : ℝ≥0) : Covariance p :=
  (observedCovariance D c)⁻¹ * D

/-- Covariance of the Gaussian part of the clean feature left after observing \(x\). -/
noncomputable def latentRemainderCovariance (D : Covariance p) (c : ℝ≥0) : Covariance p :=
  (c : ℝ) • (D * (observedCovariance D c)⁻¹)

/-- The clean feature residual in the regression of \(z\) on \(x\). -/
noncomputable def latentRemainder (D : Covariance p) (c : ℝ≥0) (s : LatentTest p) : Feature p :=
  s.1.1 - predictiveCoefficient D c (testCovariate s)

private theorem attenuation_comm {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) :
    attenuation D c = D * (observedCovariance D c)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (observedCovariance_posDef hD hc).isUnit
  have h := (Matrix.nonsing_inv_mul _ hu).trans (Matrix.mul_nonsing_inv _ hu).symm
  change (observedCovariance D c)⁻¹ * (D + (c : ℝ) • (1 : Covariance p)) =
    (D + (c : ℝ) • (1 : Covariance p)) * (observedCovariance D c)⁻¹ at h
  simpa [attenuation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using h

private theorem attenuation_isSymm {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) : (attenuation D c).IsSymm := by
  change ((observedCovariance D c)⁻¹ * D)ᵀ = attenuation D c
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    hD.isHermitian.isSymm.eq, (observedCovariance_posDef hD hc).isHermitian.isSymm.eq,
    attenuation_comm hD hc]

private theorem observed_mul_attenuation {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) :
    observedCovariance D c * attenuation D c = D :=
  Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (observedCovariance_posDef hD hc).isUnit)

private theorem clean_mul_one_sub_attenuation {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) :
    D * (1 - attenuation D c) = latentRemainderCovariance D c := by
  calc
    D * (1 - attenuation D c) = D - D * attenuation D c := by
      rw [Matrix.mul_sub, Matrix.mul_one]
    _ = observedCovariance D c * attenuation D c - D * attenuation D c := by
      rw [observed_mul_attenuation hD hc]
    _ = (observedCovariance D c - D) * attenuation D c := by rw [Matrix.sub_mul]
    _ = latentRemainderCovariance D c := by
      simp [observedCovariance, isotropicCovariance,
        latentRemainderCovariance, attenuation_comm hD hc]

private theorem clean_mul_sub_coefficient {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (a : Feature p) :
    D.mulVec (a - predictiveCoefficient D c a).ofLp =
      (latentRemainderCovariance D c).mulVec a.ofLp := by
  change D.mulVec (a.ofLp - (attenuation D c).mulVec a.ofLp) = _
  have h : a.ofLp - (attenuation D c).mulVec a.ofLp =
      (1 - attenuation D c).mulVec a.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_mulVec,
    clean_mul_one_sub_attenuation hD hc]

private theorem isotropic_mul_coefficient {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (a : Feature p) :
    (isotropicCovariance p c).mulVec (predictiveCoefficient D c a).ofLp =
      (latentRemainderCovariance D c).mulVec a.ofLp := by
  change (isotropicCovariance p c).mulVec ((attenuation D c).mulVec a.ofLp) = _
  rw [Matrix.mulVec_mulVec]
  simp [isotropicCovariance, latentRemainderCovariance, attenuation_comm hD hc]

private theorem latentRemainderCovariance_isSymm {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) : (latentRemainderCovariance D c).IsSymm := by
  rw [latentRemainderCovariance, ← attenuation_comm hD hc]
  exact (attenuation_isSymm hD hc).smul _

theorem predict_eq_inner (x b : Feature p) : predict x b = ⟪b, x⟫ := by
  simp [predict, PiLp.inner_apply, dotProduct]

theorem measurable_predict_fixed (b : Feature p) : Measurable (fun x => predict x b) := by
  simp only [predict_eq_inner]
  fun_prop

private theorem inner_latentRemainder {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (a : Feature p) (s : LatentTest p) :
    ⟪a, latentRemainder D c s⟫ =
      ⟪a - predictiveCoefficient D c a, s.1.1⟫ +
        ⟪-predictiveCoefficient D c a, s.1.2⟫ := by
  have hs (x : Feature p) :
      ⟪a, predictiveCoefficient D c x⟫ = ⟪predictiveCoefficient D c a, x⟫ := by
    simp only [← predict_eq_inner, predict, dotProduct_comm _ a.ofLp]
    exact (attenuation_isSymm hD hc).dotProduct_mulVec_comm
  rw [latentRemainder, inner_sub_right, hs, testCovariate, inner_add_right, inner_sub_left,
    inner_neg_left]
  ring

section ScoreCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem mean_gaussianFeature {z : Ω → Feature p} {D : Covariance p}
    (hz : HasLaw z (multivariateGaussian 0 D) μ) : ∫ s, z s ∂μ = 0 := by
  simpa using hz.integral_eq

private theorem covariance_gaussianScore {z : Ω → Feature p} {D : Covariance p}
    (hz : HasLaw z (multivariateGaussian 0 D) μ) (hD : D.PosSemidef) (a b : Feature p) :
    cov[fun s => ⟪a, z s⟫, fun s => ⟪b, z s⟫; μ] = a.ofLp ⬝ᵥ D.mulVec b.ofLp := by
  rw [hz.covariance_fun_comp (by fun_prop) (by fun_prop),
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hD]

private theorem covariance_independentGaussianScores [IsProbabilityMeasure μ]
    {z u : Ω → Feature p} {D C : Covariance p}
    (hz : HasLaw z (multivariateGaussian 0 D) μ)
    (hu : HasLaw u (multivariateGaussian 0 C) μ)
    (hind : IndepFun z u μ) (hD : D.PosSemidef) (hC : C.PosSemidef)
    (a b a' b' : Feature p) :
    cov[fun s => ⟪a, z s⟫ + ⟪b, u s⟫, fun s => ⟪a', z s⟫ + ⟪b', u s⟫; μ] =
      a.ofLp ⬝ᵥ D.mulVec a'.ofLp + b.ofLp ⬝ᵥ C.mulVec b'.ofLp := by
  have hz₂ (w : Feature p) : MemLp (fun s => ⟪w, z s⟫) 2 μ :=
    (hz.hasGaussianLaw.map_fun (innerSL ℝ w)).memLp_two
  have hu₂ (w : Feature p) : MemLp (fun s => ⟪w, u s⟫) 2 μ :=
    (hu.hasGaussianLaw.map_fun (innerSL ℝ w)).memLp_two
  have hzero (v w : Feature p) : cov[fun s => ⟪v, z s⟫, fun s => ⟪w, u s⟫; μ] = 0 := by
    have hi := hind.comp (innerSL ℝ v).continuous.measurable (innerSL ℝ w).continuous.measurable
    exact hi.covariance_eq_zero (hz₂ v) (hu₂ w)
  change cov[(fun s => ⟪a, z s⟫) + (fun s => ⟪b, u s⟫),
    (fun s => ⟪a', z s⟫) + (fun s => ⟪b', u s⟫); μ] = _
  rw [covariance_add_left (hz₂ a) (hu₂ b) ((hz₂ a').add (hu₂ b')),
    covariance_add_right (hz₂ a) (hz₂ a') (hu₂ b'),
    covariance_add_right (hu₂ b) (hz₂ a') (hu₂ b'),
    covariance_comm (fun s => ⟪b, u s⟫) (fun s => ⟪a', z s⟫),
    hzero a b', hzero a' b, add_zero, zero_add,
    covariance_gaussianScore hz hD, covariance_gaussianScore hu hC]

private theorem hasLaw_centeredGaussian_of_inner_covariance
    {z : Ω → Feature p} {D : Covariance p}
    (hz : HasGaussianLaw z μ) (hD : D.PosSemidef) (hmean : ∫ s, z s ∂μ = 0)
    (hcov : ∀ a b : Feature p,
      cov[fun s => ⟪a, z s⟫, fun s => ⟪b, z s⟫; μ] = a.ofLp ⬝ᵥ D.mulVec b.ofLp) :
    HasLaw z (multivariateGaussian 0 D) μ := by
  refine ⟨hz.aemeasurable, ?_⟩
  let _ := hz.isGaussian_map
  apply IsGaussian.ext
  · change (∫ x, x ∂μ.map z) = ∫ x, x ∂multivariateGaussian 0 D
    rw [integral_id_multivariateGaussian,
      integral_map hz.aemeasurable (f := fun x => x) (by fun_prop)]
    exact hmean
  · ext a b
    rw [covarianceBilin_multivariateGaussian hD,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map_fun (by fun_prop) (by fun_prop) hz.aemeasurable, hcov]

end ScoreCovariance

/-- With singular clean covariance allowed, the latent residual and noisy feature are
independent centered Gaussians. The response error in the same test law is arbitrary. -/
theorem gaussianMeasurementReduction {μ : Measure (LatentTest p)}
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hdesign : HasTestDesign μ D c) :
    (latentRemainderCovariance D c).PosSemidef ∧
      HasLaw (latentRemainder D c) (multivariateGaussian 0 (latentRemainderCovariance D c)) μ ∧
      HasLaw testCovariate (multivariateGaussian 0 (observedCovariance D c)) μ ∧
      IndepFun (latentRemainder D c) testCovariate μ := by
  let C := isotropicCovariance p c
  let R := latentRemainderCovariance D c
  let z : LatentTest p → Feature p := fun s => s.1.1
  let u : LatentTest p → Feature p := fun s => s.1.2
  have hpair : HasLaw Prod.fst ((multivariateGaussian 0 D).prod (multivariateGaussian 0 C)) μ :=
    hdesign
  let _ := hpair.isProbabilityMeasure
  have hz : HasLaw z (multivariateGaussian 0 D) μ := measurePreserving_fst.hasLaw.fun_comp hpair
  have hu : HasLaw u (multivariateGaussian 0 C) μ := measurePreserving_snd.hasLaw.fun_comp hpair
  have hi : IndepFun z u μ := (indepFun_iff_hasLaw_prodMk_prod hz hu).mpr hpair
  have hC : C.PosSemidef := (Matrix.PosSemidef.one : (1 :
    Covariance p).PosSemidef).smul c.coe_nonneg
  have hC_symm := hC.isHermitian.isSymm
  have hD_symm := hD.isHermitian.isSymm
  have hR_symm := latentRemainderCovariance_isSymm hD hc
  have hscores := covariance_independentGaussianScores hz hu hi hD hC
  let fst := ContinuousLinearMap.fst ℝ (Feature p) (Feature p)
  let add := fst + ContinuousLinearMap.snd ℝ (Feature p) (Feature p)
  let B : Feature p →L[ℝ] Feature p :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (attenuation D c)
  have hB (x : Feature p) : B x = predictiveCoefficient D c x :=
    Matrix.toEuclideanCLM_toLp (attenuation D c) x.ofLp
  have hAX : HasGaussianLaw (fun s => (latentRemainder D c s, testCovariate s)) μ := by
    apply (hpair.hasGaussianLaw.map_fun ((fst - B.comp add).prod add)).congr
    refine ae_of_all μ (fun s => ?_)
    change (s.1.1 - B (testCovariate s), testCovariate s) = _
    exact congrArg (fun a => (s.1.1 - a, testCovariate s)) (hB (testCovariate s))
  have hmeanX : ∫ s, testCovariate s ∂μ = 0 := by
    change (∫ s, z s + u s ∂μ) = 0
    rw [integral_add hz.hasGaussianLaw.integrable hu.hasGaussianLaw.integrable,
      mean_gaussianFeature hz, mean_gaussianFeature hu, add_zero]
  have hmeanA : ∫ s, latentRemainder D c s ∂μ = 0 := by
    simp_rw [latentRemainder, ← hB]
    change (∫ s, z s - B (testCovariate s) ∂μ) = 0
    rw [integral_sub hz.hasGaussianLaw.integrable (B.integrable_comp hAX.snd.integrable),
      B.integral_comp_comm hAX.snd.integrable, mean_gaussianFeature hz, hmeanX, map_zero, sub_zero]
  have hXX (a b : Feature p) :
      cov[fun s => ⟪a, testCovariate s⟫, fun s => ⟪b, testCovariate s⟫; μ] =
        a.ofLp ⬝ᵥ (observedCovariance D c).mulVec b.ofLp := by
    simp only [testCovariate, inner_add_right]
    rw [hscores, observedCovariance, Matrix.add_mulVec, dotProduct_add]
  have hcross (a b : Feature p) :
      cov[fun s => ⟪a, latentRemainder D c s⟫, fun s => ⟪b, testCovariate s⟫; μ] = 0 := by
    simp only [inner_latentRemainder hD hc, testCovariate, inner_add_right]
    rw [hscores, hD_symm.dotProduct_mulVec_comm (x := (a - predictiveCoefficient D c a).ofLp),
      clean_mul_sub_coefficient hD hc]
    simp only [WithLp.ofLp_neg, neg_dotProduct]
    rw [hC_symm.dotProduct_mulVec_comm (x := (predictiveCoefficient D c a).ofLp),
      isotropic_mul_coefficient hD hc, add_neg_cancel]
  have hAA (a b : Feature p) :
      cov[fun s => ⟪a, latentRemainder D c s⟫, fun s => ⟪b, latentRemainder D c s⟫; μ] =
        a.ofLp ⬝ᵥ R.mulVec b.ofLp := by
    simp only [inner_latentRemainder hD hc]
    rw [hscores, hD_symm.dotProduct_mulVec_comm (x := (a - predictiveCoefficient D c a).ofLp),
      clean_mul_sub_coefficient hD hc]
    simp only [WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hC_symm.dotProduct_mulVec_comm (x := (predictiveCoefficient D c a).ofLp),
      isotropic_mul_coefficient hD hc, WithLp.ofLp_sub, sub_dotProduct, sub_add_cancel,
      hR_symm.dotProduct_mulVec_comm (x := b.ofLp)]
  have hR : R.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hR_symm)
    intro a
    let b : Feature p := WithLp.toLp 2 a
    have h := hAA b b
    have hm : AEMeasurable (fun s => ⟪b, latentRemainder D c s⟫) μ := by
      simpa only [innerSL_apply_apply] using (hAX.fst.map_fun (innerSL ℝ b)).aemeasurable
    rw [covariance_self hm] at h
    have hvar := variance_nonneg (fun s => ⟪b, latentRemainder D c s⟫) μ
    rw [h] at hvar
    simpa [b] using hvar
  exact ⟨hR, hasLaw_centeredGaussian_of_inner_covariance hAX.fst hR hmeanA hAA,
    hasLaw_centeredGaussian_of_inner_covariance hAX.snd (observedCovariance_posDef hD hc).posSemidef
      hmeanX hXX, hAX.indepFun_of_covariance_inner hcross⟩

theorem quadraticLoss_nonneg {D : Covariance p} (hD : D.PosSemidef) (a : Feature p) :
    0 ≤ quadraticLoss D a := by
  simpa [quadraticLoss] using hD.dotProduct_mulVec_nonneg a.ofLp

theorem quadraticLoss_latentRemainderCovariance (D : Covariance p) (c : ℝ≥0) (θ : Feature p) :
    quadraticLoss (latentRemainderCovariance D c) θ = measurementLoss D c θ := by
  simp [quadraticLoss, latentRemainderCovariance, measurementLoss, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- A linear score of a centered Gaussian feature is Gaussian with its quadratic variance. -/
theorem gaussianPredictionScore {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → Feature p} {D : Covariance p} (hz : HasLaw z (multivariateGaussian 0 D) μ)
    (hD : D.PosSemidef) (a : Feature p) :
    HasLaw (fun s => predict (z s) a) (gaussianReal 0 (quadraticLoss D a).toNNReal) μ := by
  let score := innerSL ℝ a
  have hg := hz.hasGaussianLaw.map_fun score
  have hmean : (∫ s, score (z s) ∂μ) = 0 := by
    rw [score.integral_comp_comm hz.hasGaussianLaw.integrable, mean_gaussianFeature hz, map_zero]
  have hvar : Var[fun s => score (z s); μ] = quadraticLoss D a := by
    rw [← covariance_self hg.aemeasurable]
    exact covariance_gaussianScore hz hD a a
  have hmap := hg.map_eq_gaussianReal
  change (μ.map (fun s => score (z s))) =
    gaussianReal (∫ s, score (z s) ∂μ) (Var[fun s => score (z s); μ]).toNNReal at hmap
  rw [hmean, hvar] at hmap
  simp only [predict_eq_inner]
  change HasLaw (fun s => score (z s)) _ μ
  exact ⟨hg.aemeasurable, hmap⟩

theorem gaussianReal_zero_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {w : ℝ} (h : HasLaw f (gaussianReal 0 w.toNNReal) μ) (hw : 0 ≤ w) :
    MemLp f 2 μ ∧ (∫ s, f s ∂μ) = 0 ∧ Var[f; μ] = w := by
  refine ⟨h.memLp IsGaussian.memLp_two_id, h.integral_eq.trans (integral_id_gaussianReal ..), ?_⟩
  rw [h.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hw]

theorem predict_latentRemainder {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (θ : Feature p) (s : LatentTest p) :
    predict (latentRemainder D c s) θ =
      predict s.1.1 θ - predict (testCovariate s) (predictiveCoefficient D c θ) := by
  simp only [predict_eq_inner, inner_latentRemainder hD hc, inner_sub_left,
    inner_neg_left, testCovariate, inner_add_right]
  ring

/-- The response contribution of one latent residual has variance Δ and is independent of x. -/
theorem gaussianProjectedRemainder {μ : Measure (LatentTest p)}
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hdesign : HasTestDesign μ D c) (θ : Feature p) :
    0 ≤ measurementLoss D c θ ∧
      HasLaw (fun s => predict s.1.1 θ -
        predict (testCovariate s) (predictiveCoefficient D c θ))
        (gaussianReal 0 (measurementLoss D c θ).toNNReal) μ ∧
      IndepFun (fun s => predict s.1.1 θ -
        predict (testCovariate s) (predictiveCoefficient D c θ)) testCovariate μ := by
  obtain ⟨hR, hA, _, hi⟩ := gaussianMeasurementReduction hD hc hdesign
  simp_rw [← predict_latentRemainder hD hc θ, ← quadraticLoss_latentRemainderCovariance]
  refine ⟨quadraticLoss_nonneg hR θ, gaussianPredictionScore hA hR θ, ?_⟩
  exact hi.comp (measurable_predict_fixed θ) measurable_id

end Papers.arxiv_2612_42617
