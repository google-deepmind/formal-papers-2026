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

public import Papers.arxiv_2612_42617.SpectralEstimator
public import Papers.arxiv_2612_42617.RegularizedOrder
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Comparison of response-linear risks under a conditional covariance ceiling

Conditioning on the pair of latent design arrays treats zero and positive measurement
variance together. Only the response errors are averaged at this stage.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Conditional response errors may be correlated or heteroskedastic, subject to a
matrix upper bound given the entire latent design. -/
structure CeilingTraining (μ : Measure (LatentTraining n p)) (D : Covariance p)
    (c σsq : ℝ≥0) : Prop where
  probability : IsProbabilityMeasure μ
  design : HasTrainingDesign μ D c
  centered : HasCenteredTrainingErrors μ
  ceiling : ∀ᵐ s ∂μ, ((σsq : ℝ) • (1 : Covariance n) -
    condSecondMoment μ (latentTrainingSigma n p) Prod.snd s).PosSemidef

theorem AdmissibleTraining.toCeiling {μ : Measure (LatentTraining n p)} {D : Covariance p}
    {c σsq : ℝ≥0} (h : AdmissibleTraining μ D c σsq) : CeilingTraining μ D c σsq := by
  refine ⟨h.probability, h.design, h.centered, ?_⟩
  filter_upwards [h.covariance] with s hs
  rw [hs, sub_self]
  exact PosSemidef.zero

private theorem designDependentAffineRisk_le {Ω E : Type*} [MeasurableSpace Ω]
    [mE : MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {ξ : Ω → Response n} (hX : Measurable X) (hξ : Measurable ξ)
    (hLp : ∀ i, MemLp (fun s => ξ s i) 2 μ) (hm : CondCentered μ (mE.comap X) ξ)
    {v : ℝ} (hcov : ∀ᵐ s ∂μ, (v • (1 : Covariance n) -
      condSecondMoment μ (mE.comap X) ξ s).PosSemidef)
    {A : E → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A) {b : E → Feature p}
    (hb : Measurable b) {Q : Covariance p} (hQ : Q.PosSemidef) :
    (∫⁻ s, ENNReal.ofReal (quadraticLoss Q
        (b (X s) + WithLp.toLp 2 (A (X s) *ᵥ ξ s))) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (quadraticLoss Q (b x) + v * (Q * (A x * (A x)ᵀ)).trace) ∂μ.map X := by
  let K := condDistrib ξ X μ
  let C (x : E) : Covariance n := fun i j => ∫ z, z i * z j ∂K x
  have hmean (i : Fin n) : ∀ᵐ s ∂μ, (∫ z, z i ∂K (X s)) = 0 :=
    (condExp_ae_eq_integral_condDistrib hX hξ.aemeasurable
      (measurable_pi_apply i).stronglyMeasurable
      ((hLp i).integrable (by norm_num))).symm.trans (hm i)
  have hentry (i j : Fin n) : ∀ᵐ s ∂μ, condSecondMoment μ (mE.comap X) ξ s i j = C (X s) i j :=
    condExp_ae_eq_integral_condDistrib (f := fun z : Response n => z i * z j) hX hξ.aemeasurable
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).stronglyMeasurable
      ((hLp i).integrable_mul (hLp j))
  let loss (w : E × Response n) :=
    ENNReal.ofReal (quadraticLoss Q (b w.1 + WithLp.toLp 2 (A w.1 *ᵥ w.2)))
  have hLoss : Measurable loss := by
    unfold loss quadraticLoss Matrix.mulVec dotProduct
    fun_prop
  have hbound : Measurable (fun x => ENNReal.ofReal
      (quadraticLoss Q (b x) + v * (Q * (A x * (A x)ᵀ)).trace)) := by
    simp only [quadraticLoss, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  change (∫⁻ s, loss (X s, ξ s) ∂μ) ≤ _
  rw [← lintegral_map hLoss (hX.prodMk hξ),
    ← compProd_map_condDistrib hX.aemeasurable hξ.aemeasurable, Measure.lintegral_compProd hLoss]
  apply lintegral_mono_ae
  apply (ae_map_iff hX.aemeasurable
    (measurableSet_le (hLoss.lintegral_kernel_prod_right' (κ := K)) hbound)).2
  filter_upwards [ae_of_ae_map hX.aemeasurable (ae_memLp_response_condDistrib hX hξ hLp),
    ae_all_iff.2 hmean,
    ae_all_iff.2 (fun i => ae_all_iff.2 (hentry i)), hcov] with s hI hM he hC
  rw [show condSecondMoment μ (mE.comap X) ξ s = C (X s) from Matrix.ext he] at hC
  let B := A (X s)
  have ht := hC.mul_mul_conjTranspose_same B
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at ht
  have htr := trace_mul_mono_psd hQ (Matrix.le_iff.mpr ht)
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul] at htr
  obtain ⟨hi, hval⟩ := affineResidualRisk_secondMoment (K (X s)) hI hM B (b (X s)) Q
  unfold loss
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
    quadraticLoss_nonneg hQ _), hval]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right htr _)

private theorem linear_quadraticRisk_le_gaussian {μ : Measure (LatentTraining n p)}
    {D : Covariance p} {c σsq : ℝ≥0} (hμ : CeilingTraining μ D c σsq) (θ β : Feature p)
    {Q : Covariance p} (hQ : Q.PosSemidef) {A : Design n p → Matrix (Fin p) (Fin n) ℝ}
    (hA : Measurable A) :
    (∫⁻ t, ENNReal.ofReal (quadraticLoss Q (linearResponseFit A t - β)) ∂observedTrainingLaw μ θ) ≤
      ∫⁻ t, ENNReal.ofReal (quadraticLoss Q (linearResponseFit A t - β))
        ∂observedTrainingLaw (gaussianLatentLaw n D c σsq) θ := by
  let := hμ.probability
  let G := gaussianLatentLaw n D c σsq
  have hG := gaussianLatentLaw_admissible n D c σsq
  let B := fun w : Design n p × Design n p => A (w.1 + w.2)
  let b := fun w : Design n p × Design n p =>
    WithLp.toLp 2 (B w *ᵥ fittedResponse θ w.1) - β
  have hB : Measurable B := hA.comp (measurable_fst.add measurable_snd)
  have hb : Measurable b := by
    unfold b Matrix.mulVec dotProduct
    fun_prop
  have hp (ρ : Measure (LatentTraining n p)) :
      (∫⁻ t, ENNReal.ofReal (quadraticLoss Q (linearResponseFit A t -
        β)) ∂observedTrainingLaw ρ θ) =
      ∫⁻ s, ENNReal.ofReal (quadraticLoss Q (b s.1 + WithLp.toLp 2 (B s.1 *ᵥ s.2))) ∂ρ := by
    have hobs : Measurable (observation (n := n) θ) := by
      unfold observation trainingCovariates trainingResponse predict dotProduct
      fun_prop
    have hloss : Measurable (fun t => ENNReal.ofReal (quadraticLoss Q
      (linearResponseFit A t - β))) := by
      have hf := measurable_linearResponseFit hA
      unfold quadraticLoss Matrix.mulVec dotProduct
      fun_prop
    rw [observedTrainingLaw, lintegral_map hloss hobs]
    apply lintegral_congr
    intro s
    apply congrArg (fun x => ENNReal.ofReal (quadraticLoss Q x))
    change WithLp.toLp 2 (B s.1 *ᵥ (fittedResponse θ s.1.1 + s.2)) - β =
      (WithLp.toLp 2 (B s.1 *ᵥ fittedResponse θ s.1.1) - β) + WithLp.toLp 2 (B s.1 *ᵥ s.2)
    rw [Matrix.mulVec_add, WithLp.toLp_add]
    abel
  rw [hp μ, hp G]
  have hbound := designDependentAffineRisk_le measurable_fst measurable_snd
    hμ.centered.1 hμ.centered.2 hμ.ceiling hB hb hQ
  have hex := designDependentAffineRisk measurable_fst measurable_snd
    hG.centered.1 hG.centered.2 hG.covariance hB hb hQ
  rw [hex]
  rwa [hG.design.map_eq, ← hμ.design.map_eq]

/-- At each fixed model point independent Gaussian response errors at the ceiling
attain the largest learning risk for every measurable response-linear rule. -/
theorem CeilingTraining.linearResponseRisk_le_gaussian {μ : Measure (LatentTraining n p)}
    {D : Covariance p} {c σsq : ℝ≥0} (hμ : CeilingTraining μ D c σsq) (hD : D.PosSemidef)
    (θ : Feature p) {A : Design n p → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A) :
    modelLearningRisk (observedTrainingLaw μ θ) D c θ (linearResponseFit A) ≤
      modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n D c σsq) θ) D c θ
        (linearResponseFit A) := by
  by_cases hc : c = 0
  · simp only [modelLearningRisk, hc, ite_true]
    subst c
    exact linear_quadraticRisk_le_gaussian hμ θ θ hD hA
  · simp only [modelLearningRisk, ite_eq_right hc, learningRisk]
    exact linear_quadraticRisk_le_gaussian hμ θ _ (observedCovariance_posDef hD
      (lt_of_le_of_ne c.val_nonneg (Ne.symm hc))).posSemidef hA

end Papers.arxiv_2612_42617
