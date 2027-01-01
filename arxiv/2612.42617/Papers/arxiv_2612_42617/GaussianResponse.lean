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

public import Papers.arxiv_2612_42617.ConditionalResponse
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The conditional Gaussian response law

Independent Gaussian response errors give a conditional Gaussian experiment for
the minimax lower bound. The conditional law is a Markov kernel on the observed
design, and composing it with the design law gives the joint law of the data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The isotropic Gaussian response law on the coordinate representation of ℝⁿ. -/
noncomputable def gaussianResponseLaw (mean : Response n) (variance : ℝ≥0) :
    Measure (Response n) :=
  Measure.pi (fun i : Fin n => gaussianReal (mean i) variance)

instance gaussianResponseLaw_isProbabilityMeasure (mean : Response n) (variance : ℝ≥0) :
    IsProbabilityMeasure (gaussianResponseLaw mean variance) := by
  unfold gaussianResponseLaw
  infer_instance

/-- The vector \(X\beta\) of fitted responses. -/
def fittedResponse (β : Feature p) (x : Design n p) : Response n :=
  fun i => predict (x i) β

@[fun_prop]
theorem measurable_fittedResponse (β : Feature p) :
    Measurable (fittedResponse (n := n) β) :=
  measurable_pi_iff.mpr fun i => (measurable_predict_fixed β).comp (measurable_pi_apply i)

/-- The variance of any coordinate of the observed Gaussian residual. -/
noncomputable def gaussianResponseVariance (D : Covariance p) (c : ℝ≥0)
    (θ : Feature p) (σ₀sq : ℝ≥0) : ℝ≥0 :=
  σ₀sq + (measurementLoss D c θ).toNNReal

theorem gaussianResponseVariance_coe (D : Covariance p) (c : ℝ≥0)
    (θ : Feature p) (σ₀sq : ℝ≥0) (hΔ : 0 ≤ measurementLoss D c θ) :
    (gaussianResponseVariance D c θ σ₀sq : ℝ) = (σ₀sq : ℝ) + measurementLoss D c θ := by
  rw [gaussianResponseVariance, NNReal.coe_add, Real.coe_toNNReal _ hΔ]

/-- Given the observed design, add centered Gaussian noise to the fitted response. -/
noncomputable def gaussianResponseKernel (β : Feature p) (variance : ℝ≥0) :
    Kernel (Design n p) (Response n) :=
  ((Kernel.id : Kernel (Design n p) (Design n p)) ×ₖ
    Kernel.const (Design n p) (gaussianResponseLaw (0 : Response n) variance)).map
      (fun w => fittedResponse β w.1 + w.2)

instance gaussianResponseKernel_isMarkov (β : Feature p) (variance : ℝ≥0) :
    IsMarkovKernel (gaussianResponseKernel (n := n) β variance) := by
  unfold gaussianResponseKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem gaussianResponseKernel_apply_map (β : Feature p) (variance : ℝ≥0)
    (x : Design n p) :
    gaussianResponseKernel β variance x =
      (gaussianResponseLaw (0 : Response n) variance).map (fun z => fittedResponse β x + z) := by
  have hmeas : Measurable (fun w : Design n p × Response n => fittedResponse β w.1 + w.2) := by
    fun_prop
  rw [gaussianResponseKernel, Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hmeas measurable_prodMk_left]
  rfl

/-- At every design \(x\) the kernel is \(\mathcal N(x\beta,\text{variance}\,I_n)\). -/
theorem gaussianResponseKernel_apply (β : Feature p) (variance : ℝ≥0) (x : Design n p) :
    gaussianResponseKernel β variance x = gaussianResponseLaw (fittedResponse β x) variance := by
  rw [gaussianResponseKernel_apply_map]
  have htranslate (i : Fin n) :
      MeasurePreserving (fun z : ℝ => fittedResponse β x i + z) (gaussianReal 0 variance)
        (gaussianReal (fittedResponse β x i) variance) :=
    ⟨by fun_prop, by rw [gaussianReal_map_const_add, zero_add]⟩
  exact (measurePreserving_pi (fun _ : Fin n => gaussianReal 0 variance)
    (fun i => gaussianReal (fittedResponse β x i) variance) htranslate).map_eq

private theorem hasLaw_add_gaussianResponseLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v e : Ω → Response n}
    {mv me : Response n} {a b : ℝ≥0}
    (hv : HasLaw v (gaussianResponseLaw mv a) μ) (he : HasLaw e (gaussianResponseLaw me b) μ)
    (hi : IndepFun v e μ) :
    HasLaw (v + e) (gaussianResponseLaw (mv + me) (a + b)) μ := by
  let vRows (i : Fin n) := gaussianReal (mv i) a
  let eRows (i : Fin n) := gaussianReal (me i) b
  let regroup := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) vRows eRows
  have hrowPairs : HasLaw (fun s i => (v s i, e s i))
      (Measure.pi fun i => (vRows i).prod (eRows i)) μ :=
    (regroup.symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).hasLaw.fun_comp
      (hi.hasLaw_prod hv he)
  have hsum (i : Fin n) :
      MeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2) ((vRows i).prod (eRows i))
        (gaussianReal (mv i + me i) (a + b)) :=
    ⟨by fun_prop, gaussianReal_conv_gaussianReal⟩
  exact (measurePreserving_pi (fun i => (vRows i).prod (eRows i))
    (fun i => gaussianReal (mv i + me i) (a + b)) hsum).hasLaw.fun_comp hrowPairs

/-- The independent Gaussian error law belongs to the exact conditional moment class. -/
theorem gaussianTrainingErrors_exactMoments {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {σ₀sq : ℝ≥0}
    (hnoise : HasLaw (Prod.snd : LatentTraining n p → Response n)
      (gaussianResponseLaw 0 σ₀sq) μ)
    (hIndependent : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ) :
    HasCenteredTrainingErrors μ ∧
      (condSecondMoment μ (latentTrainingSigma n p) Prod.snd
        =ᵐ[μ] fun _ => (σ₀sq : ℝ) • (1 : Covariance n)) := by
  have hrows : HasLaw (Prod.snd : LatentTraining n p → Response n)
      (Measure.pi fun _ : Fin n => gaussianReal 0 ((σ₀sq : ℝ).toNNReal)) μ := by
    simpa [gaussianResponseLaw] using hnoise
  obtain ⟨hLp, hCenter, hCov⟩ := conditionalGaussianArrayMoments σ₀sq.coe_nonneg hrows
    hIndependent measurable_snd measurable_fst
  exact ⟨⟨hLp, hCenter⟩, hCov⟩

/-- The observed residual is Gaussian and remains independent of the whole design. -/
theorem gaussianResponseResidual {μ : Measure (LatentTraining n p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c : ℝ≥0} {σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hdesign : HasTrainingDesign μ D c)
    (hnoise : HasLaw (Prod.snd : LatentTraining n p → Response n)
      (gaussianResponseLaw 0 σ₀sq) μ)
    (hIndependent : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ)
    (θ : Feature p) :
    HasLaw (responseResidual D c θ) (gaussianResponseLaw 0
      (gaussianResponseVariance D c θ σ₀sq)) μ ∧
      IndepFun (responseResidual D c θ) trainingCovariates μ := by
  obtain ⟨_, _, hv, _⟩ := gaussianRemainder_training n p μ D c θ inferInstance hD hc hdesign
  have hv' : HasLaw (gaussianRemainder D c θ)
      (gaussianResponseLaw 0 (measurementLoss D c θ).toNNReal) μ := hv
  have hverr : IndepFun (gaussianRemainder D c θ) (Prod.snd :
    LatentTraining n p → Response n) μ := by
    have hmeas := gaussianRemainder_measurable_latent (n := n) D c θ
    exact (indep_of_indep_of_le_right hIndependent hmeas.comap_le).symm
  refine ⟨?_, observedResidualIndependence n p μ D c θ inferInstance hD hc hdesign hIndependent⟩
  rw [responseResidual_eq_gaussianRemainder_add]
  simpa only [zero_add, gaussianResponseVariance, add_comm (measurementLoss D c θ).toNNReal σ₀sq]
    using hasLaw_add_gaussianResponseLaw hv' hnoise hverr

theorem map_add_fittedResponse_eq_compProd (ρ : Measure (Design n p)) [SFinite ρ]
    (β : Feature p) (variance : ℝ≥0) :
    ((ρ.prod (gaussianResponseLaw (0 : Response n) variance)).map
      (fun w => (w.1, fittedResponse β w.1 + w.2))) = ρ ⊗ₘ gaussianResponseKernel β variance := by
  have hmeas : Measurable (fun w : Design n p × Response n =>
      (w.1, fittedResponse β w.1 + w.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.compProd_apply hs]
  congr 1
  funext x
  rw [gaussianResponseKernel_apply_map,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- A version of the conditional response law under independent Gaussian response errors. -/
theorem gaussianTrainingResponse_hasCondDistrib {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {c : ℝ≥0} {σ₀sq : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (hdesign : HasTrainingDesign μ D c)
    (hnoise : HasLaw (Prod.snd : LatentTraining n p → Response n)
      (gaussianResponseLaw 0 σ₀sq) μ)
    (hIndependent : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ)
    (θ : Feature p) :
    HasCondDistrib (trainingResponse θ) trainingCovariates
      (gaussianResponseKernel (predictiveCoefficient D c θ) (gaussianResponseVariance D c θ σ₀sq))
      μ := by
  let β := predictiveCoefficient D c θ
  let variance := gaussianResponseVariance D c θ σ₀sq
  let ρ := μ.map trainingCovariates
  have hx_meas : Measurable (trainingCovariates : LatentTraining n p → Design n p) :=
    trainingCovariates_measurable_latent.mono latentTrainingSigma_le le_rfl
  have hx : HasLaw trainingCovariates ρ μ := ⟨hx_meas.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  obtain ⟨hres, hi⟩ := gaussianResponseResidual hD hc hdesign hnoise hIndependent θ
  have hshift : HasLaw (fun w => (w.1, fittedResponse β w.1 + w.2))
      (ρ ⊗ₘ gaussianResponseKernel β variance) (ρ.prod (gaussianResponseLaw 0 variance)) :=
    ⟨Measurable.aemeasurable (by fun_prop), map_add_fittedResponse_eq_compProd ρ β variance⟩
  change HasLaw (fun s => (trainingCovariates s, trainingResponse θ s))
    (ρ ⊗ₘ gaussianResponseKernel β variance) μ
  apply (hshift.fun_comp (hi.symm.hasLaw_prod hx hres)).congr
  refine ae_of_all μ fun s => congrArg (Prod.mk (trainingCovariates s)) ?_
  funext i
  change trainingResponse θ s i =
    predict (trainingCovariates s i) (predictiveCoefficient D c θ) + responseResidual D c θ s i
  exact trainingResponse_eq_predict_add_residual D c θ s i

/-- The conditional law agrees almost everywhere with the explicit Gaussian kernel. -/
theorem gaussianTrainingResponse_condDistrib_ae {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {c : ℝ≥0} {σ₀sq : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (hdesign : HasTrainingDesign μ D c)
    (hnoise : HasLaw (Prod.snd : LatentTraining n p → Response n)
      (gaussianResponseLaw 0 σ₀sq) μ)
    (hIndependent : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ)
    (θ : Feature p) :
    condDistrib (trainingResponse θ) trainingCovariates μ =ᵐ[μ.map trainingCovariates]
      fun x => gaussianResponseLaw (fittedResponse (predictiveCoefficient D c θ) x)
        (gaussianResponseVariance D c θ σ₀sq) := by
  have h := gaussianTrainingResponse_hasCondDistrib hD hc hdesign hnoise hIndependent θ
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd
    h.aemeasurable_fst h.aemeasurable_snd h.map_eq
  filter_upwards [hcond] with x hx
  exact hx.trans (gaussianResponseKernel_apply _ _ _)

/-- The observed joint experiment is the Gaussian design law composed with the response kernel. -/
theorem gaussianTrainingResponse_jointLaw {μ : Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ] {D : Covariance p} {c : ℝ≥0} {σ₀sq : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (hdesign : HasTrainingDesign μ D c)
    (hnoise : HasLaw (Prod.snd : LatentTraining n p → Response n)
      (gaussianResponseLaw 0 σ₀sq) μ)
    (hIndependent : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ)
    (θ : Feature p) :
    observedTrainingLaw μ θ = gaussianRows n (observedCovariance D c) ⊗ₘ
      gaussianResponseKernel (predictiveCoefficient D c θ)
        (gaussianResponseVariance D c θ σ₀sq) := by
  have hx := (gaussianRemainder_training n p μ D c θ inferInstance hD hc hdesign).1
  exact (hx.prodMk_of_hasCondDistrib
    (gaussianTrainingResponse_hasCondDistrib hD hc hdesign hnoise hIndependent θ)).map_eq

end Papers.arxiv_2612_42617
