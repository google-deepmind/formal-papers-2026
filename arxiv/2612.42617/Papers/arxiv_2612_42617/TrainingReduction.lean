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

public import Papers.arxiv_2612_42617.GaussianReduction

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Gaussian reduction for the full training array

The rowwise map acts on the latent design. The response law is arbitrary.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

instance gaussianRows_isProbabilityMeasure (n : ℕ) (D : Covariance p) :
    IsProbabilityMeasure (gaussianRows n D) := by
  unfold gaussianRows
  infer_instance

/-- The joint output of one design row, ordered as the scalar remainder and observed feature. -/
private noncomputable def reduceRow (D : Covariance p) (c : ℝ≥0) (θ : Feature p)
    (w : Feature p × Feature p) : ℝ × Feature p :=
  (predict w.1 θ - predict (w.1 + w.2) (predictiveCoefficient D c θ), w.1 + w.2)

@[fun_prop]
private theorem measurable_reduceRow (D : Covariance p) (c : ℝ≥0) (θ : Feature p) :
    Measurable (reduceRow D c θ) := by
  have hsum : Measurable (fun w : Feature p × Feature p => w.1 + w.2) :=
    measurable_fst.add measurable_snd
  exact (((measurable_predict_fixed θ).comp measurable_fst).sub
    ((measurable_predict_fixed (predictiveCoefficient D c θ)).comp hsum)).prodMk hsum

private theorem reduceRow_preserves_product {D : Covariance p} {c : ℝ≥0}
    (hD : D.PosSemidef) (hc : 0 < c) (θ : Feature p) :
    0 ≤ measurementLoss D c θ ∧
      MeasurePreserving (reduceRow D c θ)
        ((multivariateGaussian 0 D).prod (multivariateGaussian 0 (isotropicCovariance p c)))
        ((gaussianReal 0 (measurementLoss D c θ).toNNReal).prod
          (multivariateGaussian 0 (observedCovariance D c))) := by
  let featureLaw := (multivariateGaussian 0 D).prod
    (multivariateGaussian 0 (isotropicCovariance p c))
  let μ : Measure (LatentTest p) := featureLaw.prod (Measure.dirac (0 : ℝ))
  have hdesign : HasTestDesign μ D c := measurePreserving_fst.hasLaw
  let _ : IsProbabilityMeasure μ := by dsimp [μ, featureLaw]; infer_instance
  obtain ⟨_, _, hx, _⟩ := gaussianMeasurementReduction hD hc hdesign
  obtain ⟨hΔ, hv, hi⟩ := gaussianProjectedRemainder hD hc hdesign θ
  have hjoint := hi.hasLaw_prod hv hx
  have hmeas := measurable_reduceRow D c θ
  have hlaw := HasLaw.comp_of_hasLaw_comp hmeas.aemeasurable hdesign
    (HasLaw.id (μ := featureLaw)) hjoint
  exact ⟨hΔ, hlaw.measurePreserving hmeas⟩

/-- Applying the one-row reduction to the independent Gaussian design rows gives
the product of the whole remainder law and the whole observed design law. -/
theorem gaussianRemainder_training (n p : ℕ) : GaussianRemainderStatement n p := by
  intro μ D c θ hμ hD hc hdesign
  let _ := hμ
  let clean := multivariateGaussian 0 D
  let noise := multivariateGaussian 0 (isotropicCovariance p c)
  let remainder := gaussianReal 0 (measurementLoss D c θ).toNNReal
  let observed := multivariateGaussian 0 (observedCovariance D c)
  obtain ⟨hΔ, hrow⟩ := reduceRow_preserves_product hD hc θ
  have hpair : HasLaw Prod.fst ((gaussianRows n D).prod
      (gaussianRows n (isotropicCovariance p c))) μ := hdesign
  let regroupFeatures :=
    measurePreserving_arrowProdEquivProdArrow (Feature p) (Feature p) (Fin n)
      (fun _ => clean) (fun _ => noise)
  have hrows : HasLaw (fun (s : LatentTraining n p) i => (s.1.1 i, s.1.2 i))
      (Measure.pi fun _ : Fin n => clean.prod noise) μ :=
    (regroupFeatures.symm (MeasurableEquiv.arrowProdEquivProdArrow
      (Feature p) (Feature p) (Fin n))).hasLaw.fun_comp hpair
  have houtputs : HasLaw (fun (s : LatentTraining n p) i =>
      reduceRow D c θ (s.1.1 i, s.1.2 i)) (Measure.pi fun _ : Fin n => remainder.prod observed) μ :=
    (measurePreserving_pi (fun _ : Fin n => clean.prod noise)
      (fun _ : Fin n => remainder.prod observed) (fun _ => hrow)).hasLaw.fun_comp hrows
  have hjoint : HasLaw (fun s => (gaussianRemainder D c θ s, trainingCovariates s))
      ((Measure.pi fun _ : Fin n => remainder).prod (gaussianRows n (observedCovariance D c))) μ :=
    (measurePreserving_arrowProdEquivProdArrow ℝ (Feature p) (Fin n)
      (fun _ => remainder) (fun _ => observed)).hasLaw.fun_comp houtputs
  have hv := measurePreserving_fst.hasLaw.fun_comp hjoint
  have hx := measurePreserving_snd.hasLaw.fun_comp hjoint
  exact ⟨hx, hΔ, hv, (indepFun_iff_hasLaw_prodMk_prod hv hx).mpr hjoint⟩

theorem latentTrainingSigma_le :
    latentTrainingSigma n p ≤ (inferInstance : MeasurableSpace (LatentTraining n p)) :=
  (measurable_fst : Measurable (Prod.fst : LatentTraining n p → Design n p × Design n p)).comap_le

theorem trainingCovariates_measurable_latent :
    Measurable[latentTrainingSigma n p] (trainingCovariates : LatentTraining n p → Design n p) := by
  have hpair : Measurable[latentTrainingSigma n p]
      (Prod.fst : LatentTraining n p → Design n p × Design n p) :=
    comap_measurable Prod.fst
  exact (measurable_fst.comp hpair).add (measurable_snd.comp hpair)

theorem observedTrainingSigma_le_latent :
    observedTrainingSigma n p ≤ latentTrainingSigma n p :=
  trainingCovariates_measurable_latent.comap_le

theorem gaussianRemainder_measurable_latent (D : Covariance p) (c : ℝ≥0) (θ : Feature p) :
    Measurable[latentTrainingSigma n p] (gaussianRemainder (n := n) D c θ) := by
  let _ : MeasurableSpace (LatentTraining n p) := latentTrainingSigma n p
  have hpair : Measurable[latentTrainingSigma n p]
      (Prod.fst : LatentTraining n p → Design n p × Design n p) :=
    comap_measurable Prod.fst
  have hrow (i : Fin n) : Measurable[latentTrainingSigma n p]
      (fun s : LatentTraining n p => (s.1.1 i, s.1.2 i)) :=
    ((measurable_pi_apply i).comp (measurable_fst.comp hpair)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp hpair))
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_fst.comp ((measurable_reduceRow D c θ).comp (hrow i))

theorem responseResidual_eq_gaussianRemainder_add (D : Covariance p) (c : ℝ≥0) (θ : Feature p) :
    responseResidual (n := n) D c θ = gaussianRemainder D c θ + Prod.snd := by
  funext s i
  simp only [responseResidual, gaussianRemainder, trainingResponse, Pi.add_apply]
  ring

/-- Full independence of the observed residual is a specialization of the model
with response error independent of the entire latent design. -/
theorem observedResidualIndependence (n p : ℕ) : ObservedResidualIndependenceStatement n p := by
  intro μ D c θ hμ hD hc hdesign herr
  let _ := hμ
  let ε : LatentTraining n p → Response n := Prod.snd
  let v := gaussianRemainder (n := n) D c θ
  let x := trainingCovariates (n := n) (p := p)
  let pair (s : Design n p × Design n p) : Response n × Design n p :=
    ((fun i => (reduceRow D c θ (s.1 i, s.2 i)).1), (fun i => s.1 i + s.2 i))
  have hpair : Measurable pair := by
    unfold pair
    fun_prop
  have he_joint : IndepFun ε (fun s => (v s, x s)) μ := herr.comp measurable_id hpair
  obtain ⟨hx, _, hv, hi⟩ := gaussianRemainder_training n p μ D c θ hμ hD hc hdesign
  let εLaw := μ.map ε
  let vLaw := Measure.pi (fun _ : Fin n => gaussianReal 0 (measurementLoss D c θ).toNNReal)
  let xLaw := gaussianRows n (observedCovariance D c)
  have hε : HasLaw ε εLaw μ := ⟨measurable_snd.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure εLaw := (Measure.isProbabilityMeasure_map_iff hε.aemeasurable).mpr hμ
  have hjoint := he_joint.hasLaw_prod hε (hi.hasLaw_prod hv hx)
  have hsplit : HasLaw (fun s => ((ε s, v s), x s)) ((εLaw.prod vLaw).prod xLaw) μ :=
    ((measurePreserving_prodAssoc εLaw vLaw xLaw).symm MeasurableEquiv.prodAssoc)
      |>.hasLaw.fun_comp hjoint
  have hεv := measurePreserving_fst.hasLaw.fun_comp hsplit
  have hind := (indepFun_iff_hasLaw_prodMk_prod hεv hx).mpr hsplit
  rw [responseResidual_eq_gaussianRemainder_add]
  exact hind.comp (φ := fun uv => uv.2 + uv.1) (ψ := id) (by fun_prop) measurable_id

end Papers.arxiv_2612_42617
