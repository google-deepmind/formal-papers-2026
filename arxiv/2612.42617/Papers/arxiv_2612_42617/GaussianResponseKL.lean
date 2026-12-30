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

public import Papers.arxiv_2612_42617.GaussianResponse
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Moments.Variance

/-!
# Relative entropy of Gaussian response kernels

The response covariance is a common positive scalar times the identity.
The pointwise formula is proved for Mathlib's extended-valued KL divergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem gaussianReal_ac_sameVariance (a b : ℝ) {variance : ℝ≥0}
    (hvar : 0 < variance) :
    gaussianReal a variance ≪ gaussianReal b variance :=
  (gaussianReal_absolutelyContinuous a hvar.ne').trans
    (gaussianReal_absolutelyContinuous' b hvar.ne')

private theorem llr_gaussianReal_sameVariance (a b : ℝ) {variance : ℝ≥0}
    (hvar : 0 < variance) :
    llr (gaussianReal a variance) (gaussianReal b variance) =ᵐ[gaussianReal a variance]
      fun t => (2 * (a - b) * (t - a) + (a - b) ^ 2) / (2 * (variance : ℝ)) := by
  have ha := gaussianReal_absolutelyContinuous a hvar.ne'
  have hb := gaussianReal_absolutelyContinuous b hvar.ne'
  have hab := gaussianReal_ac_sameVariance a b hvar
  have hv : 0 < (variance : ℝ) := hvar
  have hscale : 0 < (Real.sqrt (2 * Real.pi * (variance : ℝ)))⁻¹ := by positivity
  filter_upwards [hab (Measure.rnDeriv_eq_div ha hb), ha (rnDeriv_gaussianReal a variance),
    ha (rnDeriv_gaussianReal b variance)] with t ht hta htb
  rw [llr, ht, hta, htb, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div (gaussianPDFReal_pos a variance t hvar.ne').ne'
      (gaussianPDFReal_pos b variance t hvar.ne').ne']
  simp only [gaussianPDFReal_def, Real.log_mul hscale.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- KL divergence between two real Gaussians with a common positive variance. -/
theorem klDiv_gaussianReal_sameVariance (a b : ℝ) {variance : ℝ≥0} (hvar : 0 < variance) :
    klDiv (gaussianReal a variance) (gaussianReal b variance) =
      ENNReal.ofReal ((a - b) ^ 2 / (2 * (variance : ℝ))) := by
  let μ := gaussianReal a variance
  have ht : Integrable (fun t : ℝ => t) μ := IsGaussian.integrable_id
  have hcenter : Integrable (fun t : ℝ => t - a) μ := ht.sub (integrable_const a)
  have hlin : Integrable (fun t : ℝ => 2 * (a - b) * (t - a)) μ :=
    hcenter.const_mul (2 * (a - b))
  have hl := llr_gaussianReal_sameVariance a b hvar
  have hllr : Integrable (llr μ (gaussianReal b variance)) μ :=
    (integrable_congr hl).mpr ((hlin.add (integrable_const ((a - b) ^ 2))).div_const _)
  have hzero : (∫ t, (t - a) ∂μ) = 0 := by
    rw [integral_sub ht (integrable_const a)]
    simp [μ, integral_id_gaussianReal]
  rw [klDiv_of_ac_of_integrable (gaussianReal_ac_sameVariance a b hvar) hllr,
    integral_congr_ae hl, integral_div, integral_add hlin (integrable_const _), integral_const_mul]
  simp [hzero]

/-- With a common first marginal and pointwise absolute continuity of the kernels,
the joint KL is the average of the pointwise kernel KLs. -/
theorem klDiv_compProd_sameMeasure_eq_lintegral_of_ac {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace.CountableOrCountablyGenerated A B]
    (ρ : Measure A) [IsFiniteMeasure ρ] (κ η : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ x, κ x ≪ η x) :
    klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂ρ := by
  have hac : ρ ⊗ₘ κ ≪ ρ ⊗ₘ η := Measure.AbsolutelyContinuous.compProd_right (ae_of_all ρ h)
  let f (xy : A × B) := ENNReal.ofReal (klFun (κ.rnDeriv η xy.1 xy.2).toReal)
  have hmeas : Measurable f := by unfold f; fun_prop
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    (∫⁻ xy, ENNReal.ofReal (klFun (((ρ ⊗ₘ κ).rnDeriv (ρ ⊗ₘ η)) xy).toReal) ∂ρ ⊗ₘ η)
      = ∫⁻ xy, f xy ∂ρ ⊗ₘ η := by
        apply lintegral_congr_ae
        filter_upwards [rnDeriv_measure_compProd_right ρ κ η] with xy hxy
        simp only [f, hxy]
    _ = ∫⁻ x, ∫⁻ y, f (x, y) ∂η x ∂ρ := Measure.lintegral_compProd hmeas
    _ = ∫⁻ x, klDiv (κ x) (η x) ∂ρ := by
      apply lintegral_congr
      intro x
      rw [klDiv_eq_lintegral_klFun_of_ac (h x)]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
      simp only [f, hy]

/-- KL divergence is invariant under measurable equivalences. -/
theorem klDiv_map_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν e.measurable)
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at h

private theorem klDiv_prod_eq_add_of_ac_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountableOrCountablyGenerated A B]
    (μ ν : Measure A) (κ η : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
      [IsProbabilityMeasure η]
    (h : κ ≪ η) : klDiv (μ.prod κ) (ν.prod η) = klDiv μ ν + klDiv κ η := by
  calc
    klDiv (μ.prod κ) (ν.prod η)
      = klDiv (μ ⊗ₘ Kernel.const A κ) (ν ⊗ₘ Kernel.const A η) := by
        rw [Measure.compProd_const, Measure.compProd_const]
    _ = klDiv μ ν + klDiv (μ ⊗ₘ Kernel.const A κ) (μ ⊗ₘ Kernel.const A η) :=
      klDiv_compProd_eq_add μ ν _ _
    _ = klDiv μ ν + klDiv κ η := by
      rw [klDiv_compProd_sameMeasure_eq_lintegral_of_ac μ _ _ (fun _ => h)]
      simp

/-- Absolute continuity and KL additivity for finite products of probability measures. -/
theorem klDiv_pi_fin_of_ac {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ ν : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν ∧
      klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  induction n with
  | zero =>
      let empty : Fin 0 → A := fun i => Fin.elim0 i
      have heq : Measure.pi μ = Measure.pi ν := by
        rw [Measure.pi_of_empty _ empty, Measure.pi_of_empty _ empty]
      rw [heq]
      exact ⟨Measure.AbsolutelyContinuous.rfl, by simp⟩
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
      let tailμ : Fin n → Measure A := fun i => μ i.succ
      let tailν : Fin n → Measure A := fun i => ν i.succ
      have hmμ : (Measure.pi μ).map e = (μ 0).prod (Measure.pi tailμ) :=
        (measurePreserving_piFinSuccAbove μ 0).map_eq
      have hmν : (Measure.pi ν).map e = (ν 0).prod (Measure.pi tailν) :=
        (measurePreserving_piFinSuccAbove ν 0).map_eq
      obtain ⟨hac, hkl⟩ := ih tailμ tailν (fun i => h i.succ)
      have hMapAC : (Measure.pi μ).map e ≪ (Measure.pi ν).map e := by
        rw [hmμ, hmν]
        exact (h 0).prod hac
      refine ⟨?_, ?_⟩
      · have h := hMapAC.map e.symm.measurable
        rwa [Measure.map_map e.symm.measurable e.measurable,
          Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
          Measure.map_id, Measure.map_id] at h
      · rw [← klDiv_map_equiv e, hmμ, hmν,
          ← klDiv_map_equiv (MeasurableEquiv.prodComm : A × (Fin n → A) ≃ᵐ _)]
        change klDiv (((μ 0).prod (Measure.pi tailμ)).map Prod.swap)
          (((ν 0).prod (Measure.pi tailν)).map Prod.swap) = _
        rw [Measure.prod_swap, Measure.prod_swap, klDiv_prod_eq_add_of_ac_right _ _ _ _ (h 0),
          hkl, add_comm, Fin.sum_univ_succ]

private theorem gaussianResponseLaw_ac_and_klDiv {variance : ℝ≥0} (hvar : 0 < variance)
    (a b : Response n) :
    gaussianResponseLaw a variance ≪ gaussianResponseLaw b variance ∧
      klDiv (gaussianResponseLaw a variance) (gaussianResponseLaw b variance) =
        ENNReal.ofReal ((∑ i, (a i - b i) ^ 2) / (2 * (variance : ℝ))) := by
  obtain ⟨hac, hkl⟩ := klDiv_pi_fin_of_ac (fun i => gaussianReal (a i) variance)
    (fun i => gaussianReal (b i) variance) (fun i => gaussianReal_ac_sameVariance (a i) (b i) hvar)
  refine ⟨hac, hkl.trans ?_⟩
  simp_rw [klDiv_gaussianReal_sameVariance _ _ hvar]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_div]

/-- KL divergence between isotropic Gaussian response laws of equal positive variance. -/
theorem klDiv_gaussianResponseLaw_sameVariance (a b : Response n) {variance : ℝ≥0}
    (hvar : 0 < variance) :
    klDiv (gaussianResponseLaw a variance) (gaussianResponseLaw b variance) =
      ENNReal.ofReal ((∑ i, (a i - b i) ^ 2) / (2 * (variance : ℝ))) :=
  (gaussianResponseLaw_ac_and_klDiv hvar a b).2

/-- The conditional response KL at a fixed observed design. -/
theorem klDiv_gaussianResponseKernel_sameVariance (β γ : Feature p) (x : Design n p)
    {variance : ℝ≥0} (hvar : 0 < variance) :
    klDiv (gaussianResponseKernel β variance x) (gaussianResponseKernel γ variance x) =
      ENNReal.ofReal ((∑ i, (predict (x i) (β - γ)) ^ 2) / (2 * (variance : ℝ))) := by
  rw [gaussianResponseKernel_apply, gaussianResponseKernel_apply,
    klDiv_gaussianResponseLaw_sameVariance _ _ hvar]
  simp only [fittedResponse, predict_eq_inner, inner_sub_left]

/-- The conditional response contribution, averaged under the design law ρ.
The nonnegative integral allows design laws without a finite second moment. -/
theorem klDiv_gaussianResponseKernel_compProd_sameVariance (ρ : Measure (Design n p))
    [IsFiniteMeasure ρ] (β γ : Feature p) {variance : ℝ≥0} (hvar : 0 < variance) :
    klDiv (ρ ⊗ₘ gaussianResponseKernel β variance) (ρ ⊗ₘ gaussianResponseKernel γ variance) =
      ∫⁻ x, ENNReal.ofReal ((∑ i, (predict (x i) (β - γ)) ^ 2) / (2 * (variance : ℝ))) ∂ρ := by
  have hac (x : Design n p) : gaussianResponseKernel β variance x ≪
      gaussianResponseKernel γ variance x := by
    rw [gaussianResponseKernel_apply, gaussianResponseKernel_apply]
    exact (gaussianResponseLaw_ac_and_klDiv hvar _ _).1
  rw [klDiv_compProd_sameMeasure_eq_lintegral_of_ac ρ _ _ hac]
  exact lintegral_congr fun x => klDiv_gaussianResponseKernel_sameVariance β γ x hvar

private theorem integratedResponseKL_gaussianRows {cov : Covariance p} (hcov : cov.PosSemidef)
    (θ : Feature p) {variance : ℝ≥0} (hvar : 0 < variance) :
    (∫⁻ x, ENNReal.ofReal ((∑ i : Fin n, (predict (x i) θ) ^ 2) /
      (2 * (variance : ℝ))) ∂gaussianRows n cov) =
      ENNReal.ofReal ((n : ℝ) * quadraticLoss cov θ / (2 * (variance : ℝ))) := by
  let ρ := gaussianRows n cov
  have hrow (i : Fin n) : HasLaw (fun x : Design n p => x i) (multivariateGaussian 0 cov) ρ :=
    (measurePreserving_eval (fun _ : Fin n => multivariateGaussian 0 cov) i).hasLaw
  have hscore (i : Fin n) := gaussianPredictionScore (hrow i) hcov θ
  have hmoments (i : Fin n) := gaussianReal_zero_moments (hscore i) (quadraticLoss_nonneg hcov θ)
  have hsecond (i : Fin n) : (∫ x, (predict (x i) θ) ^ 2 ∂ρ) = quadraticLoss cov θ :=
    (variance_of_integral_eq_zero (hscore i).aemeasurable (hmoments i).2.1).symm.trans
      (hmoments i).2.2
  have hintegrable (i : Fin n) : Integrable (fun x : Design n p => (predict (x i) θ) ^ 2) ρ :=
    (hmoments i).1.integrable_sq
  have hsum : Integrable (fun x : Design n p => ∑ i, (predict (x i) θ) ^ 2) ρ :=
    integrable_finsetSum Finset.univ fun i _ => hintegrable i
  have hpos : ∀ᵐ x ∂ρ, 0 ≤ (∑ i : Fin n, (predict (x i) θ) ^ 2) /
      (2 * (variance : ℝ)) := by
    exact ae_of_all ρ (fun x => by positivity)
  change (∫⁻ x, ENNReal.ofReal ((∑ i, (predict (x i) θ) ^ 2) /
    (2 * (variance : ℝ))) ∂ρ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hsum.div_const _) hpos,
    integral_div, integral_finsetSum Finset.univ (fun i _ => hintegrable i)]
  simp_rw [hsecond]
  simp [nsmul_eq_mul]

/-- The conditional response KL averaged under independent centered Gaussian design rows. -/
theorem lintegral_klDiv_gaussianResponseKernel_gaussianRows {cov : Covariance p}
    (hcov : cov.PosSemidef) (β γ : Feature p) {variance : ℝ≥0} (hvar : 0 < variance) :
    (∫⁻ x, klDiv (gaussianResponseKernel β variance x) (gaussianResponseKernel γ variance x)
      ∂gaussianRows n cov) =
      ENNReal.ofReal ((n : ℝ) * quadraticLoss cov (β - γ) / (2 * (variance : ℝ))) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal ((∑ i : Fin n, (predict (x i) (β - γ)) ^ 2) /
          (2 * (variance : ℝ))) ∂gaussianRows n cov :=
        lintegral_congr fun x => klDiv_gaussianResponseKernel_sameVariance β γ x hvar
    _ = _ := integratedResponseKL_gaussianRows hcov (β - γ) hvar

/-- When the two experiments have the same response variance, their joint KL
is the design KL plus the response contribution under the first design law. -/
theorem klDiv_gaussianExperiments_sameVariance {cov : Covariance p} (hcov : cov.PosSemidef)
    (otherCov : Covariance p) (β γ : Feature p) {variance : ℝ≥0} (hvar : 0 < variance) :
    klDiv (gaussianRows n cov ⊗ₘ gaussianResponseKernel β variance)
      (gaussianRows n otherCov ⊗ₘ gaussianResponseKernel γ variance) =
      klDiv (gaussianRows n cov) (gaussianRows n otherCov) +
        ENNReal.ofReal ((n : ℝ) * quadraticLoss cov (β - γ) / (2 * (variance : ℝ))) := by
  rw [klDiv_compProd_eq_add, klDiv_gaussianResponseKernel_compProd_sameVariance _ β γ hvar,
    integratedResponseKL_gaussianRows hcov (β - γ) hvar]

/-- A common design law contributes zero divergence, including for singular covariance. -/
theorem klDiv_gaussianExperiments_sameDesign {cov : Covariance p} (hcov : cov.PosSemidef)
    (β γ : Feature p) {variance : ℝ≥0} (hvar : 0 < variance) :
    klDiv (gaussianRows n cov ⊗ₘ gaussianResponseKernel β variance)
      (gaussianRows n cov ⊗ₘ gaussianResponseKernel γ variance) =
      ENNReal.ofReal ((n : ℝ) * quadraticLoss cov (β - γ) / (2 * (variance : ℝ))) := by
  simpa only [klDiv_self, zero_add] using
    klDiv_gaussianExperiments_sameVariance (n := n) hcov cov β γ hvar

end Papers.arxiv_2612_42617
