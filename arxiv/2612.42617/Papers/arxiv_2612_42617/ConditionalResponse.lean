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

public import Papers.arxiv_2612_42617.TrainingReduction

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.Matrix

/-!
# Conditional response moments

The original response errors are conditionally centered given the latent design.
The covariance equality and ceiling follow from the same conditional-moment identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Use continuity of the extended norm on the space of real matrix entries. -/
noncomputable local instance : ContinuousENorm (Covariance n) :=
  inferInstanceAs (ContinuousENorm (Fin n → Fin n → ℝ))

section MatrixMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

private theorem ae_matrix_eq_of_entries {A B : Ω → Covariance n}
    (h : ∀ i j, (fun s => A s i j) =ᵐ[μ] fun s => B s i j) : A =ᵐ[μ] B := by
  have hAll : ∀ᵐ s ∂μ, ∀ i j, A s i j = B s i j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact h i
  filter_upwards [hAll] with s hs
  exact Matrix.ext hs

private theorem integrable_vecMulVec {f g : Ω → Response n}
    (hf : ∀ i, MemLp (fun s => f s i) 2 μ) (hg : ∀ i, MemLp (fun s => g s i) 2 μ) :
    Integrable (fun s => Matrix.vecMulVec (f s) (g s)) μ :=
  Integrable.of_eval fun i => Integrable.of_eval fun j => (hf i).integrable_mul (hg j)

private theorem condExp_matrix_entry {A : Ω → Covariance n} (hA : Integrable A μ)
    (m : MeasurableSpace Ω) (i j : Fin n) :
    (fun s => (μ[A | m]) s i j) =ᵐ[μ] μ[(fun s => A s i j) | m] := by
  let row : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i
  let column : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  let entry : Covariance n →L[ℝ] ℝ := column.comp row
  exact entry.comp_condExp_comm (m := m) hA

private theorem condSecondMoment_eq_condExp {g : Ω → Response n} (m : MeasurableSpace Ω)
    (hg : ∀ i, MemLp (fun s => g s i) 2 μ) :
    @condSecondMoment n Ω mΩ μ m g =ᵐ[μ] μ[(fun s => Matrix.vecMulVec (g s) (g s)) | m] :=
  ae_matrix_eq_of_entries (mΩ := mΩ) (μ := μ) fun i j =>
    (condExp_matrix_entry (mΩ := mΩ) (integrable_vecMulVec (mΩ := mΩ) hg hg) m i j).symm

private theorem condExp_matrix_posSemidef [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {A : Ω → Covariance n} (hA : Integrable A μ)
    (hPos : ∀ᵐ s ∂μ, (A s).PosSemidef) :
    ∀ᵐ s ∂μ, ((μ[A | m]) s).PosSemidef := by
  have hConvex : Convex ℝ {B : Covariance n | B.PosSemidef} := by
    intro A hA B hB a b ha hb _
    exact ((show A.PosSemidef from hA).smul ha).add ((show B.PosSemidef from hB).smul hb)
  exact Convex.condExp_mem hm hA isClosed_setOfPred_posSemidef hConvex hPos

end MatrixMoments

/-- An isotropic Gaussian array has its original moments conditional on an independent variable. -/
theorem conditionalGaussianArrayMoments {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Response n}
    {x : Ω → Y} {δ : ℝ} (hδ : 0 ≤ δ) (hv : HasLaw v (Measure.pi
      (fun _ : Fin n => gaussianReal 0 δ.toNNReal)) μ) (hi : IndepFun v x μ)
    (hv_meas : Measurable v) (hx_meas : Measurable x) :
    (∀ i, MemLp (fun s => v s i) 2 μ) ∧
      CondCentered μ (MeasurableSpace.comap x inferInstance) v ∧
      (condSecondMoment μ (MeasurableSpace.comap x inferInstance) v
        =ᵐ[μ] fun _ => δ • (1 : Covariance n)) := by
  have hrow (i : Fin n) : HasLaw (fun s => v s i) (gaussianReal 0 δ.toNNReal) μ :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 δ.toNNReal) i).hasLaw.fun_comp hv
  have hMoments (i : Fin n) := gaussianReal_zero_moments (hrow i) hδ
  have hLp (i : Fin n) : MemLp (fun s => v s i) 2 μ :=
    (hMoments i).1
  have hmean (i : Fin n) : (∫ s, v s i ∂μ) = 0 := (hMoments i).2.1
  have hRowsIndep : iIndepFun (fun i s => v s i) μ :=
    (iIndepFun_iff_hasLaw_pi_pi hrow).mpr hv
  have hsecond (i j : Fin n) :
      (∫ s, v s i * v s j ∂μ) = (δ • (1 : Covariance n)) i j := by
    by_cases hij : i = j
    · subst j
      simpa [pow_two] using
        (variance_of_integral_eq_zero (hrow i).aemeasurable (hmean i)).symm.trans (hMoments i).2.2
    · have hcross := (hRowsIndep.indepFun hij).integral_mul_eq_mul_integral
        (hrow i).aemeasurable.aestronglyMeasurable (hrow j).aemeasurable.aestronglyMeasurable
      simpa [hmean, Matrix.one_apply, hij] using hcross
  have hcondition (f : Response n → ℝ) (hf : Measurable f) :
      μ[(fun s => f (v s)) | MeasurableSpace.comap x inferInstance]
        =ᵐ[μ] fun _ => ∫ s, f (v s) ∂μ :=
    condExp_indep_eq hv_meas.comap_le hx_meas.comap_le
      (hf.comp (comap_measurable v)).stronglyMeasurable hi
  refine ⟨hLp, ?_, ?_⟩
  · intro i
    simpa only [hmean, Pi.zero_def] using hcondition (fun a => a i) (measurable_pi_apply i)
  · apply ae_matrix_eq_of_entries (mΩ := mΩ) (μ := μ)
    intro i j
    simpa only [condSecondMoment, hsecond] using
      hcondition (fun a => a i * a j) ((measurable_pi_apply i).mul (measurable_pi_apply j))

theorem condExp_zero_of_tower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m₁ m₂ : MeasurableSpace Ω} {f : Ω → ℝ}
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (hf : μ[f | m₂] =ᵐ[μ] 0) :
    μ[f | m₁] =ᵐ[μ] 0 := by
  exact (condExp_condExp_of_le h₁₂ h₂).symm.trans
    ((condExp_congr_ae hf).trans (by rw [condExp_zero]))

/-- The observed response residual is square integrable and conditionally centered.
Its conditional covariance is the Gaussian measurement contribution plus the original
response covariance averaged over the latent design given the observed design. -/
theorem observedResponseMoments {μ : Measure (LatentTraining n p)} [IsProbabilityMeasure μ]
    {D : Covariance p} {c : ℝ≥0} (hD : D.PosSemidef) (hc : 0 < c)
    (hdesign : HasTrainingDesign μ D c) (herr : HasCenteredTrainingErrors μ) (θ : Feature p) :
    (∀ i, MemLp (fun s => responseResidual D c θ s i) 2 μ) ∧
      CondCentered μ (observedTrainingSigma n p) (responseResidual D c θ) ∧
      (condSecondMoment μ (observedTrainingSigma n p) (responseResidual D c θ)
        =ᵐ[μ] fun s => measurementLoss D c θ • (1 : Covariance n) +
          (μ[condSecondMoment μ (latentTrainingSigma n p) Prod.snd |
            observedTrainingSigma n p]) s) := by
  let v := gaussianRemainder (n := n) D c θ
  let e : LatentTraining n p → Response n := Prod.snd
  let ξ := responseResidual (n := n) D c θ
  have hmL : latentTrainingSigma n p ≤ (inferInstance : MeasurableSpace (LatentTraining n p)) :=
    latentTrainingSigma_le
  have hmXL : observedTrainingSigma n p ≤ latentTrainingSigma n p :=
    observedTrainingSigma_le_latent
  have hvm : Measurable[latentTrainingSigma n p] v := gaussianRemainder_measurable_latent D c θ
  have hxm : Measurable (trainingCovariates : LatentTraining n p → Design n p) :=
    trainingCovariates_measurable_latent.mono hmL le_rfl
  obtain ⟨_, hδ, hvlaw, hind⟩ :=
    gaussianRemainder_training n p μ D c θ inferInstance hD hc hdesign
  obtain ⟨hvLp, hvCenter, hvSecond⟩ :=
    conditionalGaussianArrayMoments hδ hvlaw hind (hvm.mono hmL le_rfl) hxm
  have heLp (i : Fin n) : MemLp (fun s => e s i) 2 μ := herr.1 i
  have heCenter : CondCentered μ (observedTrainingSigma n p) e :=
    fun i => condExp_zero_of_tower hmXL hmL (herr.2 i)
  have hξEq : ξ = v + e := responseResidual_eq_gaussianRemainder_add D c θ
  have hξLp (i : Fin n) : MemLp (fun s => ξ s i) 2 μ := by
    rw [hξEq]
    exact (hvLp i).add (heLp i)
  have hξCenter : CondCentered μ (observedTrainingSigma n p) ξ := by
    intro i
    rw [hξEq]
    change μ[(fun s => v s i) + (fun s => e s i) | observedTrainingSigma n p] =ᵐ[μ] 0
    exact (condExp_add ((hvLp i).integrable (by norm_num))
      ((heLp i).integrable (by norm_num)) (observedTrainingSigma n p)).trans
      (by simpa only [add_zero] using (hvCenter i).add (heCenter i))
  have hcross (i j : Fin n) :
      μ[(fun s => v s i * e s j) | observedTrainingSigma n p] =ᵐ[μ] 0 := by
    apply condExp_zero_of_tower hmXL hmL
    have hvi := ((measurable_pi_apply i).comp hvm).stronglyMeasurable
    refine (condExp_mul_of_stronglyMeasurable_left hvi ((hvLp i).integrable_mul (heLp j))
      ((heLp j).integrable (by norm_num))).trans ?_
    filter_upwards [herr.2 j] with s hs
    change v s i * (μ[(fun t => t.2 j) | latentTrainingSigma n p]) s = 0
    rw [show (μ[(fun t => t.2 j) | latentTrainingSigma n p]) s = 0 from hs, mul_zero]
  let vv : LatentTraining n p → Covariance n := fun s => Matrix.vecMulVec (v s) (v s)
  let ee : LatentTraining n p → Covariance n := fun s => Matrix.vecMulVec (e s) (e s)
  let ve : LatentTraining n p → Covariance n := fun s => Matrix.vecMulVec (v s) (e s)
  let ev : LatentTraining n p → Covariance n := fun s => Matrix.vecMulVec (e s) (v s)
  have hvv : Integrable vv μ := integrable_vecMulVec hvLp hvLp
  have hee : Integrable ee μ := integrable_vecMulVec heLp heLp
  have hve : Integrable ve μ := integrable_vecMulVec hvLp heLp
  have hev : Integrable ev μ := integrable_vecMulVec heLp hvLp
  have hveZero : μ[ve | observedTrainingSigma n p] =ᵐ[μ] 0 :=
    ae_matrix_eq_of_entries fun i j =>
      (condExp_matrix_entry hve (observedTrainingSigma n p) i j).trans
        (by simpa [ve, Matrix.vecMulVec_apply, Pi.zero_def] using hcross i j)
  have hevZero : μ[ev | observedTrainingSigma n p] =ᵐ[μ] 0 :=
    ae_matrix_eq_of_entries fun i j =>
      (condExp_matrix_entry hev (observedTrainingSigma n p) i j).trans
        (by simpa [ev, Matrix.vecMulVec_apply, Pi.zero_def, mul_comm] using hcross j i)
  have hξOuter : (fun s => Matrix.vecMulVec (ξ s) (ξ s)) = (vv + ee) + (ve + ev) := by
    funext s
    ext i j
    simp only [hξEq, vv, ee, ve, ev, Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply]
    ring
  have hξSecond : μ[(fun s => Matrix.vecMulVec (ξ s) (ξ s)) | observedTrainingSigma n p]
      =ᵐ[μ] μ[vv | observedTrainingSigma n p] + μ[ee | observedTrainingSigma n p] := by
    rw [hξOuter]
    refine (condExp_add (hvv.add hee) (hve.add hev) (observedTrainingSigma n p)).trans ?_
    have hz := (condExp_add hve hev (observedTrainingSigma n p)).trans (hveZero.add hevZero)
    simpa only [add_zero] using (condExp_add hvv hee (observedTrainingSigma n p)).add hz
  have hvvSecond : μ[vv | observedTrainingSigma n p] =ᵐ[μ]
      fun _ => measurementLoss D c θ • (1 : Covariance n) :=
    (condSecondMoment_eq_condExp (observedTrainingSigma n p) hvLp).symm.trans hvSecond
  have heeSecond : μ[ee | observedTrainingSigma n p] =ᵐ[μ]
      μ[condSecondMoment μ (latentTrainingSigma n p) e | observedTrainingSigma n p] :=
    (condExp_condExp_of_le hmXL hmL).symm.trans
      (condExp_congr_ae (condSecondMoment_eq_condExp (latentTrainingSigma n p) heLp).symm)
  exact ⟨hξLp, hξCenter, (condSecondMoment_eq_condExp (observedTrainingSigma n p) hξLp).trans
    (hξSecond.trans (hvvSecond.add heeSecond))⟩

/-- The exact conditional covariance case for the spectral comparison. -/
theorem observedRegression (n p : ℕ) : ObservedRegressionStatement n p := by
  intro μ D c θ σ₀sq hμ hD hc _ hdesign herr hExact
  let _ := hμ
  obtain ⟨_, hCenter, hMoment⟩ := observedResponseMoments hD hc hdesign herr θ
  have hmX : observedTrainingSigma n p ≤ (inferInstance : MeasurableSpace (LatentTraining n p)) :=
    observedTrainingSigma_le_latent.trans latentTrainingSigma_le
  have hE := (condExp_congr_ae (m := observedTrainingSigma n p) hExact).trans
    (Filter.EventuallyEq.of_eq (condExp_const hmX (σ₀sq • (1 : Covariance n))))
  refine ⟨hCenter, ?_⟩
  filter_upwards [hMoment, hE] with s hs he
  simpa [he, add_comm, add_smul] using hs

/-- The conditional covariance ceiling for minimax analysis. -/
theorem observedCovarianceCeiling (n p : ℕ) : ObservedCovarianceCeilingStatement n p := by
  intro μ D c θ σ₀sq hμ hD hc _ hdesign herr hCeiling
  let _ := hμ
  have hmX : observedTrainingSigma n p ≤
      (inferInstance : MeasurableSpace (LatentTraining n p)) :=
    observedTrainingSigma_le_latent.trans latentTrainingSigma_le
  let M := condSecondMoment μ (latentTrainingSigma n p) (Prod.snd : LatentTraining n p → Response n)
  let gap := fun s => σ₀sq • (1 : Covariance n) - M s
  have hM : Integrable M μ :=
    integrable_condExp.congr (condSecondMoment_eq_condExp (latentTrainingSigma n p) herr.1).symm
  have hgap : Integrable gap μ := (integrable_const _).sub hM
  have hPos := condExp_matrix_posSemidef hmX hgap hCeiling
  have hGapEq : μ[gap | observedTrainingSigma n p] =ᵐ[μ]
      fun s => σ₀sq • (1 : Covariance n) - (μ[M | observedTrainingSigma n p]) s :=
    (condExp_sub (integrable_const _) hM (observedTrainingSigma n p)).trans
      ((Filter.EventuallyEq.of_eq (condExp_const hmX (σ₀sq • (1 : Covariance n)))).sub
        (Filter.EventuallyEq.refl (ae μ) (μ[M | observedTrainingSigma n p])))
  obtain ⟨_, hCenter, hMoment⟩ := observedResponseMoments hD hc hdesign herr θ
  refine ⟨hCenter, ?_⟩
  filter_upwards [hMoment, hGapEq, hPos] with s hs hg hp
  rw [hg] at hp
  rw [hs, add_smul]
  convert hp using 1
  abel

end Papers.arxiv_2612_42617
