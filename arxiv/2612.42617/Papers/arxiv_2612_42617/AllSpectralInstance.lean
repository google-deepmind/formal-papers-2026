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

public import Papers.arxiv_2612_42617.InstanceStructuredLower
public import Papers.arxiv_2612_42617.ReferenceFano
public import Papers.arxiv_2612_42617.TestingReduction

/-! # Fixed-instance benchmarks over all deterministic Borel filters -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Oracle over all deterministic measurable spectral filters. Real Borel
representatives suffice because
the sample covariance is nonnegative (see `exists_measurable_filterExtension`). -/
noncomputable def allSpectralInstanceRisk (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (c : ℝ≥0) : ℝ≥0∞ :=
  ⨅ f : {g : ℝ → ℝ // Measurable g},
    modelLearningRisk (observedTrainingLaw μ θ) D c θ (spectralEstimator f.val)

theorem allSpectralInstanceRisk_le_filter (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (c : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) :
    allSpectralInstanceRisk μ D θ c ≤
      modelLearningRisk (observedTrainingLaw μ θ) D c θ (spectralEstimator f) :=
  iInf_le (fun g : {g : ℝ → ℝ // Measurable g} =>
    modelLearningRisk (observedTrainingLaw μ θ) D c θ (spectralEstimator g.val)) ⟨f, hf⟩

theorem allSpectralInstanceRisk_le_locallyRegular (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (c M : ℝ≥0) (lo hi : ℝ) :
    allSpectralInstanceRisk μ D θ c ≤ instanceSpectralRisk μ D θ c M lo hi :=
  le_iInf fun f => allSpectralInstanceRisk_le_filter μ D θ c f.property.1

theorem allSpectralInstanceRisk_zero_eq_locallyRegular (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (M : ℝ≥0) (lo hi : ℝ) :
    allSpectralInstanceRisk μ D θ 0 = instanceSpectralRisk μ D θ 0 M lo hi := by
  refine le_antisymm (allSpectralInstanceRisk_le_locallyRegular ..) (le_iInf fun f => ?_)
  exact iInf_le (fun g : locallyRegularSpectralClass lo hi M 0 =>
    modelLearningRisk (observedTrainingLaw μ θ) D 0 θ (spectralEstimator g.val))
    ⟨f.val, (mem_locallyRegularSpectralClass_zero lo hi M f.val).mpr f.property⟩

theorem allSpectralInstanceRisk_structured_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hs : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hμ : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq) :
    ENNReal.ofReal ((min L 1 / 2) * classStructuredRate n {d} c σsq ν 1) ≤
      allSpectralInstanceRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) c :=
  le_iInf fun f => fixedInstance_structured_risk_lower hn d hd U hU hs c σsq hμ f.property

/-- Wherever the latent rate dominates, the structured certificate gives the full
two-term lower bound, including positive measurement error. -/
theorem allSpectralInstanceRisk_lower_of_latent_dominates {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hs : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hμ : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    (hdom : instancePerturbationRate d θ c ≤ classStructuredRate n {d} c σsq ν 1) :
    ENNReal.ofReal ((min L 1 / 4) *
      (classStructuredRate n {d} c σsq ν 1 + instancePerturbationRate d θ c)) ≤
      allSpectralInstanceRisk μ (U*diagonal d*Uᵀ) (rotateFeature U θ) c := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (allSpectralInstanceRisk_structured_lower hn d hd U hU hs c σsq hμ)
  have hL : 0 ≤ min L 1 := le_min hs.positiveLower.le zero_le_one
  nlinarith only [mul_nonneg hL (sub_nonneg.mpr hdom)]

/-- A KL packing on the joint rotation orbit bounds the oracle at any one orientation,
for every response law with the stipulated moments. No regularity of the filters
and no source or asymptotic assumptions enter this testing step. -/
theorem allSpectralInstanceRisk_lower_of_orbit_packing
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p) {c : ℝ≥0} (hc : 0 < c) (σsq : ℝ≥0)
    (U : ι → Covariance p) (hU : ∀ i, U i * (U i)ᵀ = 1)
    (μ : ι → Measure (LatentTraining n p))
    (hμ : ∀ i, AdmissibleTraining (μ i) (U i * diagonal d * (U i)ᵀ) c σsq)
    (Q : Measure (ObservedTraining n p)) [IsProbabilityMeasure Q]
    (hcard : 4 ≤ Fintype.card ι) {sep : ℝ}
    (hsep : ∀ i j, j ≠ i → sep ≤
      ‖predictiveCoefficient (U j * diagonal d * (U j)ᵀ) c (rotateFeature (U j) θ) -
        predictiveCoefficient (U i * diagonal d * (U i)ᵀ) c (rotateFeature (U i) θ)‖ ^ 2)
    (hkl : averageReferenceKL (fun i => observedTrainingLaw (μ i) (rotateFeature (U i) θ)) Q ≤
      ENNReal.ofReal (Real.log (Fintype.card ι : ℝ) / 4))
    (V : Covariance p) (hV : V * Vᵀ = 1) {ν : Measure (LatentTraining n p)}
    (hν : AdmissibleTraining ν (V * diagonal d * Vᵀ) c σsq) :
    ENNReal.ofReal ((c : ℝ) * sep / 16) ≤
      allSpectralInstanceRisk ν (V*diagonal d*Vᵀ) (rotateFeature V θ) c := by
  let P := fun i => observedTrainingLaw (μ i) (rotateFeature (U i) θ)
  let D := fun i => U i * diagonal d * (U i)ᵀ
  have hD (i) : (D i).PosSemidef := by
    simpa only [D, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same (U i)
  have (i : ι) : IsProbabilityMeasure (P i) := by
    unfold P observedTrainingLaw
    apply (Measure.isProbabilityMeasure_map_iff _).mpr (hμ i).probability
    unfold observation trainingCovariates trainingResponse predict dotProduct
    fun_prop
  refine le_iInf fun f => ?_
  have htest := mul_testingError_le_iSup_learningRisk P D hD (fun i => rotateFeature (U i) θ) c
    (spectralEstimator f.val) (measurable_spectralEstimator f.property) hsep
    (fun test h => one_quarter_le_averageTestingError_of_referenceKL P Q hcard test h hkl)
  rw [← ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (c : ℝ)*sep/4*(1/4) = c*sep/16 by ring] at htest
  refine htest.trans (iSup_le fun i => le_of_eq ?_)
  rw [← modelLearningRisk_of_pos _ _ hc, fixedSignal_spectralRisk d hd V hV θ c σsq hν f.property]
  exact fixedSignal_spectralRisk d hd (U i) (hU i) θ c σsq (hμ i) f.property

end Papers.arxiv_2612_42617
