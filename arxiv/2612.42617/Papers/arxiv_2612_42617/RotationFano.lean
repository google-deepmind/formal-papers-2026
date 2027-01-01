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

public import Papers.arxiv_2612_42617.ReferenceFano
public import Papers.arxiv_2612_42617.RotationSeparation

/-!
# Fano's inequality for the Gaussian measurement rotation family
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- Given a packing of at least four directions and the prescribed KL budget,
the rotated measurement experiments give the stated learning-risk lower bound. -/
theorem ofReal_le_iSup_planeRotation_learningRisk_of_fano
    {n p : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] [LinearOrder ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hcard : 4 ≤ Fintype.card ι)
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (k : Fin p) (hdk : 0 < d k)
    {c σ₀sq : ℝ≥0} (hc : 0 < c) (hσ : 0 < σ₀sq) (T : Finset (Fin p)) (hk : k ∉ T)
    (hT : ∀ j ∈ T, d j ≤ (c : ℝ)) (v : ι → Fin p → ℝ)
    (hv : ∀ i j, j ∉ T → v i j = 0) (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    {ν R cMax dMax ε₀ packingSq t : ℝ} (hν : 1 ≤ ν) (hcMax : (c : ℝ) ≤ cMax) (hdMax : d k ≤ dMax)
    (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1) (ht₀ : 0 ≤ t)
    (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * ((c : ℝ) / ((c : ℝ) + d k)))
    (hpack : ∀ i j, j ≠ i → packingSq ≤ ‖(WithLp.toLp 2 (v j - v i) : Feature p)‖ ^ 2)
    (hbudget : (1 / 2 + (9 / 8 : ℝ) * (R ^ 2 * cMax * dMax ^ (ν - 1) / (σ₀sq : ℝ))) *
      (ε₀ * (T.card : ℝ)) ≤ Real.log (Fintype.card ι : ℝ) / 4)
    {μ₀ : Measure (LatentTraining n p)} {μ : ι → Measure (LatentTraining n p)}
    [IsProbabilityMeasure μ₀] [∀ i, IsProbabilityMeasure (μ i)]
    (hdesign₀ : HasTrainingDesign μ₀ (diagonal d) c)
    (hdesign : ∀ i, HasTrainingDesign (μ i)
      (planeRotation k (v i) t * diagonal d * (planeRotation k (v i) t)ᵀ) c)
    (hnoise₀ : HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq) μ₀)
    (hnoise : ∀ i, HasLaw (Prod.snd : LatentTraining n p →
      Response n) (gaussianResponseLaw 0 σ₀sq) (μ i))
    (hind₀ : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ₀)
    (hind : ∀ i, IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst (μ i))
    (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit) :
    let θ₀ : Feature p := EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))
    let U := fun i => planeRotation k (v i) t
    ENNReal.ofReal (ε₀ * min 1 ((T.card : ℝ) / n) *
      (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) * packingSq / 64) ≤
      ⨆ i, learningRisk (observedTrainingLaw (μ i) (rotateFeature (U i) θ₀))
        (U i * diagonal d * (U i)ᵀ) c (rotateFeature (U i) θ₀) fit := by
  intro θ₀ U
  let P (i : ι) := observedTrainingLaw (μ i) (rotateFeature (U i) θ₀)
  let Q := observedTrainingLaw μ₀ θ₀
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hcard)
  have : ∀ i, IsProbabilityMeasure (P i) := by
    intro i
    dsimp [P, observedTrainingLaw]
    infer_instance
  have : IsProbabilityMeasure Q := by
    dsimp [Q, observedTrainingLaw]
    infer_instance
  have hKL (i : ι) : klDiv (P i) Q ≤ ENNReal.ofReal (Real.log (Fintype.card ι : ℝ) / 4) := by
    exact (klDiv_observedTrainingLaw_planeRotation_testingAngle_le hn d hd k hdk (v i) t T hk
      (hv i) (hunit i) hc hσ hT hν hcMax hdMax hε ht hdesign₀ (hdesign i) hnoise₀ (hnoise i)
      hind₀ (hind i)).trans (ENNReal.ofReal_le_ofReal hbudget)
  have htest (test : ObservedTraining n p → ι) (h : Measurable test) :
      ENNReal.ofReal (1 / 4) ≤ averageTestingError P test :=
    one_quarter_le_averageTestingError_of_referenceKL P Q hcard test h
      (averageReferenceKL_le_of_forall P Q hKL)
  calc
    _ = ENNReal.ofReal (ε₀ * min 1 ((T.card : ℝ) / n) *
        (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) * packingSq / 16) *
        ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_mul' (by norm_num : 0 ≤ (1 / 4 : ℝ))]
      congr 1
      ring
    _ ≤ _ := mul_testingError_le_iSup_planeRotation_learningRisk P d hd k hdk hc ν R t ht₀
      T hk v hv hunit hε ht hpack fit hfit htest

end Papers.arxiv_2612_42617
