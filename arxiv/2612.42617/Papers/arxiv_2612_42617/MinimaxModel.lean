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

public import Papers.arxiv_2612_42617.RotationResponseKL
public import Papers.arxiv_2612_42617.NoiselessMeasurement

/-! # Oriented source balls and the minimax learning risk

The set of allowed spectra determines which eigenvalues can occur. Each spectrum may
have any orthogonal eigenbasis. The response law in the supremum ranges over all
latent training laws satisfying the paper's exact conditional moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Independent Gaussian training features, measurement errors and response errors. -/
noncomputable def gaussianLatentLaw (n : ℕ) (D : Covariance p) (c σ₀sq : ℝ≥0) :
    Measure (LatentTraining n p) :=
  ((gaussianRows n D).prod (gaussianRows n (isotropicCovariance p c))).prod
    (gaussianResponseLaw 0 σ₀sq)

instance (D : Covariance p) (c σ₀sq : ℝ≥0) :
    IsProbabilityMeasure (gaussianLatentLaw n D c σ₀sq) := by
  unfold gaussianLatentLaw
  infer_instance

theorem gaussianLatentLaw_design (n : ℕ) (D : Covariance p) (c σ₀sq : ℝ≥0) :
    HasTrainingDesign (gaussianLatentLaw n D c σ₀sq) D c :=
  measurePreserving_fst.hasLaw

theorem gaussianLatentLaw_noise (n : ℕ) (D : Covariance p) (c σ₀sq : ℝ≥0) :
    HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq)
      (gaussianLatentLaw n D c σ₀sq) :=
  measurePreserving_snd.hasLaw

theorem gaussianLatentLaw_indep (n : ℕ) (D : Covariance p) (c σ₀sq : ℝ≥0) :
    IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst (gaussianLatentLaw n D c σ₀sq) :=
  (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm

/-- The response moment class in the paper. -/
structure AdmissibleTraining (μ : Measure (LatentTraining n p)) (D : Covariance p)
    (c σ₀sq : ℝ≥0) : Prop where
  probability : IsProbabilityMeasure μ
  design : HasTrainingDesign μ D c
  centered : HasCenteredTrainingErrors μ
  covariance : condSecondMoment μ (latentTrainingSigma n p) Prod.snd
    =ᵐ[μ] fun _ => (σ₀sq : ℝ) • (1 : Covariance n)

theorem gaussianLatentLaw_admissible (n : ℕ) (D : Covariance p) (c σ₀sq : ℝ≥0) :
    AdmissibleTraining (gaussianLatentLaw n D c σ₀sq) D c σ₀sq := by
  obtain ⟨hcenter, hcov⟩ := gaussianTrainingErrors_exactMoments
    (gaussianLatentLaw_noise n D c σ₀sq) (gaussianLatentLaw_indep n D c σ₀sq)
  exact ⟨inferInstance, gaussianLatentLaw_design n D c σ₀sq, hcenter, hcov⟩

/-- A source witness written in the clean covariance eigenbasis. -/
noncomputable def diagonalSource (d : Fin p → ℝ) (ν : ℝ) (w : Feature p) : Feature p :=
  WithLp.toLp 2 (fun i => d i ^ ((ν - 1) / 2) * w i)

@[simp] theorem diagonalSource_one (d : Fin p → ℝ) (w : Feature p) :
    diagonalSource d 1 w = w := by
  ext i
  simp [diagonalSource]

theorem diagonalSource_single (d : Fin p → ℝ) (ν R : ℝ) (k : Fin p) :
    diagonalSource d ν (EuclideanSpace.single k R) =
      EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2)) := by
  ext i
  by_cases h : k = i
  · subst i
    simp [diagonalSource, mul_comm]
  · simp [diagonalSource, Ne.symm h]

/-- A spectral class includes every orthogonal orientation of an allowed spectrum. -/
def InOrientedSourceBall (spectra : Set (Fin p → ℝ)) (ν R : ℝ) (D : Covariance p)
    (θ : Feature p) : Prop :=
  ∃ d ∈ spectra, (∀ i, 0 ≤ d i) ∧ ∃ (U : Covariance p) (w : Feature p),
    U * Uᵀ = 1 ∧ ‖w‖ ≤ R ∧ D = U * diagonal d * Uᵀ ∧ θ = rotateFeature U (diagonalSource d ν w)

/-- The paper's general bounded spectral class before imposing decay assumptions. -/
def boundedSpectra (p : ℕ) (dMax : ℝ) : Set (Fin p → ℝ) :=
  {d | Antitone d ∧ (∀ i, 0 ≤ d i ∧ d i ≤ dMax) ∧ ∃ i, 0 < d i}

theorem diagonal_inOrientedSourceBall {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hdmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (ν : ℝ) {R : ℝ} (w : Feature p) (hw : ‖w‖ ≤ R) :
    InOrientedSourceBall spectra ν R (diagonal d) (diagonalSource d ν w) := by
  refine ⟨d, hdmem, hd, 1, w, by simp, hw, by simp, ?_⟩
  simp [rotateFeature]

theorem rotated_single_inOrientedSourceBall {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hdmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) (k : Fin p) :
    InOrientedSourceBall spectra ν R (U * diagonal d * Uᵀ)
      (rotateFeature U (EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2)))) := by
  refine ⟨d, hdmem, hd, U, EuclideanSpace.single k R, hU, ?_, rfl, ?_⟩
  · simp [Real.norm_eq_abs, abs_of_nonneg hR]
  · rw [diagonalSource_single]

/-- At zero measurement variance, θ itself represents the optimal linear score
in the D-seminorm, including for singular D. -/
noncomputable def modelLearningRisk (ρ : Measure (ObservedTraining n p)) (D : Covariance p)
    (c : ℝ≥0) (θ : Feature p) (fit : ObservedTraining n p → Feature p) : ℝ≥0∞ :=
  if c = 0 then ∫⁻ s, ENNReal.ofReal (quadraticLoss D (fit s - θ)) ∂ρ
  else learningRisk ρ D c θ fit

theorem modelLearningRisk_of_pos (ρ : Measure (ObservedTraining n p)) (D : Covariance p)
    {c : ℝ≥0} (hc : 0 < c) (θ : Feature p) (fit : ObservedTraining n p → Feature p) :
    modelLearningRisk ρ D c θ fit = learningRisk ρ D c θ fit := by
  simp [modelLearningRisk, hc.ne']

/-- At the singular endpoint the same risk is obtained from the canonical range projection. -/
theorem modelLearningRisk_zero (ρ : Measure (ObservedTraining n p)) {D : Covariance p}
    (hD : D.PosSemidef) (θ : Feature p) (fit : ObservedTraining n p → Feature p) :
    modelLearningRisk ρ D 0 θ fit =
      ∫⁻ s, ENNReal.ofReal (quadraticLoss D (fit s - noiselessCoefficient D θ)) ∂ρ := by
  simp [modelLearningRisk, quadraticLoss_sub_noiselessCoefficient hD]

/-- Supremum over all admissible latent experiments for one fixed observed-data rule. -/
noncomputable def worstLearningRisk (spectra : Set (Fin p → ℝ)) (ν R : ℝ) (c σ₀sq : ℝ≥0)
    (fit : ObservedTraining n p → Feature p) : ℝ≥0∞ :=
  ⨆ (D : Covariance p) (θ : Feature p) (_ : InOrientedSourceBall spectra ν R D θ)
    (μ : Measure (LatentTraining n p)) (_ : AdmissibleTraining μ D c σ₀sq),
    modelLearningRisk (observedTrainingLaw μ θ) D c θ fit

/-- One measurable rule must serve the entire covariance, signal and noise class. -/
noncomputable def minimaxLearningRisk (n : ℕ) (spectra : Set (Fin p → ℝ)) (ν R : ℝ)
    (c σ₀sq : ℝ≥0) : ℝ≥0∞ :=
  ⨅ fit : {f : ObservedTraining n p → Feature p // Measurable f},
    worstLearningRisk spectra ν R c σ₀sq fit.val

theorem modelLearningRisk_le_worstLearningRisk {spectra : Set (Fin p → ℝ)} {ν R : ℝ}
    {D : Covariance p} {θ : Feature p} (hsource : InOrientedSourceBall spectra ν R D θ)
    {μ : Measure (LatentTraining n p)} {c σ₀sq : ℝ≥0} (hμ : AdmissibleTraining μ D c σ₀sq)
    (fit : ObservedTraining n p → Feature p) :
    modelLearningRisk (observedTrainingLaw μ θ) D c θ fit ≤
      worstLearningRisk spectra ν R c σ₀sq fit :=
  le_iSup_of_le D <| le_iSup_of_le θ <| le_iSup_of_le hsource <| le_iSup_of_le μ <|
    le_iSup_of_le hμ le_rfl

theorem le_minimaxLearningRisk {spectra : Set (Fin p → ℝ)} {ν R : ℝ} {c σ₀sq : ℝ≥0}
    {L : ℝ≥0∞} (h : ∀ fit : ObservedTraining n p → Feature p, Measurable fit →
      L ≤ worstLearningRisk spectra ν R c σ₀sq fit) :
    L ≤ minimaxLearningRisk n spectra ν R c σ₀sq :=
  le_iInf fun fit => h fit.val fit.property

end Papers.arxiv_2612_42617
