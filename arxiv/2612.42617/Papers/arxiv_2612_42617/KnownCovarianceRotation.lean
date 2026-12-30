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

public import Papers.arxiv_2612_42617.FixedCovarianceSpectralRisk
public import Papers.arxiv_2612_42617.ResponseNoiseCeiling

/-! # A known covariance in an arbitrary eigenbasis -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The eigenbasis and spectrum are fixed *before* a measurable rule is chosen. -/
noncomputable def knownCovarianceMinimaxRisk (n : ℕ) (d : Fin p → ℝ) (U : Covariance p)
    (ν R : ℝ) (c σsq : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (fit : ObservedTraining n p → Feature p) (_ : Measurable fit),
    fixedCovarianceWorstRisk d U ν R c σsq fit

/-- Rotate the observed covariates and retain the training responses. -/
noncomputable def rotateTraining (U : Covariance p) (s : ObservedTraining n p) :
    ObservedTraining n p := (transformRows U s.1, s.2)

theorem measurable_rotateTraining (U : Covariance p) :
    Measurable (rotateTraining (n := n) U) :=
  ((continuous_transformRows U).measurable.comp measurable_fst).prodMk measurable_snd

theorem undo_rotateFeature (U : Covariance p) (hU : U * Uᵀ = 1) (v : Feature p) :
    rotateFeature Uᵀ (rotateFeature U v) = v := by
  simp [rotateFeature, mulVec_mulVec, mul_eq_one_comm.mp hU]

theorem undo_rotateTraining (U : Covariance p) (hU : U * Uᵀ = 1) (s : ObservedTraining n p) :
    rotateTraining Uᵀ (rotateTraining U s) = s := by
  refine Prod.ext ?_ rfl
  funext i
  exact undo_rotateFeature U hU (s.1 i)

private theorem gaussian_map_rotateTraining (n : ℕ) {K : Covariance p} (hK : K.PosSemidef)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c σsq : ℝ≥0) (θ : Feature p) :
    (observedTrainingLaw (gaussianLatentLaw n K c σsq) θ).map (rotateTraining U) =
      observedTrainingLaw (gaussianLatentLaw n (U*K*Uᵀ) c σsq) (rotateFeature U θ) := by
  let F := transformRows (n := n) U
  let G := Prod.map (Prod.map F F) (id : Response n → Response n)
  have hF : Measurable F := (continuous_transformRows U).measurable
  have hG : Measurable G := (hF.prodMap hF).prodMap measurable_id
  have hm (v : Feature p) : Measurable (observation (n := n) v) := by
    unfold observation trainingCovariates trainingResponse predict dotProduct
    fun_prop
  have hi : (isotropicCovariance p c).PosSemidef :=
    PosSemidef.one.smul c.coe_nonneg
  have he : U * isotropicCovariance p c * Uᵀ = isotropicCovariance p c := by
    simp [isotropicCovariance, hU]
  have hmap : (gaussianLatentLaw n K c σsq).map G =
      gaussianLatentLaw n (U*K*Uᵀ) c σsq := by
    unfold gaussianLatentLaw G
    rw [← Measure.map_prod_map _ _ (hF.prodMap hF) measurable_id,
      ← Measure.map_prod_map _ _ hF hF, Measure.map_id]
    simp only [F, gaussianRows_map_transformRows n U hK, gaussianRows_map_transformRows n U hi, he]
  rw [observedTrainingLaw, observedTrainingLaw, ← hmap,
    Measure.map_map (measurable_rotateTraining U) (hm θ), Measure.map_map (hm _) hG]
  congr 1
  funext s
  refine Prod.ext ?_ ?_
  · funext i
    exact map_add (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) U) (s.1.1 i) (s.1.2 i)
  · funext i
    change predict (s.1.1 i) θ + s.2 i =
      predict (rotateFeature U (s.1.1 i)) (rotateFeature U θ) + s.2 i
    have hT := mul_eq_one_comm.mp hU
    simp only [predict, rotateFeature, WithLp.ofLp_toLp, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, hT, one_mulVec]

/-- Transport any measurable rule back to the diagonal Gaussian experiment. -/
theorem gaussianRisk_rotate_rule {K : Covariance p} (hK : K.PosSemidef)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c σsq : ℝ≥0) (θ : Feature p)
    {fit : ObservedTraining n p → Feature p} (hf : Measurable fit) :
    modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n (U*K*Uᵀ) c σsq)
      (rotateFeature U θ)) (U*K*Uᵀ) c (rotateFeature U θ) fit =
    modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n K c σsq) θ) K c θ
      (fun s => rotateFeature Uᵀ (fit (rotateTraining U s))) := by
  have he (Q : Covariance p) (v w : Feature p) :
      quadraticLoss (U*Q*Uᵀ) (v - rotateFeature U w) =
        quadraticLoss Q (rotateFeature Uᵀ v - w) := by
    rw [← quadraticLoss_orthogonal U hU Q (rotateFeature Uᵀ v - w)]
    simp only [rotateFeature, WithLp.ofLp_sub, mulVec_sub,
      mulVec_mulVec,hU,one_mulVec,WithLp.toLp_sub,WithLp.toLp_ofLp]
  have hm (Q : Covariance p) (w : Feature p) :
      Measurable (fun s => ENNReal.ofReal (quadraticLoss Q (fit s - w))) := by
    unfold quadraticLoss dotProduct Matrix.mulVec dotProduct
    fun_prop
  rw [← gaussian_map_rotateTraining n hK U hU]
  unfold modelLearningRisk learningRisk
  rw [observedCovariance_orthogonal U hU,predictiveCoefficient_rotate _ _ _ _ hU,
    lintegral_map (hm _ _) (measurable_rotateTraining U),
    lintegral_map (hm _ _) (measurable_rotateTraining U)]
  simp only [he]


/-- Only the source witness is varied in the lower bound. -/
theorem knownCovariance_lower {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) {ν R : ℝ} (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (c σsq : ℝ≥0) (hσ : 0 < σsq) (hn : 0 < n) :
    ENNReal.ofReal (3/128 * classStructuredRate n {d} c σsq ν R) ≤
      knownCovarianceMinimaxRisk n d U ν R c σsq := by
  refine le_iInf fun fit => le_iInf fun hf => ?_
  let g := fun s => rotateFeature Uᵀ (fit (rotateTraining U s))
  have hg : Measurable g := by
    exact (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) Uᵀ).continuous.measurable.comp
      (hf.comp (measurable_rotateTraining U))
  let L := fixedCovarianceWorstRisk d U ν R c σsq fit
  have hL (w : Feature p) (hw : ‖w‖ ≤ R) :
      modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n (diagonal d) c σsq)
        (diagonalSource d ν w)) (diagonal d) c (diagonalSource d ν w) g ≤ L := by
    unfold g
    rw [← gaussianRisk_rotate_rule (posSemidef_diagonal_iff.mpr hd) U hU c σsq _ hf]
    exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le _
      (le_iSup_of_le (gaussianLatentLaw_admissible n _ c σsq) le_rfl)))
  by_cases htop : L = ⊤
  · exact le_top.trans_eq htop.symm
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 3/128)]
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨e,he,t,ht,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp he
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3/128), mul_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
    (structuredRateAt_le_of_gaussianRisk hd hn hσ hν hR ht hg hL)

/-- Express a response-linear rule from the known eigenbasis in the observed basis. -/
noncomputable def inKnownBasis (U : Covariance p) (A : Design n p → Matrix (Fin p) (Fin n) ℝ)
    (X : Design n p) := U * A (transformRows Uᵀ X)

theorem measurable_inKnownBasis (U : Covariance p)
    {A : Design n p → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (inKnownBasis U A) :=
  (continuous_const.matrix_mul continuous_id).measurable.comp
    (hA.comp (continuous_transformRows Uᵀ).measurable)

theorem inKnownBasis_risk_le {K : Covariance p} (hK : K.PosSemidef)
    (U : Covariance p) (hU : U * Uᵀ = 1) (c σsq : ℝ≥0) (θ : Feature p)
    {A : Design n p → Matrix (Fin p) (Fin n) ℝ} (hA : Measurable A)
    {μ : Measure (LatentTraining n p)} (hμ : AdmissibleTraining μ (U * K * Uᵀ) c σsq) :
    modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U*K*Uᵀ) c
      (rotateFeature U θ) (linearResponseFit (inKnownBasis U A)) ≤
    modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n K c σsq) θ) K c θ
      (linearResponseFit A) := by
  have hpos : (U*K*Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hK.mul_mul_conjTranspose_same U
  have hm := measurable_inKnownBasis U hA
  refine (hμ.toCeiling.linearResponseRisk_le_gaussian hpos _ hm).trans_eq ?_
  rw [gaussianRisk_rotate_rule hK U hU c σsq θ (measurable_linearResponseFit hm)]
  congr 1
  funext s
  have hx : transformRows Uᵀ (transformRows U s.1) = s.1 :=
    congrArg Prod.fst (undo_rotateTraining U hU s)
  simp only [linearResponseFit, inKnownBasis, rotateTraining, hx, rotateFeature,
    WithLp.ofLp_toLp, mulVec_mulVec, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]

end Papers.arxiv_2612_42617
