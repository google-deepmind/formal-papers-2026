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
public import Papers.arxiv_2612_42617.SourceBiasBounds

/-! # Orthogonal invariance of spectral bias and variance -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Every real spectral multiplier commutes with orthogonal conjugation in finite dimension,
including a hard cutoff at a repeated eigenvalue. -/
theorem cfc_orthogonal_conjugation (U : Covariance p) (hU : U * Uᵀ = 1)
    {S : Covariance p} (hS : S.IsHermitian) (g : ℝ → ℝ) :
    cfc g (U*S*Uᵀ) = U*cfc g S*Uᵀ := by
  let V : unitary (Covariance p) := ⟨U, by
    change star U*U = 1 ∧ U*star U = 1
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using And.intro (mul_eq_one_comm.mp hU) hU⟩
  let φ := Unitary.conjStarAlgAut ℝ (Covariance p) V
  have hφ (A : Covariance p) : φ A = U*A*Uᵀ := by
    simp only [φ, V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hcont : Continuous φ := by
    change Continuous (fun A : Covariance p => φ A)
    simp_rw [hφ]
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hself : IsSelfAdjoint (φ S) := hS.isSelfAdjoint.map φ
  simpa only [hφ] using (StarAlgHomClass.map_cfc φ g S (continuousOn_matrixSpectrum _ _)
    hcont hS.isSelfAdjoint hself).symm

/-- The realized spectral bias vector rotates with the design and target. -/
theorem spectralBias_rotate (U : Covariance p) (hU : U * Uᵀ = 1) (f : ℝ → ℝ)
    (β : Feature p) (X : Design n p) :
    spectralBias f (rotateFeature U β) (transformRows U X) =
      rotateFeature U (spectralBias f β X) := by
  have hT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  simp only [spectralBias, rotateFeature, WithLp.ofLp_toLp, sampleCovariance_transformRows,
    cfc_orthogonal_conjugation U hU (sampleCovariance_posSemidef X).isHermitian, mulVec_mulVec]
  congr 2
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hT]

/-- Orthogonal invariance of the population quadratic prediction loss. -/
theorem quadraticLoss_orthogonal (U : Covariance p) (hU : U * Uᵀ = 1)
    (K : Covariance p) (v : Feature p) :
    quadraticLoss (U*K*Uᵀ) (rotateFeature U v) = quadraticLoss K v := by
  have hT : Uᵀ*U = 1 := mul_eq_one_comm.mp hU
  simp only [quadraticLoss, rotateFeature, WithLp.ofLp_toLp, mulVec_mulVec,
    hT, dotProduct_mulVec, vecMul_mulVec, ← Matrix.mul_assoc, one_mul]
  rw [Matrix.mul_assoc, hT, Matrix.mul_one]

/-- The spectral trace for an orthogonally transformed design, for any multiplier g. -/
theorem spectralTrace_rotate (U : Covariance p) (hU : U * Uᵀ = 1)
    (K : Covariance p) (g : ℝ → ℝ) (X : Design n p) :
    ((U*K*Uᵀ)*cfc g (sampleCovariance (transformRows U X))).trace =
      (K * cfc g (sampleCovariance X)).trace := by
  have hT : Uᵀ*U = 1 := mul_eq_one_comm.mp hU
  rw [sampleCovariance_transformRows, cfc_orthogonal_conjugation U hU
    (sampleCovariance_posSemidef X).isHermitian]
  have hh (A : Covariance p) : (U*K*Uᵀ)*(U*A*Uᵀ) = U*(K*A)*Uᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U*K) Uᵀ U, hT, Matrix.mul_one]
  rw [hh, trace_mul_cycle, ← Matrix.mul_assoc, hT, one_mul]

private theorem measurable_spectralBiasLoss (K : Covariance p) (β : Feature p)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun X : Design n p => quadraticLoss K (spectralBias f β X)) := by
  have hm : Measurable (spectralBias (n := n) f β) := by
    change Measurable (fun X : Design n p => spectralBias f β X)
    simp_rw [← linearResponseBias_spectralWeights]
    exact measurable_linearResponseBias (measurable_spectralWeights hf) β
  unfold quadraticLoss dotProduct Matrix.mulVec dotProduct
  fun_prop

private theorem measurable_spectralTrace (K : Covariance p) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun X : Design n p => (K * cfc g (sampleCovariance X)).trace) := by
  have hm := measurable_matrixSpectralFilter (p :=
    p) (continuous_sampleCovariance (n := n)).measurable
    (fun X => (sampleCovariance_posSemidef X).isHermitian) hg
  change Measurable ((fun A : Covariance p => (K*A).trace) ∘ (fun X :
    Design n p => cfc g (sampleCovariance X)))
  exact ((continuous_const.matrix_mul continuous_id).matrix_trace.measurable).comp hm

/-- The expected squared prediction bias depends only on the jointly rotated covariance
and coefficient, for any measurable spectral filter and even for infinite risk. -/
theorem gaussian_spectralBias_rotate (U : Covariance p) (hU : U * Uᵀ = 1)
    {K : Covariance p} (hK : K.PosSemidef) (β : Feature p) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ X, ENNReal.ofReal (quadraticLoss (U*K*Uᵀ) (spectralBias f (rotateFeature U β) X))
        ∂gaussianRows n (U*K*Uᵀ)) =
      ∫⁻ X, ENNReal.ofReal (quadraticLoss K (spectralBias f β X)) ∂gaussianRows n K := by
  rw [← gaussianRows_map_transformRows n U hK,
    lintegral_map (measurable_spectralBiasLoss _ _ hf).ennreal_ofReal
      (continuous_transformRows U).measurable]
  simp only [spectralBias_rotate U hU, quadraticLoss_orthogonal U hU]

/-- Expected spectral variance trace is invariant under orthogonal change of coordinates.
Taking g(t) = t f(t)^2 and weight v/n gives the conditional variance in the paper. -/
theorem gaussian_spectralTrace_rotate (U : Covariance p) (hU : U * Uᵀ = 1)
    {K : Covariance p} (hK : K.PosSemidef) {g : ℝ → ℝ} (hg : Measurable g) (a : ℝ) :
    (∫⁻ X, ENNReal.ofReal (a * ((U*K*Uᵀ) * cfc g (sampleCovariance X)).trace)
        ∂gaussianRows n (U*K*Uᵀ)) =
      ∫⁻ X, ENNReal.ofReal (a * (K * cfc g (sampleCovariance X)).trace) ∂gaussianRows n K := by
  have hm : Measurable (fun X : Design n p => ENNReal.ofReal
      (a * ((U*K*Uᵀ) * cfc g (sampleCovariance X)).trace)) :=
    (measurable_const.mul (measurable_spectralTrace _ hg)).ennreal_ofReal
  rw [← gaussianRows_map_transformRows n U hK, lintegral_map hm
    (continuous_transformRows U).measurable]
  simp only [spectralTrace_rotate U hU]

/-- Joint expected spectral risk is invariant under rotations of the population and signal. -/
theorem gaussian_spectralRisk_rotate (U : Covariance p) (hU : U * Uᵀ = 1)
    {K : Covariance p} (hK : K.PosSemidef) (β : Feature p) {f : ℝ → ℝ} (hf : Measurable f) (v : ℝ) :
    (∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f (U*K*Uᵀ) (rotateFeature U β) v X)
        ∂gaussianRows n (U*K*Uᵀ)) =
      ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f K β v X) ∂gaussianRows n K := by
  have hg : Measurable (fun t : ℝ => t * f t^2) := measurable_id.mul (hf.pow_const 2)
  have hm : Measurable (fun X : Design n p => ENNReal.ofReal
      (spectralRiskAtDesign f (U*K*Uᵀ) (rotateFeature U β) v X)) :=
    ((measurable_spectralBiasLoss _ _ hf).add
      (measurable_const.mul (measurable_spectralTrace _ hg))).ennreal_ofReal
  rw [← gaussianRows_map_transformRows n U hK, lintegral_map hm
    (continuous_transformRows U).measurable]
  simp only [spectralRiskAtDesign, spectralBias_rotate U hU, quadraticLoss_orthogonal U hU,
    spectralTrace_rotate U hU]

/-- Rotation of the clean covariance commutes with adding the isotropic measurement covariance. -/
theorem observedCovariance_orthogonal (U : Covariance p) (hU : U * Uᵀ = 1)
    (D : Covariance p) (c : ℝ≥0) :
    observedCovariance (U*D*Uᵀ) c = U * observedCovariance D c * Uᵀ := by
  simp only [observedCovariance, isotropicCovariance, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

/-- The latent measurement contribution to the observed residual variance is rotation invariant. -/
theorem measurementLoss_orthogonal (U : Covariance p) (hU : U * Uᵀ = 1)
    (D : Covariance p) (c : ℝ≥0) (θ : Feature p) :
    measurementLoss (U*D*Uᵀ) c (rotateFeature U θ) = measurementLoss D c θ := by
  have hT : Uᵀ*U = 1 := mul_eq_one_comm.mp hU
  let K := observedCovariance D c
  have hi : (U*K*Uᵀ)⁻¹ = U*K⁻¹*Uᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU,
      Matrix.inv_eq_right_inv hU, Matrix.mul_assoc]
  have hp : (U*D*Uᵀ)*(U*K⁻¹*Uᵀ) = U*(D*K⁻¹)*Uᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U*D) Uᵀ U, hT, Matrix.mul_one]
  rw [measurementLoss, measurementLoss, observedCovariance_orthogonal U hU, hi, hp,
    quadraticLoss_orthogonal U hU]

/-- Reduce an actual admissible latent experiment in any orientation to the diagonal
Gaussian design integrand. The response law only needs the stipulated conditional moments.
The right side uses the latent coefficient on the noiseless endpoint. -/
theorem orientedSource_spectralLearningRisk {μ : Measure (LatentTraining n p)}
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1) (ν : ℝ)
    (w : Feature p) (c σsq : ℝ≥0) (hadm : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ → ℝ} (hf : Measurable f) :
    let D := diagonal d
    let θ := diagonalSource d ν w
    let K := observedCovariance D c
    let v := if c = 0 then (σsq:ℝ) else σsq + measurementLoss D c θ
    modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ)) (U*D*Uᵀ) c
      (rotateFeature U θ) (spectralEstimator f) =
        ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f K (sourceObserved d c ν w) v X)
            ∂gaussianRows n K := by
  intro D θ K v
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr hd
  have hrot : (U*D*Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U
  by_cases hzero : c = 0
  · subst c
    have hK : K = D := by simp [K, observedCovariance, isotropicCovariance]
    have hv : v = σsq := by simp [v]
    rw [noiselessSpectralLearningRisk hrot hadm _ hf, gaussian_spectralRisk_rotate U hU hD θ hf,
      hK, hv, NNReal.coe_zero, sourceObserved_zero]
  · have hc := pos_iff_ne_zero.mpr hzero
    have hv : v = σsq + measurementLoss D c θ := by simp [v, hzero]
    have hvrot : (σsq : ℝ) + measurementLoss (U*D*Uᵀ) c (rotateFeature U θ) = v := by
      rw [hv, measurementLoss_orthogonal U hU]
    rw [modelLearningRisk_of_pos _ _ hc, spectralLearningRisk hrot hc hadm _ hf,
      observedCovariance_orthogonal U hU, predictiveCoefficient_rotate D U c θ hU, hvrot,
      gaussian_spectralRisk_rotate U hU (observedCovariance_posSemidef_of_nonneg hD c) _ hf,
      sourceObserved_eq_predictive d hd hc]

end Papers.arxiv_2612_42617
