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

public import Papers.arxiv_2612_42617.BulkWindowMass
public import Papers.arxiv_2612_42617.SpectralBiasRotation

/-! # Expected spectral window projections under diagonal Gaussian designs -/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- Rescaling a symmetric matrix rescales the argument of every spectral multiplier. -/
theorem cfc_smul_covariance {S : Covariance p} (hS : S.IsHermitian) (a : ℝ) (g : ℝ → ℝ) :
    cfc g (a • S) = cfc (fun t => g (a * t)) S :=
  (cfc_comp_const_mul a g S ((S.finite_real_spectrum.image (a * ·)).continuousOn _)
    hS.isSelfAdjoint).symm


/-- A coordinate reflection reverses an off-diagonal spectral entry and preserves
a diagonal Gaussian design law. Its expected value therefore vanishes. -/
theorem integral_cfc_offDiagonal_gaussianRows (n : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {g : ℝ → ℝ} (hg : Measurable g) {i j : Fin p} (hij : i ≠ j) :
    (∫ X, (cfc g (sampleCovariance X)) i j ∂gaussianRows n (diagonal d)) = 0 := by
  let e (k : Fin p) : ℝ := if k = i then -1 else 1
  let U : Covariance p := diagonal e
  have hU : U * Uᵀ = 1 := by
    rw [show Uᵀ = diagonal e from diagonal_transpose _, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [e, hk]
  have hK : U * diagonal d * Uᵀ = diagonal d := by
    simp only [U, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [e, hk]
  let μ := gaussianRows n (diagonal d)
  let z (X : Design n p) := (cfc g (sampleCovariance X)) i j
  have hμ : μ.map (transformRows U) = μ := by
    rw [gaussianRows_map_transformRows n U (posSemidef_diagonal_iff.mpr hd), hK]
  have hz : Measurable z :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_matrixSpectralFilter continuous_sampleCovariance.measurable
        (fun X => (sampleCovariance_posSemidef X).isHermitian) hg))
  have hflip (X : Design n p) : z (transformRows U X) = -z X := by
    dsimp only [z]
    rw [sampleCovariance_transformRows,
      cfc_orthogonal_conjugation U hU (sampleCovariance_posSemidef X).isHermitian]
    simp [U, diagonal_transpose, mul_diagonal, diagonal_mul, e, hij.symm]
  have hmean : (∫ X, z (transformRows U X) ∂μ) = ∫ X, z X ∂μ := by
    rw [← integral_map (continuous_transformRows U).measurable.aemeasurable
      hz.aestronglyMeasurable, hμ]
  simp_rw [hflip] at hmean
  rw [integral_neg] at hmean
  change (∫ X, z X ∂μ) = 0
  linarith

/-- The spectral projector has operator norm at most one, including for an empty window. -/
theorem norm_windowProjection_le_one (S : Covariance p) (J : Set ℝ) :
    ‖cfc (J.indicator (fun _ => (1 : ℝ))) S‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  by_cases ht : t ∈ J <;> simp [ht]

/-- Boundedness of the projector gives a matrix-valued integrable random variable
under every finite design law. -/
theorem integrable_windowProjection (μ : Measure (Design n p)) [IsFiniteMeasure μ]
    (a : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Integrable (fun X => cfc (J.indicator (fun _ => (1 : ℝ))) (a • sampleCovariance X)) μ := by
  have hm : Measurable (fun X : Design n p =>
      cfc (J.indicator (fun _ => (1 : ℝ))) (a • sampleCovariance X)) := by
    simp_rw [cfc_smul_covariance (sampleCovariance_posSemidef _).isHermitian]
    exact measurable_matrixSpectralFilter continuous_sampleCovariance.measurable
      (fun X => (sampleCovariance_posSemidef X).isHermitian)
      ((measurable_const.indicator hJ).comp (measurable_const.mul measurable_id))
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun X => norm_windowProjection_le_one _ _)

/-- Evaluation of a quadratic form at a fixed vector is linear in the matrix. -/
private noncomputable def windowQuadraticForm (β : Feature p) : Covariance p →L[ℝ] ℝ :=
  (show Covariance p →ₗ[ℝ] ℝ from
    { toFun := fun A => quadraticLoss A β
      map_add' := fun A B => by simp [quadraticLoss, add_mulVec, dotProduct_add]
      map_smul' := fun c A => by simp [quadraticLoss, smul_mulVec,
        dotProduct_smul] }).toContinuousLinearMap

/-- The window-projected signal energy is integrable. -/
theorem integrable_quadraticLoss_windowProjection (n : ℕ) (d : Fin p → ℝ) (_hd : ∀ i, 0 ≤ d i)
    (a : ℝ) (β : Feature p) {J : Set ℝ} (hJ : MeasurableSet J) :
    Integrable (fun X => quadraticLoss (cfc (J.indicator (fun _ => (1 : ℝ)))
      (a • sampleCovariance X)) β) (gaussianRows n (diagonal d)) :=
  (windowQuadraticForm β).integrable_comp (integrable_windowProjection _ a hJ)

/-- The expected energy of a deterministic signal in a sample spectral window
is the sum of its squared coordinates times the expected coordinate masses. -/
theorem integral_quadraticLoss_windowProjection (n : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (a : ℝ) (β : Feature p) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ X, quadraticLoss (cfc (J.indicator (fun _ => (1 : ℝ))) (a • sampleCovariance X)) β
      ∂gaussianRows n (diagonal d)) =
      ∑ i, (β i)^2 * ∫ X, coordinateWindowMass (a • sampleCovariance X) i J
        ∂gaussianRows n (diagonal d) := by
  let μ := gaussianRows n (diagonal d)
  let P (X : Design n p) := cfc (J.indicator (fun _ => (1 : ℝ))) (a • sampleCovariance X)
  have hP : Integrable P μ := integrable_windowProjection μ a hJ
  let m (i : Fin p) := ∫ X, coordinateWindowMass (a • sampleCovariance X) i J ∂μ
  have hentry (i j : Fin p) : (∫ X, P X ∂μ) i j = ∫ X, P X i j ∂μ := by
    let L : Covariance p →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (L.toContinuousLinearMap.integral_comp_comm hP).symm
  have hdiag : (∫ X, P X ∂μ) = diagonal m := by
    ext i j
    rw [hentry]
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      rfl
    · rw [diagonal_apply_ne _ hij]
      dsimp only [P]
      simp_rw [cfc_smul_covariance (sampleCovariance_posSemidef _).isHermitian]
      exact integral_cfc_offDiagonal_gaussianRows n d hd
        ((measurable_const.indicator hJ).comp (measurable_const.mul measurable_id)) hij
  change (∫ X, windowQuadraticForm β (P X) ∂μ) = ∑ i, (β i)^2 * m i
  rw [(windowQuadraticForm β).integral_comp_comm hP, hdiag]
  change quadraticLoss (diagonal m) β = _
  simp only [quadraticLoss, mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Papers.arxiv_2612_42617
