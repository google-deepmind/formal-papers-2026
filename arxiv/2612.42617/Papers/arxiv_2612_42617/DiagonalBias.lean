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

public import Papers.arxiv_2612_42617.GoodEventBias
public import Papers.arxiv_2612_42617.EffectiveDimension

/-! # Population bias and localization in the covariance eigenbasis -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

private theorem regularized_diagonal (s : Fin p → ℝ) (r : ℝ) :
    regularizedPopulation (diagonal s) r = diagonal (fun i => s i + r) := by
  simp only [regularizedPopulation, ← diagonal_one, ← diagonal_smul, diagonal_add,
    Pi.smul_apply, smul_eq_mul, mul_one]

private theorem diagonal_inv_of_pos (s : Fin p → ℝ) (hs : ∀ i, 0 < s i) :
    (diagonal s)⁻¹ = diagonal (fun i => (s i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  exact funext fun i => mul_inv_cancel₀ (hs i).ne'

private theorem diagonal_sqrt_of_nonneg (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i) :
    CFC.sqrt (diagonal s) = diagonal (fun i => Real.sqrt (s i)) := by
  rw [CFC.sqrt_eq_iff _ _ (posSemidef_diagonal_iff.mpr hs).nonneg
    (posSemidef_diagonal_iff.mpr (fun i => Real.sqrt_nonneg (s i))).nonneg,
    diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => by simp [Real.mul_self_sqrt (hs i)])

/-- The eigenvalues of the whitened population covariance are its scalar shrinkage factors. -/
theorem whitenedPopulation_diagonal_eq (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    {r : ℝ} (hr : 0 < r) :
    whitenedPopulation (diagonal s) r = diagonal (fun i => s i / (s i + r)) := by
  have hp (i : Fin p) : 0 < s i + r := add_pos_of_nonneg_of_pos (hs i) hr
  rw [whitenedPopulation, regularizedWhitener, regularized_diagonal,
    diagonal_sqrt_of_nonneg _ (fun i => (hp i).le),
    diagonal_inv_of_pos _ (fun i => Real.sqrt_pos.2 (hp i)),
      diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm _ (s i), mul_assoc, ← mul_inv, Real.mul_self_sqrt (hp i).le, div_eq_mul_inv]

private theorem rotated_diagonal_apply (s : Fin p → ℝ) (v : Feature p) (i : Fin p) :
    rotateFeature (diagonal s) v i = s i * v i := by
  simp only [rotateFeature, WithLp.ofLp_toLp, mulVec_diagonal]

private theorem quadraticLoss_diagonal_sum (s : Fin p → ℝ) (v : Feature p) :
    quadraticLoss (diagonal s) v = ∑ i, s i * (v i)^2 := by
  simp only [quadraticLoss, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem diagonal_scaling_power (s : Fin p → ℝ) (q : ℕ) {r : ℝ} (hs : ∀ i, 0 < s i + r) :
    (r • (regularizedPopulation (diagonal s) r)⁻¹)^q = diagonal (fun i => (r / (s i + r))^q) := by
  simp only [regularized_diagonal, diagonal_inv_of_pos _ hs, ← diagonal_smul, diagonal_pow,
    div_eq_mul_inv]
  rfl

/-- The deterministic population term in the resolvent expansion, in the observed eigenbasis. -/
theorem diagonalPopulationBias_eq_sum (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (q : ℕ) (β : Feature p) :
    let K := observedCovariance (diagonal d) c
    let P := regularizedPopulation K r
    let L := r • P⁻¹
    let z := rotateFeature (CFC.sqrt P) β
    quadraticLoss (whitenedPopulation K r) (rotateFeature (L^q) z) =
      ∑ i, (d i + c) * (β i)^2 * ((r / (d i + c + r))^q)^2 := by
  let s (i : Fin p) := d i + c
  have hs (i : Fin p) : 0 ≤ s i := add_nonneg (hd i) c.val_nonneg
  have hp (i : Fin p) : 0 < s i + r := add_pos_of_nonneg_of_pos (hs i) hr
  have hK : observedCovariance (diagonal d) c = diagonal s := by
    simpa only [s, add_comm] using observedCovariance_diagonal d c
  dsimp only
  rw [hK, whitenedPopulation_diagonal_eq s hs hr, diagonal_scaling_power s q hp,
    regularized_diagonal, diagonal_sqrt_of_nonneg _ (fun i =>
      (hp i).le), quadraticLoss_diagonal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rotated_diagonal_apply, mul_pow, Real.sq_sqrt (hp i).le]
  change s i / (s i + r) * (((r / (s i + r)) ^ q) ^ 2 * ((s i + r) * β i ^ 2)) = _
  dsimp only [s] at *
  field_simp [ne_of_gt (hp i)]

/-- The localized vector retained in all the random remainder terms, including null coordinates. -/
theorem diagonalLocalizedBias_eq_sum (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (β : Feature p) :
    let K := observedCovariance (diagonal d) c
    let P := regularizedPopulation K r
    let L := r • P⁻¹
    let z := rotateFeature (CFC.sqrt P) β
    ‖rotateFeature L z‖^2 = ∑ i, r^2 * (β i)^2 / (d i + c + r) := by
  let s (i : Fin p) := d i + c
  have hp (i : Fin p) : 0 < s i + r := add_pos_of_nonneg_of_pos (add_nonneg (hd i) c.val_nonneg) hr
  have hK : observedCovariance (diagonal d) c = diagonal s := by
    simpa only [s, add_comm] using observedCovariance_diagonal d c
  dsimp only
  rw [hK, ← pow_one (r • (regularizedPopulation (diagonal s) r)⁻¹), diagonal_scaling_power s 1 hp,
    regularized_diagonal, diagonal_sqrt_of_nonneg _ (fun i =>
      (hp i).le), EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rotated_diagonal_apply, pow_one, mul_pow, Real.sq_sqrt (hp i).le]
  change (r / (s i + r))^2 * ((s i + r) * β i ^ 2) = r^2 * (β i)^2 / (s i + r)
  field_simp [ne_of_gt (hp i)]

/-- The inverse comparison at the cutoff is used only with positive measurement variance. -/
theorem diagonalCutoffPenalty_eq_sum (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c : ℝ≥0}
    (hc : 0 < c) (β : Feature p) :
    (c : ℝ)^2 * quadraticLoss (observedCovariance (diagonal d) c)⁻¹ β =
      ∑ i, (c : ℝ)^2 * (β i)^2 / (d i + c) := by
  rw [observedCovariance_diagonal, diagonal_inv_of_pos _ (fun i => add_pos_of_pos_of_nonneg
    (show 0 < (c : ℝ) from hc) (hd i)), quadraticLoss_diagonal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (d i) (c : ℝ), div_eq_mul_inv]
  ring

/-- The projected representative agrees with the latent coefficient on the support of the
clean covariance and vanishes on its null space. -/
theorem noiselessCoefficient_diagonal_apply (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) (i : Fin p) :
    noiselessCoefficient (diagonal d) θ i = if d i = 0 then 0 else θ i := by
  by_cases hz : d i = 0
  · rw [ite_eq_left hz]
    have hmem := (Matrix.toEuclideanLin (diagonal d)).range.starProjection_apply_mem θ
    obtain ⟨x, hx⟩ := hmem
    have he := congrArg (fun y : Feature p => y i) hx
    change ((diagonal d) *ᵥ x.ofLp) i = noiselessCoefficient (diagonal d) θ i at he
    simpa [mulVec_diagonal, hz] using he.symm
  · rw [ite_eq_right hz]
    have he := congrFun (mulVec_sub_noiselessCoefficient (posSemidef_diagonal_iff.mpr hd) θ) i
    rw [mulVec_diagonal] at he
    change d i * (θ i - noiselessCoefficient (diagonal d) θ i) = 0 at he
    exact (sub_eq_zero.mp (mul_eq_zero.mp he |>.resolve_left hz)).symm

private theorem source_multiplier {x ν : ℝ} (hx : 0 ≤ x) (hν : 1 ≤ ν) :
    x * x ^ ((ν - 1) / 2) = x ^ ((ν + 1) / 2) := by
  rcases eq_or_lt_of_le hx with hz | hp
  · have he : (ν+1)/2 ≠ 0 := by linarith
    simp [← hz, Real.zero_rpow he]
  · rw [mul_comm, ← Real.rpow_add_one hp.ne']
    congr 1
    ring

/-- Coordinate attenuation of an arbitrary latent source witness for positive measurement noise. -/
theorem predictiveCoefficient_diagonalSource_apply (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {ν : ℝ} (hν : 1 ≤ ν) (w : Feature p) {c : ℝ≥0} (hc : 0 < c) (i : Fin p) :
    predictiveCoefficient (diagonal d) c (diagonalSource d ν w) i =
      d i ^ ((ν+1)/2) * w i / (d i + c) := by
  simp only [predictiveCoefficient, observedCovariance_diagonal, diagonal_inv_of_pos _ (fun j =>
    add_pos_of_pos_of_nonneg (show 0 < (c : ℝ) from hc) (hd j)), diagonal_mul_diagonal,
    mulVec_diagonal, diagonalSource, WithLp.ofLp_toLp]
  rw [← source_multiplier (hd i) hν, add_comm (d i) (c : ℝ)]
  ring

/-- The single attenuation formula remains valid at zero measurement variance for the
minimum-norm predictor, including zero eigenvalues and smoothness one. -/
theorem observedCoefficient_diagonalSource_apply (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {ν : ℝ} (hν : 1 ≤ ν) (w : Feature p) (c : ℝ≥0) (i : Fin p) :
    (if c = 0 then noiselessCoefficient (diagonal d) (diagonalSource d ν w)
      else predictiveCoefficient (diagonal d) c (diagonalSource d ν w)) i =
      d i ^ ((ν+1)/2) * w i / (d i + c) := by
  by_cases hc : c = 0
  · subst c
    rw [ite_eq_left (rfl : (0 : ℝ≥0) = 0), noiselessCoefficient_diagonal_apply d hd]
    simp only [NNReal.coe_zero, add_zero]
    split_ifs with hz
    · simp [hz]
    · rw [← source_multiplier (hd i) hν]
      change d i ^ ((ν-1)/2) * w i = _
      field_simp
  · rw [ite_eq_right hc]
    exact predictiveCoefficient_diagonalSource_apply d hd hν w (pos_iff_ne_zero.mpr hc) i

/-- At the noiseless endpoint one can use the minimum-norm representative throughout
the exact spectral risk formula, including inside the conditional bias. -/
theorem noiselessSpectralLearningRisk_projected {n : ℕ} {μ : Measure (LatentTraining n p)}
    {D : Covariance p} {σ₀sq : ℝ≥0} (hD : D.PosSemidef) (hadm : AdmissibleTraining μ D 0 σ₀sq)
    (θ : Feature p) {f : ℝ → ℝ} (hf : Measurable f) :
    modelLearningRisk (observedTrainingLaw μ θ) D 0 θ (spectralEstimator f) =
      ∫⁻ X, ENNReal.ofReal (spectralRiskAtDesign f D (noiselessCoefficient D θ) σ₀sq X)
        ∂gaussianRows n D := by
  let β := noiselessCoefficient D θ
  have hlaw : observedTrainingLaw μ β = observedTrainingLaw μ θ := by
    apply Measure.map_congr
    filter_upwards [trainingCovariates_eq_clean_noiseless hadm.design,
      fittedResponse_noiselessCoefficient hD hadm.design θ] with s hx hfit
    rw [hx] at hfit
    refine Prod.ext ?_ ?_
    · rfl
    apply funext
    intro i
    exact congrArg (· + s.2 i) (congrFun hfit i)
  rw [← noiselessSpectralLearningRisk hD hadm β hf, hlaw, modelLearningRisk_zero _ hD θ]
  simp [modelLearningRisk, β]

end Papers.arxiv_2612_42617
