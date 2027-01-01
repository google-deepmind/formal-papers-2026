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

public import Papers.arxiv_2612_42617.GaussianDesignKL
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Regularization and whitening of the sample covariance

For a design with independent centered Gaussian rows of covariance Σ, the
regularized deviation has the same law as the centered sample covariance of
independent rows with covariance B. The trace of B is the effective dimension.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Coordinates of the feature rows of a design. -/
def designMatrix (X : Design n p) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of (fun i => (X i).ofLp)

/-- Sample second moment of a centered design, with the manuscript's divisor n. -/
noncomputable def sampleCovariance (X : Design n p) : Covariance p :=
  (n : ℝ)⁻¹ • ((designMatrix X)ᵀ * designMatrix X)

/-- Apply a fixed linear transformation to every feature row. -/
noncomputable def transformRows (A : Covariance p) (X : Design n p) : Design n p :=
  fun i => toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A (X i)

theorem designMatrix_transformRows (A : Covariance p) (X : Design n p) :
    designMatrix (transformRows A X) = designMatrix X * Aᵀ := by
  ext i j
  change (∑ k, A j k * (X i).ofLp k) = ∑ k, (X i).ofLp k * A j k
  simp only [mul_comm]

theorem sampleCovariance_transformRows (A : Covariance p) (X : Design n p) :
    sampleCovariance (transformRows A X) = A * sampleCovariance X * Aᵀ := by
  simp only [sampleCovariance, designMatrix_transformRows, transpose_mul, transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

@[fun_prop]
theorem continuous_sampleCovariance : Continuous (sampleCovariance (n := n) (p := p)) := by
  have h : Continuous (designMatrix (n := n) (p := p)) :=
    continuous_matrix fun i j => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j).continuous.comp
      (continuous_apply i)
  exact (h.matrix_transpose.matrix_mul h).const_smul (n : ℝ)⁻¹

@[fun_prop]
theorem continuous_transformRows (A : Covariance p) : Continuous (transformRows (n := n) A) :=
  continuous_pi fun i => (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A).continuous.comp
    (continuous_apply i)

/-- Transforming each Gaussian row preserves independence and conjugates its covariance. -/
theorem gaussianRows_map_transformRows (n : ℕ) (A : Covariance p) {K : Covariance p}
    (hK : K.PosSemidef) :
    (gaussianRows n K).map (transformRows A) = gaussianRows n (A * K * Aᵀ) := by
  let f := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A
  let : IsProbabilityMeasure ((multivariateGaussian 0 K).map f) := by
    rw [show (multivariateGaussian 0 K).map f = _ from map_centeredGaussian A hK]
    infer_instance
  change (Measure.pi (fun _ : Fin n => multivariateGaussian 0 K)).map (fun x i => f (x i)) = _
  rw [Measure.pi_map_pi (fun _ => f.continuous.measurable.aemeasurable)]
  simp only [f, map_centeredGaussian A hK, gaussianRows]

/-- The population matrix P = Σ + λI. -/
def regularizedPopulation (K : Covariance p) (r : ℝ) : Covariance p := K + r • 1

/-- The inverse square root of the regularized population matrix. -/
noncomputable def regularizedWhitener (K : Covariance p) (r : ℝ) : Covariance p :=
  (CFC.sqrt (regularizedPopulation K r))⁻¹

/-- Population covariance B of the whitened rows. -/
noncomputable def whitenedPopulation (K : Covariance p) (r : ℝ) : Covariance p :=
  regularizedWhitener K r * K * regularizedWhitener K r

/-- The relative covariance error Δ = P⁻¹ᐟ² (S − Σ) P⁻¹ᐟ². -/
noncomputable def regularizedDeviation (K : Covariance p) (r : ℝ) (X : Design n p) :
    Covariance p :=
  regularizedWhitener K r * (sampleCovariance X - K) * regularizedWhitener K r

@[fun_prop]
theorem continuous_regularizedDeviation (K : Covariance p) (r : ℝ) :
    Continuous (regularizedDeviation (n := n) K r) := by
  exact (continuous_const.matrix_mul (continuous_sampleCovariance.sub continuous_const)).matrix_mul
    continuous_const

theorem regularizedWhitener_transpose (K : Covariance p) (r : ℝ) :
    (regularizedWhitener K r)ᵀ = regularizedWhitener K r := by
  rw [regularizedWhitener, transpose_nonsing_inv,
    (CFC.sqrt_nonneg (regularizedPopulation K r)).posSemidef.isHermitian.isSymm.eq]

theorem whitenedPopulation_posSemidef {K : Covariance p} (hK : K.PosSemidef) (r : ℝ) :
    (whitenedPopulation K r).PosSemidef := by
  simpa only [whitenedPopulation, conjTranspose_eq_transpose_of_trivial,
    regularizedWhitener_transpose]
    using hK.mul_mul_conjTranspose_same (regularizedWhitener K r)

/-- Whitening expresses the relative covariance error as an ordinary centered sample covariance. -/
theorem regularizedDeviation_eq_centered (K : Covariance p) (r : ℝ) (X : Design n p) :
    regularizedDeviation K r X =
      sampleCovariance (transformRows (regularizedWhitener K r) X) - whitenedPopulation K r := by
  rw [sampleCovariance_transformRows, regularizedWhitener_transpose]
  simp only [regularizedDeviation, whitenedPopulation, Matrix.mul_sub, Matrix.sub_mul]

theorem gaussianRows_map_whitener (n : ℕ) {K : Covariance p} (hK : K.PosSemidef) (r : ℝ) :
    (gaussianRows n K).map (transformRows (regularizedWhitener K r)) =
      gaussianRows n (whitenedPopulation K r) := by
  rw [gaussianRows_map_transformRows n _ hK, regularizedWhitener_transpose, whitenedPopulation]

/-- Equality of the full matrix laws permits transfer of norm tails and moments. -/
theorem regularizedDeviation_map_gaussianRows (n : ℕ) {K : Covariance p}
    (hK : K.PosSemidef) (r : ℝ) :
    (gaussianRows n K).map (regularizedDeviation K r) =
      (gaussianRows n (whitenedPopulation K r)).map
        (fun X => sampleCovariance X - whitenedPopulation K r) := by
  have hm : Measurable (fun X : Design n p => sampleCovariance X - whitenedPopulation K r) :=
    continuous_sampleCovariance.measurable.sub measurable_const
  rw [← gaussianRows_map_whitener n hK r, Measure.map_map hm
    (continuous_transformRows _).measurable]
  exact congrArg (Measure.map · _) (funext (regularizedDeviation_eq_centered K r))

theorem regularizedPopulation_posDef {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) : (regularizedPopulation K r).PosDef :=
  Matrix.PosDef.posSemidef_add hK ((Matrix.PosDef.one (R := ℝ) (n := Fin p)).smul hr)

/-- The effective dimension is the trace of Σ (Σ + λI)⁻¹. -/
theorem trace_whitenedPopulation {K : Covariance p} {r : ℝ} (hK : K.PosSemidef) (hr : 0 < r) :
    (whitenedPopulation K r).trace = (K * (regularizedPopulation K r)⁻¹).trace := by
  let P := regularizedPopulation K r
  have hs : CFC.sqrt P * CFC.sqrt P = P :=
    CFC.sqrt_mul_sqrt_self P (regularizedPopulation_posDef hK hr).posSemidef.nonneg
  rw [whitenedPopulation, trace_mul_cycle, trace_mul_comm]
  change (K * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹)).trace = (K * P⁻¹).trace
  rw [← Matrix.mul_inv_rev, hs]

private theorem diagonal_mul_regularized_inv (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    {r : ℝ} (hr : 0 < r) :
    diagonal s * (regularizedPopulation (diagonal s) r)⁻¹ =
      diagonal (fun i => s i / (s i + r)) := by
  have hP : regularizedPopulation (diagonal s) r = diagonal (fun i => s i + r) := by
    simp only [regularizedPopulation, ← diagonal_one, ← diagonal_smul, diagonal_add,
      Pi.smul_apply, smul_eq_mul, mul_one]
  have hinv : (diagonal (fun i => s i + r))⁻¹ = diagonal (fun i => (s i + r)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by linarith [hs i])
  simp only [hP, hinv, diagonal_mul_diagonal, div_eq_mul_inv]

/-- In the canonical eigenbasis the effective dimension is the sum of the shrinkage weights.
Choosing sᵢ = c + dᵢ gives the observed-spectrum formula in the paper. -/
theorem trace_whitenedPopulation_diagonal (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    {r : ℝ} (hr : 0 < r) :
    (whitenedPopulation (diagonal s) r).trace = ∑ i, s i / (s i + r) := by
  rw [trace_whitenedPopulation (posSemidef_diagonal_iff.mpr hs) hr,
    diagonal_mul_regularized_inv s hs hr, trace_diagonal]

/-- The effective dimension has the same spectral formula in any population eigenbasis. -/
theorem trace_whitenedPopulation_eigenvalues {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) :
    (whitenedPopulation K r).trace =
      ∑ i, hK.isHermitian.eigenvalues i / (hK.isHermitian.eigenvalues i + r) := by
  let s := hK.isHermitian.eigenvalues
  let U := hK.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Covariance p) U
  have hdiag : K = φ (diagonal s) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hK.isHermitian.spectral_theorem
  have hP : regularizedPopulation K r = φ (regularizedPopulation (diagonal s) r) := by
    simp only [regularizedPopulation, map_add, map_smul, map_one, ← hdiag]
  have hinv : (regularizedPopulation K r)⁻¹ = φ ((regularizedPopulation (diagonal s) r)⁻¹) := by
    have hu := (regularizedPopulation_posDef (posSemidef_diagonal_iff.mpr
      hK.eigenvalues_nonneg) hr).isUnit
    rw [hP, Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      hu.map_ringInverse φ]
  change (whitenedPopulation K r).trace = ∑ i, s i / (s i + r)
  rw [trace_whitenedPopulation hK hr, hinv, hdiag, ← map_mul,
    diagonal_mul_regularized_inv s hK.eigenvalues_nonneg hr]
  rw [show φ = Unitary.conjStarAlgAut ℝ (Covariance p) U from rfl,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]

theorem regularizedWhitener_conjugate {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) :
    regularizedWhitener K r * regularizedPopulation K r * regularizedWhitener K r = 1 := by
  let P := regularizedPopulation K r
  let T := CFC.sqrt P
  have hP := regularizedPopulation_posDef hK hr
  have hs : T * T = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp
    (isUnit_of_mul_isUnit_left (hs ▸ hP.isUnit : IsUnit (T * T)))
  change T⁻¹ * P * T⁻¹ = 1
  rw [← hs, ← Matrix.mul_assoc T⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hdet]

theorem whitenedPopulation_le_one {K : Covariance p} {r : ℝ} (hK : K.PosSemidef) (hr : 0 < r) :
    whitenedPopulation K r ≤ 1 := by
  rw [Matrix.le_iff, ← regularizedWhitener_conjugate hK hr, whitenedPopulation,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have h : (regularizedPopulation K r - K).PosSemidef := by
    simp only [regularizedPopulation, add_sub_cancel_left]
    exact (Matrix.PosSemidef.one : (1 : Covariance p).PosSemidef).smul hr.le
  simpa only [conjTranspose_eq_transpose_of_trivial, regularizedWhitener_transpose]
    using h.mul_mul_conjTranspose_same (regularizedWhitener K r)

theorem whitenedPopulation_norm_le_one {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) : ‖whitenedPopulation K r‖ ≤ 1 := by
  let B := whitenedPopulation K r
  have hB := (whitenedPopulation_posSemidef hK r).isHermitian.isSelfAdjoint
  have h₀ : algebraMap ℝ (Covariance p) 0 ≤ B := by
    simpa only [map_zero] using (whitenedPopulation_posSemidef hK r).nonneg
  have h₁ : B ≤ algebraMap ℝ (Covariance p) 1 := by
    simpa only [map_one] using whitenedPopulation_le_one hK hr
  change ‖B‖ ≤ 1
  rw [← cfc_id ℝ B hB]
  refine norm_cfc_le zero_le_one fun x hx => ?_
  rw [id_eq, Real.norm_of_nonneg ((algebraMap_le_iff_le_spectrum hB).mp h₀ x hx)]
  exact (le_algebraMap_iff_spectrum_le hB).mp h₁ x hx

theorem sampleCovariance_posSemidef (X : Design n p) : (sampleCovariance X).PosSemidef := by
  simpa only [sampleCovariance, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self (designMatrix X)).smul (show 0 ≤ (n : ℝ)⁻¹ by positivity)

theorem regularizedDeviation_isHermitian (X : Design n p) {K : Covariance p}
    (hK : K.PosSemidef) (r : ℝ) : (regularizedDeviation K r X).IsHermitian := by
  simpa only [regularizedDeviation, conjTranspose_eq_transpose_of_trivial,
    regularizedWhitener_transpose]
    using isHermitian_mul_mul_conjTranspose (regularizedWhitener K r)
      ((sampleCovariance_posSemidef X).isHermitian.sub hK.isHermitian)

/-- Conjugation by the population square root recovers the unnormalized covariance gap. -/
theorem sqrt_mul_regularizedDeviation (X : Design n p) {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) :
    CFC.sqrt (regularizedPopulation K r) * regularizedDeviation K r X *
      CFC.sqrt (regularizedPopulation K r) = sampleCovariance X - K := by
  let P := regularizedPopulation K r
  let T := CFC.sqrt P
  have hP := regularizedPopulation_posDef hK hr
  have hs : T * T = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp
    (isUnit_of_mul_isUnit_left (hs ▸ hP.isUnit : IsUnit (T * T)))
  change T * (T⁻¹ * (sampleCovariance X - K) * T⁻¹) * T = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- On the good event of the paper, the regularized sample and population matrices are comparable
in Loewner order. -/
theorem regularizedSample_sandwich_half (X : Design n p) {K : Covariance p} {r : ℝ}
    (hK : K.PosSemidef) (hr : 0 < r) (h : ‖regularizedDeviation K r X‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) • regularizedPopulation K r ≤ regularizedPopulation (sampleCovariance X) r ∧
      regularizedPopulation (sampleCovariance X) r ≤ (3 / 2 : ℝ) • regularizedPopulation K r := by
  let P := regularizedPopulation K r
  let T := CFC.sqrt P
  let E := regularizedDeviation K r X
  have hE : IsSelfAdjoint E := (regularizedDeviation_isHermitian X hK r).isSelfAdjoint
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ E) : |x| ≤ 1 / 2 :=
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le E hx hE).trans h
  have hlow : algebraMap ℝ (Covariance p) (-(1 / 2 : ℝ)) ≤ E :=
    (algebraMap_le_iff_le_spectrum hE).2 fun x hx => (abs_le.mp (hspec x hx)).1
  have hupp : E ≤ algebraMap ℝ (Covariance p) (1 / 2 : ℝ) :=
    (le_algebraMap_iff_spectrum_le hE).2 fun x hx => (abs_le.mp (hspec x hx)).2
  have hT : star T = T := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have hTT : T * T = P := CFC.sqrt_mul_sqrt_self P
    (regularizedPopulation_posDef hK hr).posSemidef.nonneg
  have hTE : T * E * T = sampleCovariance X - K := sqrt_mul_regularizedDeviation X hK hr
  have hl := star_left_conjugate_le_conjugate hlow T
  have hu := star_left_conjugate_le_conjugate hupp T
  simp only [hT, hTE, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hTT] at hl hu
  have hQ : regularizedPopulation (sampleCovariance X) r = (sampleCovariance X - K) + P := by
    dsimp [regularizedPopulation, P]
    abel
  rw [hQ]
  have hleft : (1 / 2 : ℝ) • P = (-(1 / 2 : ℝ)) • P + P := by
    nth_rewrite 3 [← one_smul ℝ P]
    rw [← add_smul]
    norm_num
  have hright : (3 / 2 : ℝ) • P = (1 / 2 : ℝ) • P + P := by
    nth_rewrite 3 [← one_smul ℝ P]
    rw [← add_smul]
    norm_num
  exact ⟨hleft ▸ add_le_add_left hl P, hright ▸ add_le_add_left hu P⟩

end Papers.arxiv_2612_42617
