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

public import Papers.arxiv_2612_42617.RotationKL

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module

/-!
# The response KL and joint KL for the lower-bound rotations
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Apply a matrix to the coordinate vector of a feature or coefficient. -/
def rotateFeature (U : Covariance p) (b : Feature p) : Feature p :=
  WithLp.toLp 2 (U *ᵥ b.ofLp)

/-- Transposing the plane rotation reverses its angle. -/
theorem planeRotation_transpose (k : Fin p) (v : Fin p → ℝ) (t : ℝ) :
    (planeRotation k v t)ᵀ = planeRotation k v (-t) := by
  simp only [planeRotation, transpose_add, transpose_one, transpose_smul, transpose_sub,
    transpose_vecMulVec, Real.sin_neg, Real.cos_neg]
  rw [← neg_sub, smul_neg, neg_smul]

/-- The plane rotation sends the distinguished basis vector toward `v`. -/
theorem planeRotation_mulVec_single (k : Fin p) (v : Fin p → ℝ) (t : ℝ) (hvk : v k = 0) :
    planeRotation k v t *ᵥ (Pi.single k 1 : Fin p → ℝ) =
      Real.cos t • (Pi.single k 1 : Fin p → ℝ) + Real.sin t • v := by
  let e : Fin p → ℝ := Pi.single k 1
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hve : v ⬝ᵥ e = 0 := by simp [e, dotProduct_single, hvk]
  change (1 + Real.sin t • (vecMulVec v e - vecMulVec e v) +
    (Real.cos t - 1) • (vecMulVec e e + vecMulVec v v)) *ᵥ e = _
  simp only [add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, one_mulVec, hee, hve,
    MulOpposite.op_one, MulOpposite.op_zero, one_smul, zero_smul, sub_zero, add_zero]
  change e + Real.sin t • v + (Real.cos t - 1) • e = Real.cos t • e + Real.sin t • v
  module

/-- Rotate the coefficient difference back into the eigenbasis of the reference covariance. -/
theorem planeRotation_transpose_mulVec_coefficient_sub (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ)
    (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) :
    let U := planeRotation k v t
    let β₀ : Feature p := EuclideanSpace.single k γ
    Uᵀ *ᵥ (rotateFeature U β₀ - β₀).ofLp =
      γ • ((1 - Real.cos t) • (Pi.single k 1 : Fin p → ℝ) + Real.sin t • v) := by
  intro U β₀
  have horth : Uᵀ * U = 1 := by
    simpa only [U, planeRotation_transpose,
      neg_neg] using planeRotation_mul_transpose k v (-t) hvk hvv
  have hsingle : (Pi.single k γ : Fin p → ℝ) = γ • (Pi.single k 1 : Fin p → ℝ) := by
    ext i
    by_cases hi : i = k
    · subst i
      simp
    · simp [Pi.single_eq_of_ne hi]
  simp only [β₀, rotateFeature, WithLp.ofLp_sub, PiLp.ofLp_single, Matrix.mulVec_sub]
  rw [mulVec_mulVec, horth, one_mulVec, hsingle, mulVec_smul]
  change γ • (Pi.single k 1 : Fin p → ℝ) -
    γ • ((planeRotation k v t)ᵀ *ᵥ (Pi.single k 1 : Fin p → ℝ)) = _
  rw [planeRotation_transpose, planeRotation_mulVec_single k v (-t) hvk, Real.cos_neg, Real.sin_neg]
  module

private theorem quadraticLoss_rotate (C U : Covariance p) (b : Feature p) :
    quadraticLoss (U * C * Uᵀ) b = quadraticLoss C (rotateFeature Uᵀ b) := by
  simp only [quadraticLoss, rotateFeature, WithLp.ofLp_toLp]
  rw [← mulVec_mulVec _ (U * C), ← mulVec_mulVec _ U, dotProduct_mulVec, ← mulVec_transpose]

/-- The rotated coefficient loss has separate head and tail terms in the reference eigenbasis. -/
theorem quadraticLoss_planeRotation_coefficient_sub (s : Fin p → ℝ) (k : Fin p)
    (v : Fin p → ℝ) (t γ : ℝ) (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) :
    let U := planeRotation k v t
    let β₀ : Feature p := EuclideanSpace.single k γ
    quadraticLoss (U * diagonal s * Uᵀ) (rotateFeature U β₀ - β₀) =
      γ ^ 2 * (s k * (1 - Real.cos t) ^ 2 + Real.sin t ^ 2 * (v ⬝ᵥ diagonal s *ᵥ v)) := by
  intro U β₀
  let e : Fin p → ℝ := Pi.single k 1
  have hdiag_e : diagonal s *ᵥ e = (Pi.single k (s k) : Fin p → ℝ) := by
    simp [e]
  have hee : e ⬝ᵥ (diagonal s *ᵥ e) = s k := by rw [hdiag_e]; simp [e]
  have hev : e ⬝ᵥ (diagonal s *ᵥ v) = 0 := by simp [e, single_dotProduct, mulVec_diagonal, hvk]
  have hve : v ⬝ᵥ (diagonal s *ᵥ e) = 0 := by rw [hdiag_e]; simp [dotProduct_single, hvk]
  have hdiff := planeRotation_transpose_mulVec_coefficient_sub k v t γ hvk hvv
  change Uᵀ *ᵥ (rotateFeature U β₀ - β₀).ofLp = γ • ((1 - Real.cos t) • e + Real.sin t • v) at hdiff
  rw [quadraticLoss_rotate]
  change (Uᵀ *ᵥ (rotateFeature U β₀ - β₀).ofLp) ⬝ᵥ
    (diagonal s *ᵥ (Uᵀ *ᵥ (rotateFeature U β₀ - β₀).ofLp)) = _
  rw [hdiff]
  simp only [mulVec_smul, mulVec_add,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, hee, hev, hve, smul_eq_mul]
  ring

/-- Exact conditional response KL averaged under the rotated design law. -/
theorem lintegral_klDiv_gaussianResponseKernel_planeRotation (n : ℕ) {s : Fin p → ℝ}
    (hs : ∀ i, 0 < s i) (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ)
    (hvk : v k = 0) (hvv : v ⬝ᵥ v = 1) {variance : ℝ≥0} (hvar : 0 < variance) :
    let U := planeRotation k v t
    let β₀ : Feature p := EuclideanSpace.single k γ
    (∫⁻ x, klDiv (gaussianResponseKernel (rotateFeature U β₀) variance x)
        (gaussianResponseKernel β₀ variance x) ∂gaussianRows n (U * diagonal s * Uᵀ)) =
      ENNReal.ofReal ((n : ℝ) * (γ ^ 2 *
        (s k * (1 - Real.cos t) ^ 2 + Real.sin t ^ 2 * (v ⬝ᵥ diagonal s *ᵥ v))) /
        (2 * (variance : ℝ))) := by
  intro U β₀
  have hcov := (posDef_rotated (Matrix.posDef_diagonal_iff.mpr hs)
    (planeRotation_mul_transpose k v t hvk hvv)).posSemidef
  rw [lintegral_klDiv_gaussianResponseKernel_gaussianRows hcov _ _ hvar]
  exact congrArg (fun loss : ℝ => ENNReal.ofReal ((n : ℝ) * loss / (2 * (variance : ℝ))))
    (quadraticLoss_planeRotation_coefficient_sub s k v t γ hvk hvv)

private theorem diagonal_quadratic_le_of_support {s v : Fin p → ℝ} (T : Finset (Fin p))
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {b : ℝ} (hT : ∀ i ∈ T, s i ≤ b) : v ⬝ᵥ (diagonal s *ᵥ v) ≤ b := by
  calc
    v ⬝ᵥ (diagonal s *ᵥ v) = ∑ i, s i * v i ^ 2 := by
      simp only [dotProduct, mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, b * v i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ T
      · exact mul_le_mul_of_nonneg_right (hT i hi) (sq_nonneg _)
      · simp [hv i hi]
    _ = b := by
      have hnorm : (∑ i, v i ^ 2) = 1 := by simpa only [dotProduct, pow_two] using hvv
      rw [← Finset.mul_sum, hnorm, mul_one]

private theorem planeRotation_responseTerms_testingAngle_le {s v : Fin p → ℝ} (k : Fin p)
    (T : Finset (Fin p)) (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {c a t : ℝ} (hc : 0 < c) (hsk : 0 < s k) (hT : ∀ i ∈ T, s i ≤ 2 * c)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (ht : t ^ 2 = a * (c / s k)) :
    s k * (1 - Real.cos t) ^ 2 + Real.sin t ^ 2 * (v ⬝ᵥ diagonal s *ᵥ v) ≤
      (9 / 4 : ℝ) * a * (c ^ 2 / s k) := by
  have htail := diagonal_quadratic_le_of_support T hv hvv hT
  have hcos : (1 - Real.cos t) ^ 2 ≤ (t ^ 2) ^ 2 / 4 := by
    have hnonneg := sub_nonneg.mpr (Real.cos_le_one t)
    have hle : 1 - Real.cos t ≤ t ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    calc
      _ ≤ (t ^ 2 / 2) ^ 2 := sq_le_sq' (by linarith [sq_nonneg t]) hle
      _ = _ := by ring
  have hasq : a ^ 2 ≤ a := by nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ha₁)]
  calc
    _ ≤ s k * ((t ^ 2) ^ 2 / 4) + Real.sin t ^ 2 * (2 * c) :=
      add_le_add (mul_le_mul_of_nonneg_left hcos hsk.le)
        (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
    _ ≤ s k * ((t ^ 2) ^ 2 / 4) + t ^ 2 * (2 * c) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right Real.sin_sq_le_sq
        (mul_nonneg (by norm_num) hc.le))
    _ = (a ^ 2 / 4 + 2 * a) * (c ^ 2 / s k) := by
      rw [ht]
      field_simp [hsk.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- At the testing angle, the conditional response contribution is at most
`(9/8) * (γ^2 * c^2 / s k / variance) * ε₀ * T.card`. -/
theorem lintegral_klDiv_gaussianResponseKernel_planeRotation_testingAngle_le {n : ℕ} (hn : 0 < n)
    {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {c ε₀ : ℝ} (hc : 0 < c) (hT : ∀ i ∈ T, s i ≤ 2 * c)
    (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1) (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * (c / s k))
    {variance : ℝ≥0} (hvar : 0 < variance) :
    let U := planeRotation k v t
    let β₀ : Feature p := EuclideanSpace.single k γ
    (∫⁻ x, klDiv (gaussianResponseKernel (rotateFeature U β₀) variance x)
        (gaussianResponseKernel β₀ variance x) ∂gaussianRows n (U * diagonal s * Uᵀ)) ≤
      ENNReal.ofReal ((9 / 8 : ℝ) * (γ ^ 2 * c ^ 2 / s k / (variance :
        ℝ)) * (ε₀ * (T.card : ℝ))) := by
  intro U β₀
  let α : ℝ := min 1 ((T.card : ℝ) / n)
  let a : ℝ := ε₀ * α
  have hα₀ : 0 ≤ α := le_min zero_le_one (by positivity)
  have ha₀ : 0 ≤ a := mul_nonneg hε.1 hα₀
  have ha₁ : a ≤ 1 := by
    calc
      a ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left 1 _) hε.1
      _ ≤ 1 := by simpa only [mul_one] using hε.2
  have hαn : (n : ℝ) * α ≤ (T.card : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (min_le_right 1 _)
  have havg := planeRotation_responseTerms_testingAngle_le k T hv hvv hc (hs k) hT ha₀ ha₁ ht
  have hvpos : 0 < (variance : ℝ) := hvar
  have hscale : 0 ≤ γ ^ 2 * c ^ 2 / s k / (variance : ℝ) :=
    div_nonneg (div_nonneg (by positivity) (hs k).le) hvpos.le
  rw [lintegral_klDiv_gaussianResponseKernel_planeRotation n hs k v t γ (hv k hk) hvv hvar]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (n : ℝ) * (γ ^ 2 * ((9 / 4 : ℝ) * a * (c ^ 2 / s k))) /
        (2 * (variance : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg
        (sq_nonneg γ)) (Nat.cast_nonneg n)
    _ = (9 / 8 : ℝ) * (γ ^ 2 * c ^ 2 / s k / (variance : ℝ)) * (ε₀ * ((n : ℝ) * α)) := by
      dsimp [a]
      field_simp [(hs k).ne', hvpos.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαn hε.1)
      (mul_nonneg (by norm_num) hscale)

/-- The design and conditional response bounds yield an explicit joint KL budget. -/
theorem klDiv_gaussianExperiments_planeRotation_testingAngle_le {n : ℕ} (hn : 0 < n)
    {s : Fin p → ℝ} (hs : ∀ i, 0 < s i)
    (k : Fin p) (v : Fin p → ℝ) (t γ : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {c ε₀ : ℝ} (hc : 0 < c) (hkc : c ≤ s k) (hT : ∀ i ∈ T, c ≤ s i ∧ s i ≤ 2 * c)
    (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1) (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * (c / s k))
    {variance : ℝ≥0} (hvar : 0 < variance) :
    let U := planeRotation k v t
    let β₀ : Feature p := EuclideanSpace.single k γ
    klDiv (gaussianRows n (U * diagonal s *
      Uᵀ) ⊗ₘ gaussianResponseKernel (rotateFeature U β₀) variance)
        (gaussianRows n (diagonal s) ⊗ₘ gaussianResponseKernel β₀ variance) ≤
      ENNReal.ofReal ((1 / 2 + (9 / 8 : ℝ) * (γ ^ 2 * c ^ 2 / s k / (variance : ℝ))) *
        (ε₀ * (T.card : ℝ))) := by
  intro U β₀
  have hcov := (posDef_rotated (Matrix.posDef_diagonal_iff.mpr hs)
    (planeRotation_mul_transpose k v t (hv k hk) hvv)).posSemidef
  rw [klDiv_gaussianExperiments_sameVariance hcov (diagonal s) _ _ hvar,
    ← lintegral_klDiv_gaussianResponseKernel_gaussianRows hcov _ _ hvar]
  have hdesign := klDiv_gaussianRows_planeRotation_testingAngle_le hn
    hs k v t T hk hv hvv hc hkc hT hε.1 ht
  have hresponse := lintegral_klDiv_gaussianResponseKernel_planeRotation_testingAngle_le
    hn hs k v t γ T hk hv hvv hc (fun i hi => (hT i hi).2) hε ht hvar
  refine (add_le_add hdesign hresponse).trans ?_
  have hvpos : 0 < (variance : ℝ) := hvar
  have hscale : 0 ≤ γ ^ 2 * c ^ 2 / s k / (variance : ℝ) :=
    div_nonneg (div_nonneg (by positivity) (hs k).le) hvpos.le
  have hmass : 0 ≤ ε₀ * (T.card : ℝ) := mul_nonneg hε.1 (Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_add (div_nonneg hmass (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num) hscale) hmass)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring

private theorem rotation_amplitude_le {c d ν R cMax dMax : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hν : 1 ≤ ν) (hcMax : c ≤ cMax) (hdMax : d ≤ dMax) :
    (R * d ^ ((ν + 1) / 2) / (c + d)) ^ 2 * c ^ 2 / (c + d) ≤
      R ^ 2 * cMax * dMax ^ (ν - 1) := by
  have hsum : 0 < c + d := add_pos hc hd
  have hpower : (d ^ ((ν + 1) / 2)) ^ 2 = d ^ (ν - 1) * d ^ 2 := by
    rw [← Real.rpow_two (d ^ ((ν + 1) / 2)), ← Real.rpow_mul hd.le,
      show (ν + 1) / 2 * 2 = (ν - 1) + 2 by ring, Real.rpow_add hd, Real.rpow_two]
  have hproduct : c * d ^ 2 ≤ (c + d) ^ 3 := by
    calc
      _ ≤ (c + d) * (c + d) ^ 2 :=
        mul_le_mul (le_add_of_nonneg_right hd.le)
          (pow_le_pow_left₀ hd.le (le_add_of_nonneg_left hc.le) 2) (sq_nonneg d) hsum.le
      _ = _ := by ring
  have hfactor : c ^ 2 * d ^ 2 / (c + d) ^ 3 ≤ c := by
    apply (div_le_iff₀ (pow_pos hsum 3)).mpr
    calc
      c ^ 2 * d ^ 2 = c * (c * d ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hproduct hc.le
  calc
    _ = R ^ 2 * (c ^ 2 * d ^ 2 / (c + d) ^ 3) * d ^ (ν - 1) := by
      rw [div_pow, mul_pow, hpower]
      field_simp [hsum.ne']
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hfactor.trans hcMax) (sq_nonneg R))
      (Real.rpow_le_rpow hd.le hdMax (sub_nonneg.mpr hν)) (Real.rpow_nonneg hd.le _)
      (mul_nonneg (sq_nonneg R) (hc.le.trans hcMax))

private theorem orthogonal_conjugation_mul (U A B : Covariance p) (hU : Uᵀ * U = 1) :
    (U * A * Uᵀ) * (U * B * Uᵀ) = U * (A * B) * Uᵀ := by
  calc
    _ = (U * A) * (Uᵀ * U) * B * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hU, Matrix.mul_one, Matrix.mul_assoc]

private theorem orthogonal_conjugation_inv (U A : Covariance p) (hU : U * Uᵀ = 1) :
    (U * A * Uᵀ)⁻¹ = U * A⁻¹ * Uᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU,
    Matrix.inv_eq_right_inv hU, Matrix.mul_assoc]

private theorem observedCovariance_rotate (D U : Covariance p) (c : ℝ≥0) (hU : U * Uᵀ = 1) :
    observedCovariance (U * D * Uᵀ) c = U * observedCovariance D c * Uᵀ := by
  simp only [observedCovariance, isotropicCovariance, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

/-- The predictive coefficient rotates together with the clean covariance and signal. -/
theorem predictiveCoefficient_rotate (D U : Covariance p) (c : ℝ≥0) (θ : Feature p)
    (hU : U * Uᵀ = 1) :
    predictiveCoefficient (U * D * Uᵀ) c (rotateFeature U θ) =
      rotateFeature U (predictiveCoefficient D c θ) := by
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  simp only [predictiveCoefficient, rotateFeature, WithLp.ofLp_toLp]
  rw [observedCovariance_rotate D U c hU, orthogonal_conjugation_inv U _ hU,
    orthogonal_conjugation_mul U _ D hUT]
  have hcancel (B : Covariance p) : (U * B * Uᵀ) * U = U * B := by
    rw [Matrix.mul_assoc (U * B), hUT, Matrix.mul_one]
  simp only [mulVec_mulVec, hcancel]

private theorem gaussianResponseVariance_rotate (D U : Covariance p) (c σ₀sq : ℝ≥0)
    (θ : Feature p) (hU : U * Uᵀ = 1) :
    gaussianResponseVariance (U * D * Uᵀ) c (rotateFeature U θ) σ₀sq =
      gaussianResponseVariance D c θ σ₀sq := by
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  simp only [gaussianResponseVariance, measurementLoss, observedCovariance_rotate D U c hU,
    orthogonal_conjugation_inv U _ hU, orthogonal_conjugation_mul U D _ hUT,
    quadraticLoss_rotate, rotateFeature, mulVec_mulVec, hUT, one_mulVec,
    WithLp.toLp_ofLp]

theorem observedCovariance_diagonal (d : Fin p → ℝ) (c : ℝ≥0) :
    observedCovariance (diagonal d) c = diagonal (fun i => (c : ℝ) + d i) := by
  simp only [observedCovariance, isotropicCovariance, smul_one_eq_diagonal, diagonal_add, add_comm]

private theorem predictiveCoefficient_diagonal_single (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c : ℝ≥0} (hc : 0 < c) (k : Fin p) (η : ℝ) :
    predictiveCoefficient (diagonal d) c (EuclideanSpace.single k η) =
      EuclideanSpace.single k (η * d k / ((c : ℝ) + d k)) := by
  let S := observedCovariance (diagonal d) c
  have hS : IsUnit S := (observedCovariance_posDef
    (Matrix.posSemidef_diagonal_iff.mpr hd) hc).isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hsk : 0 < (c : ℝ) + d k := add_pos_of_pos_of_nonneg hc (hd k)
  change WithLp.toLp 2 ((S⁻¹ * diagonal d) *ᵥ (Pi.single k η : Fin p → ℝ)) =
    WithLp.toLp 2 (Pi.single k (η * d k / ((c : ℝ) + d k)) : Fin p → ℝ)
  apply congrArg (WithLp.toLp 2)
  apply Matrix.mulVec_injective_of_isUnit hS
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hdet,
    show S = diagonal (fun i => (c : ℝ) + d i) from observedCovariance_diagonal d c,
    diagonal_mulVec_single, diagonal_mulVec_single]
  congr 1
  field_simp [hsk.ne']

/-- The observed coefficient for the source signal on coordinate `k`. -/
theorem predictiveCoefficient_diagonal_source_single (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c : ℝ≥0} (hc : 0 < c) (k : Fin p) (hdk : 0 < d k) (ν R : ℝ) :
    predictiveCoefficient (diagonal d) c (EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))) =
      EuclideanSpace.single k (R * d k ^ ((ν + 1) / 2) / ((c : ℝ) + d k)) := by
  rw [predictiveCoefficient_diagonal_single d hd hc]
  have hpow : d k ^ ((ν - 1) / 2) * d k = d k ^ ((ν + 1) / 2) := by
    rw [← Real.rpow_add_one hdk.ne']
    congr 1
    ring
  simp only [mul_assoc, hpow]

/-- The joint KL budget for the two observed Gaussian measurement experiments.
The response variance agrees under simultaneous rotation of the signal and covariance. -/
theorem klDiv_observedTrainingLaw_planeRotation_testingAngle_le {n : ℕ} (hn : 0 < n)
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (k : Fin p) (hdk : 0 < d k)
    (v : Fin p → ℝ) (t : ℝ) (T : Finset (Fin p)) (hk : k ∉ T)
    (hv : ∀ i, i ∉ T → v i = 0) (hvv : v ⬝ᵥ v = 1)
    {c σ₀sq : ℝ≥0} (hc : 0 < c) (hσ : 0 < σ₀sq) (hT : ∀ i ∈ T, d i ≤ (c : ℝ))
    {ν R cMax dMax ε₀ : ℝ} (hν : 1 ≤ ν) (hcMax : (c : ℝ) ≤ cMax) (hdMax : d k ≤ dMax)
    (hε : 0 ≤ ε₀ ∧ ε₀ ≤ 1)
    (ht : t ^ 2 = ε₀ * min 1 ((T.card : ℝ) / n) * ((c : ℝ) / ((c : ℝ) + d k)))
    {μ₀ μv : Measure (LatentTraining n p)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μv]
    (hdesign₀ : HasTrainingDesign μ₀ (diagonal d) c)
    (hdesignv : HasTrainingDesign μv (planeRotation k v t * diagonal d * (planeRotation k v t)ᵀ) c)
    (hnoise₀ : HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq) μ₀)
    (hnoisev : HasLaw (Prod.snd : LatentTraining n p → Response n) (gaussianResponseLaw 0 σ₀sq) μv)
    (hind₀ : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μ₀)
    (hindv : IndepFun (Prod.snd : LatentTraining n p → Response n) Prod.fst μv) :
    let θ₀ : Feature p := EuclideanSpace.single k (R * d k ^ ((ν - 1) / 2))
    klDiv (observedTrainingLaw μv (rotateFeature (planeRotation k v t) θ₀))
        (observedTrainingLaw μ₀ θ₀) ≤
      ENNReal.ofReal ((1 / 2 + (9 / 8 : ℝ) * (R ^ 2 * cMax * dMax ^ (ν - 1) / (σ₀sq : ℝ))) *
        (ε₀ * (T.card : ℝ))) := by
  intro θ₀
  let U := planeRotation k v t
  let D := diagonal d
  let s : Fin p → ℝ := fun i => (c : ℝ) + d i
  let γ : ℝ := R * d k ^ ((ν + 1) / 2) / s k
  let variance := gaussianResponseVariance D c θ₀ σ₀sq
  have hU : U * Uᵀ = 1 := planeRotation_mul_transpose k v t (hv k hk) hvv
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  have hDv : (U * D * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U
  have hs (i : Fin p) : 0 < s i := add_pos_of_pos_of_nonneg hc (hd i)
  have hkc : (c : ℝ) ≤ s k := le_add_of_nonneg_right (hd k)
  have hsT (i : Fin p) (hi : i ∈ T) : (c : ℝ) ≤ s i ∧ s i ≤ 2 * (c : ℝ) := by
    exact ⟨le_add_of_nonneg_right (hd i), by change (c : ℝ) + d i ≤ 2 * (c : ℝ); linarith [hT i hi]⟩
  have hβ : predictiveCoefficient D c θ₀ = EuclideanSpace.single k γ :=
    predictiveCoefficient_diagonal_source_single d hd hc k hdk ν R
  have hσvar : σ₀sq ≤ variance := le_add_of_nonneg_right zero_le
  have hvar : 0 < variance := hσ.trans_le hσvar
  change klDiv (observedTrainingLaw μv (rotateFeature U θ₀)) (observedTrainingLaw μ₀ θ₀) ≤ _
  rw [gaussianTrainingResponse_jointLaw hDv hc hdesignv hnoisev hindv,
    gaussianTrainingResponse_jointLaw hD hc hdesign₀ hnoise₀ hind₀,
    observedCovariance_rotate D U c hU, predictiveCoefficient_rotate D U c θ₀ hU,
    gaussianResponseVariance_rotate D U c σ₀sq θ₀ hU, hβ, observedCovariance_diagonal]
  refine (klDiv_gaussianExperiments_planeRotation_testingAngle_le hn hs k v t γ T hk hv hvv
    hc hkc hsT hε ht hvar).trans (ENNReal.ofReal_le_ofReal ?_)
  have hγbound := rotation_amplitude_le (R := R) hc hdk hν hcMax hdMax
  have hσpos : 0 < (σ₀sq : ℝ) := hσ
  have hratio : γ ^ 2 * (c : ℝ) ^ 2 / s k / (variance : ℝ) ≤
      R ^ 2 * cMax * dMax ^ (ν - 1) / (σ₀sq : ℝ) := by
    calc
      _ ≤ γ ^ 2 * (c : ℝ) ^ 2 / s k / (σ₀sq : ℝ) :=
        div_le_div_of_nonneg_left (div_nonneg (by positivity) (hs k).le) hσpos hσvar
      _ ≤ _ := div_le_div_of_nonneg_right hγbound hσpos.le
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (by norm_num)))
    (mul_nonneg hε.1 (Nat.cast_nonneg _))

end Papers.arxiv_2612_42617
