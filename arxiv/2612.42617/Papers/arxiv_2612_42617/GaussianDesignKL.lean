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

public import Papers.arxiv_2612_42617.GaussianResponseKL

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance

/-!
# Relative entropy of centered Gaussian designs

Whitening and orthogonal diagonalization reduce the covariance comparison to
independent scalar Gaussian comparisons.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace
  Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem gaussianReal_zeroMean_ac {v₁ v₀ : ℝ≥0} (h₁ : 0 < v₁) (h₀ : 0 < v₀) :
    gaussianReal 0 v₁ ≪ gaussianReal 0 v₀ :=
  (gaussianReal_absolutelyContinuous 0 h₁.ne').trans
    (gaussianReal_absolutelyContinuous' 0 h₀.ne')

private theorem llr_gaussianReal_zeroMean {v₁ v₀ : ℝ≥0} (h₁ : 0 < v₁) (h₀ : 0 < v₀) :
    llr (gaussianReal 0 v₁) (gaussianReal 0 v₀) =ᵐ[gaussianReal 0 v₁]
      fun t => (Real.log ((v₀ : ℝ) / v₁) + t ^ 2 / v₀ - t ^ 2 / v₁) / 2 := by
  have hv₁ : 0 < (v₁ : ℝ) := h₁
  have hv₀ : 0 < (v₀ : ℝ) := h₀
  have hs₁ : 0 < Real.sqrt (2 * Real.pi * (v₁ : ℝ)) := by positivity
  have hs₀ : 0 < Real.sqrt (2 * Real.pi * (v₀ : ℝ)) := by positivity
  have ha₁ := gaussianReal_absolutelyContinuous 0 h₁.ne'
  have ha₀ := gaussianReal_absolutelyContinuous 0 h₀.ne'
  filter_upwards [gaussianReal_zeroMean_ac h₁ h₀ (Measure.rnDeriv_eq_div ha₁ ha₀),
    ha₁ (rnDeriv_gaussianReal 0 v₁), ha₁ (rnDeriv_gaussianReal 0 v₀)] with t ht ht₁ ht₀
  rw [llr, ht, ht₁, ht₀, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div (gaussianPDFReal_pos 0 v₁ t h₁.ne').ne'
      (gaussianPDFReal_pos 0 v₀ t h₀.ne').ne']
  simp only [gaussianPDFReal_def, sub_zero,
    Real.log_mul (inv_ne_zero hs₁.ne') (Real.exp_pos _).ne',
    Real.log_mul (inv_ne_zero hs₀.ne') (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi * (v₁ : ℝ)),
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi * (v₀ : ℝ)),
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hv₁.ne',
    Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hv₀.ne', Real.log_div hv₀.ne' hv₁.ne']
  ring

/-- KL divergence between centered real Gaussians of positive variances. -/
theorem klDiv_gaussianReal_zeroMean {v₁ v₀ : ℝ≥0} (h₁ : 0 < v₁) (h₀ : 0 < v₀) :
    klDiv (gaussianReal 0 v₁) (gaussianReal 0 v₀) =
      ENNReal.ofReal (((v₁ : ℝ) / v₀ - 1 + Real.log ((v₀ : ℝ) / v₁)) / 2) := by
  let μ := gaussianReal 0 v₁
  have hsq : Integrable (fun t : ℝ => t ^ 2) μ := (IsGaussian.memLp_two_id (μ := μ)).integrable_sq
  have hm : (∫ t, t ^ 2 ∂μ) = (v₁ : ℝ) := by
    calc
      (∫ t, t ^ 2 ∂μ) = variance id μ :=
        (variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal).symm
      _ = (v₁ : ℝ) := variance_id_gaussianReal
  let c : ℝ := Real.log ((v₀ : ℝ) / v₁)
  have hsum : Integrable (fun t : ℝ => c + t ^ 2 / v₀) μ :=
    (integrable_const c).add (hsq.div_const _)
  have hl := llr_gaussianReal_zeroMean h₁ h₀
  have hllr : Integrable (llr μ (gaussianReal 0 v₀)) μ :=
    (integrable_congr hl).mpr ((hsum.sub (hsq.div_const _)).div_const _)
  rw [klDiv_of_ac_of_integrable (gaussianReal_zeroMean_ac h₁ h₀) hllr, integral_congr_ae hl]
  simp only [probReal_univ, add_sub_cancel_right]
  change ENNReal.ofReal (∫ t, (c + t ^ 2 / v₀ - t ^ 2 / v₁) / 2 ∂μ) = _
  rw [integral_div, integral_sub hsum (hsq.div_const _),
    integral_add (integrable_const c) (hsq.div_const _), integral_div, integral_div, hm,
    integral_const, probReal_univ, one_smul, div_self (show (v₁ : ℝ) ≠ 0 by exact_mod_cast h₁.ne')]
  congr 1
  dsimp [c]
  ring

/-- The linear image of a centered Gaussian, including singular covariances. -/
theorem map_centeredGaussian (A : Covariance p) {S : Covariance p} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  let f := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A
  change (multivariateGaussian 0 S).map f = _
  have hcong : (A * S * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  have hadj : f.adjoint = toEuclideanCLM (𝕜 := ℝ) (n := Fin p) Aᵀ := by
    change star (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A) = _
    rw [← map_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [f.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian, integral_id_multivariateGaussian, map_zero]
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hcong,
      ← inner_toEuclideanCLM S, ← inner_toEuclideanCLM (A * S * Aᵀ), f.adjoint_inner_left, hadj]
    simp only [f, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_assoc]

private noncomputable def covarianceMapEquiv (A : Covariance p) (hA : IsUnit A) :
    Feature p ≃ᵐ Feature p where
  toFun := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A
  invFun := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A⁻¹
  left_inv x := by
    have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.nonsing_inv_mul _ hd, map_one]
    rfl
  right_inv x := by
    have hd := (Matrix.isUnit_iff_isUnit_det A).mp hA
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ hd, map_one]
    rfl
  measurable_toFun := (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A).continuous.measurable
  measurable_invFun := (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A⁻¹).continuous.measurable

private theorem ac_map_equiv_iff {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ ν : Measure A) : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
  constructor
  · intro h
    have h' := h.map e.symm.measurable
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
      Measure.map_id, Measure.map_id] at h'
  · exact fun h => h.map e.measurable

private theorem centeredGaussian_congruence (A : Covariance p) (hA : IsUnit A)
    {S₁ S₀ : Covariance p} (h₁ : S₁.PosSemidef) (h₀ : S₀.PosSemidef) :
    (multivariateGaussian 0 (A * S₁ * Aᵀ) ≪ multivariateGaussian 0 (A * S₀ * Aᵀ) ↔
        multivariateGaussian 0 S₁ ≪ multivariateGaussian 0 S₀) ∧
      klDiv (multivariateGaussian 0 (A * S₁ * Aᵀ)) (multivariateGaussian 0 (A * S₀ * Aᵀ)) =
        klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀) := by
  rw [← map_centeredGaussian A h₁, ← map_centeredGaussian A h₀]
  exact ⟨ac_map_equiv_iff (covarianceMapEquiv A hA) _ _,
    klDiv_map_equiv (covarianceMapEquiv A hA) _ _⟩

private theorem centeredGaussian_diagonal (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (Measure.pi (fun i => gaussianReal 0 (s i).toNNReal)).map
        (MeasurableEquiv.toLp 2 (Fin p → ℝ)) =
      multivariateGaussian 0 (diagonal s) := by
  let A := diagonal (fun i => Real.sqrt (s i))
  let μ : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let scale (x : Fin p → ℝ) (i : Fin p) := Real.sqrt (s i) * x i
  have hmatrix : A * (1 : Covariance p) * Aᵀ = diagonal s := by
    simp only [A, Matrix.mul_one, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hs i)
  have hmaps (i : Fin p) : (gaussianReal 0 1).map (Real.sqrt (s i) * ·) =
      gaussianReal 0 (s i).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.sq_sqrt (hs i)).trans (Real.coe_toNNReal _ (hs i)).symm
  let (i : Fin p) : IsProbabilityMeasure ((gaussianReal 0 1).map (Real.sqrt (s i) * ·)) := by
    rw [hmaps i]
    infer_instance
  have hscale : μ.map scale = Measure.pi (fun i => gaussianReal 0 (s i).toNNReal) := by
    rw [show μ.map scale = Measure.pi (fun i => (gaussianReal 0 1).map (Real.sqrt (s i) * ·))
      from Measure.pi_map_pi (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
    simp_rw [hmaps]
  have hcomp : (WithLp.toLp 2 : (Fin p → ℝ) → Feature p) ∘ scale =
      (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A) ∘ WithLp.toLp 2 := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, toEuclideanCLM_toLp]
    congr 1
    exact funext fun i => (mulVec_diagonal (fun j => Real.sqrt (s j)) x i).symm
  change (Measure.pi _).map (WithLp.toLp 2) = _
  rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop : Measurable scale), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), show μ.map (WithLp.toLp 2) = _
      from map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one,
    map_centeredGaussian A Matrix.PosSemidef.one, hmatrix]

private theorem klDiv_diagonalGaussian (s : Fin p → ℝ) (hs : ∀ i, 0 < s i) :
    multivariateGaussian 0 (diagonal s) ≪ multivariateGaussian 0 1 ∧
      klDiv (multivariateGaussian 0 (diagonal s)) (multivariateGaussian 0 1) =
        ENNReal.ofReal (((∑ i, s i) - (p : ℝ) - Real.log (∏ i, s i)) / 2) := by
  let e := MeasurableEquiv.toLp 2 (Fin p → ℝ)
  let μ : Fin p → Measure ℝ := fun i => gaussianReal 0 (s i).toNNReal
  let ν : Fin p → Measure ℝ := fun _ => gaussianReal 0 1
  have hmμ : (Measure.pi μ).map e = multivariateGaussian 0 (diagonal s) :=
    centeredGaussian_diagonal s (fun i => (hs i).le)
  have hmν : (Measure.pi ν).map e = multivariateGaussian 0 1 := by
    simpa only [e, ν, Real.toNNReal_one, diagonal_one] using
      centeredGaussian_diagonal (fun _ : Fin p => 1) (fun _ => zero_le_one)
  have hvar (i : Fin p) : 0 < (s i).toNNReal := Real.toNNReal_pos.mpr (hs i)
  obtain ⟨hac, hkl⟩ := klDiv_pi_fin_of_ac μ ν (fun i =>
    gaussianReal_zeroMean_ac (hvar i) zero_lt_one)
  rw [← hmμ, ← hmν, klDiv_map_equiv e, hkl]
  refine ⟨hac.map e.measurable, ?_⟩
  have hscalar (i : Fin p) : klDiv (μ i) (ν i) =
      ENNReal.ofReal ((s i - 1 - Real.log (s i)) / 2) := by
    change klDiv (gaussianReal 0 (s i).toNNReal) (gaussianReal 0 1) = _
    rw [klDiv_gaussianReal_zeroMean (hvar i) zero_lt_one]
    simp [Real.coe_toNNReal _ (hs i).le, one_div, Real.log_inv, sub_eq_add_neg]
  simp_rw [hscalar]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    div_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hs i))) (by norm_num)),
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Real.log_prod (fun i _ => (hs i).ne')]
  simp

private theorem klDiv_centeredGaussian_identity {C : Covariance p} (hC : C.PosDef) :
    multivariateGaussian 0 C ≪ multivariateGaussian 0 1 ∧
      klDiv (multivariateGaussian 0 C) (multivariateGaussian 0 1) =
        ENNReal.ofReal ((C.trace - (p : ℝ) - Real.log C.det) / 2) := by
  let s := hC.isHermitian.eigenvalues
  let U : Covariance p := hC.isHermitian.eigenvectorUnitary
  have hstar : (↑(star hC.isHermitian.eigenvectorUnitary) : Covariance p) = Uᵀ := by
    simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, U]
  have hu : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self _
  have hunit : IsUnit Uᵀ := by rw [← hstar]; exact Unitary.isUnit_coe
  have hdiag : Uᵀ * C * U = diagonal s := by
    simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp, U, s]
        using hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have h := centeredGaussian_congruence Uᵀ hunit hC.posSemidef Matrix.PosSemidef.one
  rw [transpose_transpose, hdiag, Matrix.mul_one, hu] at h
  obtain ⟨hac, hkl⟩ := klDiv_diagonalGaussian s (fun i => hC.eigenvalues_pos i)
  refine ⟨h.1.mp hac, h.2.symm.trans ?_⟩
  rw [hkl, hC.isHermitian.trace_eq_sum_eigenvalues, hC.isHermitian.det_eq_prod_eigenvalues]
  rfl

private theorem klDiv_centeredGaussian_and_ac {C₁ C₀ : Covariance p}
    (h₁ : C₁.PosDef) (h₀ : C₀.PosDef) :
    multivariateGaussian 0 C₁ ≪ multivariateGaussian 0 C₀ ∧
      klDiv (multivariateGaussian 0 C₁) (multivariateGaussian 0 C₀) =
        ENNReal.ofReal (((C₀⁻¹ * C₁).trace - (p : ℝ) + Real.log (C₀.det / C₁.det)) / 2) := by
  let S := CFC.sqrt C₀
  let W := S⁻¹
  let C := W * C₁ * Wᵀ
  have hs : S * S = C₀ := CFC.sqrt_mul_sqrt_self _ h₀.posSemidef.nonneg
  have hS : S.PosSemidef := (Matrix.nonneg_iff_posSemidef).mp (CFC.sqrt_nonneg _)
  have hSunit : IsUnit S := isUnit_of_mul_isUnit_left (hs ▸ h₀.isUnit : IsUnit (S * S))
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hWunit : IsUnit W := isUnit_nonsing_inv_iff.mpr hSunit
  have hsymm : Wᵀ = W := by
    change S⁻¹ᵀ = S⁻¹
    rw [transpose_nonsing_inv, hS.isHermitian.isSymm.eq]
  have hw : W * C₀ * Wᵀ = 1 := by
    rw [hsymm, ← hs, ← Matrix.mul_assoc W S S]
    change S⁻¹ * S * S * S⁻¹ = 1
    rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul, Matrix.mul_nonsing_inv _ hSdet]
  have hwInv : Wᵀ * W = C₀⁻¹ := by
    rw [hsymm, ← hs, Matrix.mul_inv_rev]
  have hC : C.PosDef := by
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using
      h₁.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hWunit)
  have htrace : C.trace = (C₀⁻¹ * C₁).trace := by
    change (W * C₁ * Wᵀ).trace = _
    rw [trace_mul_cycle, hwInv]
  have hwdet : W.det * C₀.det * W.det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det hw
  have hdet : C.det = C₁.det / C₀.det := by
    apply (eq_div_iff h₀.det_pos.ne').mpr
    simp only [C, det_mul, det_transpose]
    calc
      W.det * C₁.det * W.det * C₀.det = C₁.det * (W.det * C₀.det * W.det) := by ring
      _ = C₁.det := by rw [hwdet, mul_one]
  have hlog : -Real.log C.det = Real.log (C₀.det / C₁.det) := by
    rw [hdet, Real.log_div h₁.det_pos.ne' h₀.det_pos.ne',
      Real.log_div h₀.det_pos.ne' h₁.det_pos.ne']
    ring
  have h := centeredGaussian_congruence W hWunit h₁.posSemidef h₀.posSemidef
  rw [hw] at h
  obtain ⟨hac, hkl⟩ := klDiv_centeredGaussian_identity hC
  refine ⟨h.1.mp hac, h.2.symm.trans ?_⟩
  rw [hkl, htrace, sub_eq_add_neg _ (Real.log C.det), hlog]

/-- Two centered Gaussian laws with positive definite covariances are absolutely continuous. -/
theorem multivariateGaussian_zeroMean_ac {C₁ C₀ : Covariance p} (h₁ : C₁.PosDef) (h₀ : C₀.PosDef) :
    multivariateGaussian 0 C₁ ≪ multivariateGaussian 0 C₀ :=
  (klDiv_centeredGaussian_and_ac h₁ h₀).1

/-- The trace and determinant formula for KL between centered nondegenerate Gaussian laws. -/
theorem klDiv_multivariateGaussian_zeroMean {C₁ C₀ : Covariance p}
    (h₁ : C₁.PosDef) (h₀ : C₀.PosDef) :
    klDiv (multivariateGaussian 0 C₁) (multivariateGaussian 0 C₀) =
      ENNReal.ofReal (((C₀⁻¹ * C₁).trace - (p : ℝ) + Real.log (C₀.det / C₁.det)) / 2) :=
  (klDiv_centeredGaussian_and_ac h₁ h₀).2

/-- The design KL of `n` independent centered Gaussian rows. -/
theorem klDiv_gaussianRows_zeroMean (n : ℕ) {C₁ C₀ : Covariance p}
    (h₁ : C₁.PosDef) (h₀ : C₀.PosDef) :
    klDiv (gaussianRows n C₁) (gaussianRows n C₀) =
      ENNReal.ofReal ((n : ℝ) / 2 *
        ((C₀⁻¹ * C₁).trace - (p : ℝ) + Real.log (C₀.det / C₁.det))) := by
  have h := (klDiv_pi_fin_of_ac (fun _ : Fin n => multivariateGaussian 0 C₁)
    (fun _ => multivariateGaussian 0 C₀) (fun _ => multivariateGaussian_zeroMean_ac h₁ h₀)).2
  rw [gaussianRows, gaussianRows, h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    klDiv_multivariateGaussian_zeroMean h₁ h₀]
  rw [div_mul_eq_mul_div, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast]

/-- Orthogonal conjugation preserves positive definiteness. -/
theorem posDef_rotated {C U : Covariance p} (hC : C.PosDef) (hU : U * Uᵀ = 1) :
    (U * C * Uᵀ).PosDef := by
  have hunit : IsUnit U := IsUnit.of_mul_eq_one _ hU
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hC.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hunit)

/-- Orthogonal rotation preserves the covariance determinant, leaving only the trace term. -/
theorem klDiv_gaussianRows_rotation (n : ℕ) {C U : Covariance p} (hC : C.PosDef)
    (hU : U * Uᵀ = 1) :
    klDiv (gaussianRows n (U * C * Uᵀ)) (gaussianRows n C) =
      ENNReal.ofReal ((n : ℝ) / 2 * ((C⁻¹ * (U * C * Uᵀ)).trace - (p : ℝ))) := by
  have hd : U.det * U.det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det hU
  have hdet : (U * C * Uᵀ).det = C.det := by
    simp only [det_mul, det_transpose]
    calc
      U.det * C.det * U.det = C.det * (U.det * U.det) := by ring
      _ = C.det := by rw [hd, mul_one]
  rw [klDiv_gaussianRows_zeroMean n (posDef_rotated hC hU) hC, hdet, div_self hC.det_pos.ne',
    Real.log_one, add_zero]

/-- The joint KL with a rotated design and a common positive conditional response variance. -/
theorem klDiv_gaussianExperiments_rotation {C U : Covariance p} (hC : C.PosDef)
    (hU : U * Uᵀ = 1) (β γ : Feature p) {variance : ℝ≥0} (hvar : 0 < variance) :
    klDiv (gaussianRows n (U * C * Uᵀ) ⊗ₘ gaussianResponseKernel β variance)
      (gaussianRows n C ⊗ₘ gaussianResponseKernel γ variance) =
      ENNReal.ofReal ((n : ℝ) / 2 * ((C⁻¹ * (U * C * Uᵀ)).trace - (p : ℝ))) +
        ENNReal.ofReal ((n : ℝ) * quadraticLoss (U * C * Uᵀ) (β - γ) / (2 * (variance : ℝ))) := by
  rw [klDiv_gaussianExperiments_sameVariance (posDef_rotated hC hU).posSemidef C β γ hvar,
    klDiv_gaussianRows_rotation n hC hU]

end Papers.arxiv_2612_42617
