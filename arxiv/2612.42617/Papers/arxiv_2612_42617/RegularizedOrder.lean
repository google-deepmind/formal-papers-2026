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

public import Papers.arxiv_2612_42617.SpectralFilter
public import Papers.arxiv_2612_42617.WhitenedCovariance

/-! # Resolvent order and weighted traces for real covariance matrices -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Inversion reverses the Loewner order on real positive-definite matrices. -/
theorem matrix_inv_antitone_posDef {A B : Covariance p} (ha :
    A.PosDef) (hb : B.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  let F := A⁻¹ - B⁻¹
  have hf : F.IsHermitian := ha.inv.isHermitian.sub hb.inv.isHermitian
  have h₁ : (F * A * F).PosSemidef := by
    simpa only [hf.eq] using ha.posSemidef.conjTranspose_mul_mul_same F
  have h₂ : (B⁻¹ * (B - A) * B⁻¹).PosSemidef := by
    simpa only [hb.inv.isHermitian.eq] using (Matrix.le_iff.mp hab).conjTranspose_mul_mul_same B⁻¹
  apply Matrix.le_iff.mpr
  convert h₁.add h₂ using 1
  have hda := (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
  have hdb := (Matrix.isUnit_iff_isUnit_det B).mp hb.isUnit
  dsimp [F]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hda,
    Matrix.nonsing_inv_mul _ hdb, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hda, Matrix.mul_one]
  simp only [← Matrix.mul_assoc]
  abel

theorem regularizedPopulation_cfc (S : Covariance p) (hs : S.IsHermitian) (r : ℝ) :
    cfc (fun t : ℝ => t + r) S = regularizedPopulation S r := by
  rw [cfc_add S (fun t : ℝ => t) (fun _ => r), cfc_id' ℝ S hs.isSelfAdjoint,
    cfc_const r S hs.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rfl

theorem regularizedPopulation_inv_cfc (S : Covariance p) (hs : S.PosSemidef) {r : ℝ} (hr : 0 < r) :
    cfc (fun t : ℝ => (t+r)⁻¹) S = (regularizedPopulation S r)⁻¹ := by
  rw [cfc_inv (fun t : ℝ => t+r) S (fun t ht =>
    (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hs.nonneg ht) hr).ne')
    (continuousOn_matrixSpectrum _ _) hs.isHermitian.isSelfAdjoint,
    regularizedPopulation_cfc S hs.isHermitian r, Matrix.nonsing_inv_eq_ringInverse]


/-- Inverse comparison on the lower half of the regularized covariance event. -/
theorem inv_le_two_smul_inv {P Q : Covariance p} (hP : P.PosDef) (hQ : Q.PosDef)
    (h : (1 / 2 : ℝ) • P ≤ Q) : Q⁻¹ ≤ (2 : ℝ) • P⁻¹ := by
  have hh := matrix_inv_antitone_posDef (hP.smul (by norm_num : (0:ℝ) < 1 / 2)) hQ h
  have hhdet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  let : Invertible (1 / 2 : ℝ) := invertibleOfNonzero (by norm_num)
  simpa only [Matrix.inv_smul _ _ hhdet, invOf_eq_inv, inv_div, div_one] using hh

/-- Trace pairing against a positive semidefinite weight preserves order, including
when the weight and the two matrices have different eigenvectors. -/
theorem trace_mul_mono_psd {D A B : Covariance p} (hD : D.PosSemidef) (hAB : A ≤ B) :
    (D * A).trace ≤ (D * B).trace := by
  let W := CFC.sqrt D
  have hW : Wᴴ = W := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
  have hWW : W * W = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hpos := ((Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same W).trace_nonneg
  rw [hW, Matrix.trace_mul_comm (W * (B - A)) W, ← Matrix.mul_assoc, hWW,
    Matrix.mul_sub, Matrix.trace_sub] at hpos
  linarith

end Papers.arxiv_2612_42617
