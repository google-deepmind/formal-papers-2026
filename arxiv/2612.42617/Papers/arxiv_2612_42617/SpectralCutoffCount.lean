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

public import Papers.arxiv_2612_42617.EffectiveDimension
public import Papers.arxiv_2612_42617.SpectralFilter

/-! # Counting retained eigenvalues by restricting to the head coordinates -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- If every vector supported outside a set of coordinates has Rayleigh quotient
at most a, then at most the cardinality of that set of eigenvalues reach a
strictly larger cutoff. Multiplicities and equality at the cutoff are included. -/
theorem eigenvalueCountAt_le_headCard {S : Covariance p} (hS : S.IsHermitian)
    (H : Finset (Fin p)) {a cutoff : ℝ} (hgap : a < cutoff)
    (htail : ∀ v : Fin p → ℝ, (∀ i ∈ H, v i = 0) → v ⬝ᵥ (S *ᵥ v) ≤ a * (v ⬝ᵥ v)) :
    eigenvalueCountAt hS.eigenvalues cutoff ≤ H.card := by
  classical
  let J := Finset.univ.filter (fun i => cutoff ≤ hS.eigenvalues i)
  let U : Covariance p := hS.eigenvectorUnitary
  let W : Matrix (Fin p) J ℝ := U.submatrix id Subtype.val
  let L : Matrix H J ℝ := W.submatrix Subtype.val id
  let d (j : J) := hS.eigenvalues j.val
  have hWtW : Wᵀ * W = 1 := by
    have hU : Uᵀ * U = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (Unitary.coe_star_mul_self hS.eigenvectorUnitary)
    change (Uᵀ * U).submatrix (fun j : J => j.val) (fun j : J => j.val) = 1
    rw [hU]
    exact submatrix_one _ Subtype.val_injective
  have hSW : S * W = W * diagonal d := by
    ext i j
    rw [mul_diagonal]
    change (S *ᵥ (hS.eigenvectorBasis j.val).ofLp) i = (hS.eigenvectorBasis j.val).ofLp i *
      hS.eigenvalues j.val
    rw [mul_comm]
    simpa only [Pi.smul_apply, smul_eq_mul] using
      congrFun (hS.mulVec_eigenvectorBasis j.val) i
  have hinj : Function.Injective L.mulVecLin := by
    apply (injective_iff_map_eq_zero L.mulVecLin).mpr
    intro u hu
    let v := W *ᵥ u
    have hoff : ∀ i ∈ H, v i = 0 := fun i hi => congrFun hu ⟨i, hi⟩
    have hnorm : v ⬝ᵥ v = u ⬝ᵥ u := by
      rw [show v ⬝ᵥ v = u ⬝ᵥ (Wᵀ *ᵥ v) from (dotProduct_transpose_mulVec W u v).symm]
      simp only [v, mulVec_mulVec, hWtW, one_mulVec]
    have hform : v ⬝ᵥ (S *ᵥ v) = u ⬝ᵥ (diagonal d *ᵥ u) := by
      rw [dotProduct_comm v, ← dotProduct_transpose_mulVec W u (S *ᵥ v)]
      simp only [v, mulVec_mulVec, hSW, ← Matrix.mul_assoc, hWtW, one_mul]
    have hlo : cutoff * (u ⬝ᵥ u) ≤ u ⬝ᵥ (diagonal d *ᵥ u) := by
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hj : cutoff ≤ d j := (Finset.mem_filter.mp j.property).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg (u j))]
    have hup := htail v hoff
    rw [hnorm, hform] at hup
    by_contra hne
    have hpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne
      (Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)) (Ne.symm
        (dotProduct_self_eq_zero.not.mpr hne))
    linarith [mul_lt_mul_of_pos_right hgap hpos]
  change J.card ≤ H.card
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- Projection onto the complement of the head coordinates. -/
noncomputable def tailMask (H : Finset (Fin p)) : Covariance p :=
  diagonal (fun i => if i ∈ H then 0 else 1)

/-- A bound on the weak block of the observed sample covariance supplies the
Rayleigh-quotient condition in the retained-eigenvalue count. -/
theorem eigenvalueCountAt_le_headCard_of_norm {S : Covariance p} (hS : S.IsHermitian)
    (H : Finset (Fin p)) {cutoff : ℝ}
    (hgap : ‖tailMask H * S * tailMask H‖ < cutoff) :
    eigenvalueCountAt hS.eigenvalues cutoff ≤ H.card := by
  let P := tailMask H
  have hPt : Pᵀ = P := diagonal_transpose _
  have hPh : P.IsHermitian := by simpa only [IsHermitian,
    conjTranspose_eq_transpose_of_trivial] using hPt
  have hK : (P * S * P).IsHermitian := by
    change (P * S * P)ᴴ = P * S * P
    rw [conjTranspose_mul, conjTranspose_mul, hPh.eq, hS.eq, Matrix.mul_assoc]
  let a := ‖P * S * P‖
  have hle : P * S * P ≤ a • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (le_algebraMap_iff_spectrum_le hK.isSelfAdjoint).mpr fun x hx =>
      (le_abs_self x).trans (IsometricContinuousFunctionalCalculus.norm_spectrum_le
        _ hx hK.isSelfAdjoint)
  apply eigenvalueCountAt_le_headCard hS H hgap
  intro v hoff
  have hPv : P *ᵥ v = v := by
    ext i
    by_cases hi : i ∈ H <;> simp [P, tailMask, mulVec_diagonal, *]
  have hx := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  have hquad : v ⬝ᵥ ((P * S * P) *ᵥ v) = v ⬝ᵥ (S *ᵥ v) := by
    rw [← mulVec_mulVec, hPv, ← mulVec_mulVec, ← hPt, dotProduct_transpose_mulVec,
      hPv, dotProduct_comm]
  simp only [star_trivial, sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hquad] at hx
  exact sub_nonneg.mp hx

end Papers.arxiv_2612_42617
