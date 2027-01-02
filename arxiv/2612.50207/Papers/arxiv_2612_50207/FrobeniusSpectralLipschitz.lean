/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-! # Scalar Lipschitz bounds for functions of symmetric matrices in Frobenius norm -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm is the sum of the squared real entries. -/
theorem frobenius_norm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

private theorem frobenius_norm_sq_eq_trace (A : Mat) : ‖A‖^2 = (A*Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp [trace,Matrix.mul_apply,sq]

private theorem frobenius_mixed_norm (A U V : Mat) (hu : U*Uᵀ=1) (hv : V*Vᵀ=1) :
    ‖Uᵀ*A*V‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq_eq_trace,frobenius_norm_sq_eq_trace,transpose_mul,transpose_mul,
    transpose_transpose]
  have h : Uᵀ*A*V*(Vᵀ*(Aᵀ*U)) = Uᵀ*(A*(V*Vᵀ)*Aᵀ)*U := by noncomm_ring
  rw [h,hv,Matrix.mul_one,trace_mul_cycle,hu,Matrix.one_mul]

private theorem mixed_diagonal_entry (U V : Mat) (a b : ι → ℝ)
    (hu : Uᵀ*U=1) (hv : Vᵀ*V=1) (i j : ι) :
    (Uᵀ*(U*diagonal a*Uᵀ - V*diagonal b*Vᵀ)*V) i j = (a i-b j)*(Uᵀ*V) i j := by
  have h : Uᵀ*(U*diagonal a*Uᵀ - V*diagonal b*Vᵀ)*V =
      (Uᵀ*U)*diagonal a*(Uᵀ*V) - (Uᵀ*V)*diagonal b*(Vᵀ*V) := by noncomm_ring
  rw [h,hu,hv,one_mul,mul_one,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

/-- In the two eigenbases, each entry of the matrix difference is the corresponding
scalar difference times the inner product of the eigenvectors. A scalar bound only
on pairs from the two spectra therefore suffices, with the same constant. -/
theorem frobenius_cfc_sub_le_of_eigenvalues (A B : Mat) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f g : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hfg : ∀ i j, |f (hA.eigenvalues i) - g (hB.eigenvalues j)| ≤
      L * |hA.eigenvalues i - hB.eigenvalues j|) :
    ‖cfc f A - cfc g B‖ ≤ L*‖A-B‖ := by
  let U : Mat := hA.eigenvectorUnitary
  let V : Mat := hB.eigenvectorUnitary
  have hleft (Q : unitary Mat) : (Q:Mat)ᵀ * Q = 1 := by
    simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self Q
  have hright (Q : unitary Mat) : (Q:Mat) * (Q:Mat)ᵀ = 1 := by
    simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self Q
  have hform (C : Mat) (hC : C.IsHermitian) (φ : ℝ → ℝ) :
      cfc φ C = (hC.eigenvectorUnitary:Mat) * diagonal (φ ∘ hC.eigenvalues) *
        (hC.eigenvectorUnitary:Mat)ᵀ := by
    rw [hC.cfc_eq]
    simp only [IsHermitian.cfc,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
  have hbase (C : Mat) (hC : C.IsHermitian) :
      C = (hC.eigenvectorUnitary:Mat) * diagonal hC.eigenvalues * (hC.eigenvectorUnitary:Mat)ᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using hC.spectral_theorem
  let X := Uᵀ*(cfc f A - cfc g B)*V
  let Y := Uᵀ*(A-B)*V
  have hX (i j) : X i j = (f (hA.eigenvalues i) - g (hB.eigenvalues j))*(Uᵀ*V) i j := by
    dsimp only [X]
    rw [hform A hA f,hform B hB g]
    exact mixed_diagonal_entry U V _ _ (hleft _) (hleft _) i j
  have hY (i j) : Y i j = (hA.eigenvalues i - hB.eigenvalues j)*(Uᵀ*V) i j := by
    calc
      Y i j = (Uᵀ*((U*diagonal hA.eigenvalues*Uᵀ)-(V*diagonal hB.eigenvalues*Vᵀ))*V) i j :=
        congrArg (fun C : Mat ↦ (Uᵀ*C*V) i j) (congrArg₂ (· - ·) (hbase A hA) (hbase B hB))
      _ = _ := mixed_diagonal_entry U V _ _ (hleft _) (hleft _) i j
  have hentry (i j) : (X i j)^2 ≤ L^2*(Y i j)^2 := by
    have h := mul_le_mul_of_nonneg_right (hfg i j) (abs_nonneg ((Uᵀ*V) i j))
    have h' : |X i j| ≤ L * |Y i j| := by
      simpa only [hX,hY,abs_mul,mul_assoc] using h
    simpa only [mul_pow,sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (X i j)) h' 2
  have hsum : ‖X‖^2 ≤ (L*‖Y‖)^2 := by
    rw [mul_pow,frobenius_norm_sq_eq_sum_sq,frobenius_norm_sq_eq_sum_sq]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
  have hn := (sq_le_sq₀ (norm_nonneg X) (mul_nonneg hL (norm_nonneg Y))).mp hsum
  simpa only [X,Y,frobenius_mixed_norm _ U V (hright _) (hright _)] using hn

/-- A scalar Lipschitz function has the same Lipschitz constant on real symmetric
matrices in Frobenius norm, in every finite dimension, including at repeated eigenvalues. -/
theorem frobenius_cfc_sub_le (A B : Mat) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ a b, |f a-f b| ≤ L*|a-b|) :
    ‖cfc f A - cfc f B‖ ≤ L*‖A-B‖ :=
  frobenius_cfc_sub_le_of_eigenvalues A B hA hB f f hL (fun _ _ ↦ hf _ _)

end Papers.arxiv_2612_50207
