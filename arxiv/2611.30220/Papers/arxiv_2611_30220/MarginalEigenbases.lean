/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.DensityDeterminant
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Product bases for the marginal eigenvalues

For Proposition 17 of arXiv:2611.30220v1, express the joint matrix in a product of marginal
eigenbases. The partial traces and local conjugations adapt the Omega Institute modules
`PartialTraceMutualInformation` and `EigenbasisBlocks` at
`d3e1e931e66ad4a3f54c95ef96cf723edcd7e792` under Apache-2.0. The partial trace proofs
derive from Zayn Blore's csd-lean4, revision `13eda16971c66de4bc9f550e418dd4fdf59a5121`.
Copyright (c) 2026 Zayn Blore. All rights reserved. Adapted here to ordinary complex matrices.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2611_30220.DeterminantComparison

open scoped Kronecker

/-- Trace out the first tensor factor. -/
@[expose] def partialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d ↦ ∑ a, joint (a, b) (a, d)

/-- Trace out the second tensor factor. -/
@[expose] def partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c ↦ ∑ b, joint (a, b) (c, b)

theorem trace_partialTraceLeft {A B : Type*} [Fintype A] [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (partialTraceLeft joint) = Matrix.trace joint := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft]
  exact (Fintype.sum_prod_type_right fun p : A × B ↦ joint p p).symm

theorem trace_partialTraceRight {A B : Type*} [Fintype A] [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (partialTraceRight joint) = Matrix.trace joint := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight]
  exact (Fintype.sum_prod_type fun p : A × B ↦ joint p p).symm

theorem partialTraceLeft_posSemidef {A B : Type*} [Fintype A]
    {joint : Matrix (A × B) (A × B) ℂ} (h : joint.PosSemidef) :
    (partialTraceLeft joint).PosSemidef := by
  have heq : partialTraceLeft joint =
      ∑ a : A, joint.submatrix (fun b ↦ (a, b)) (fun b ↦ (a, b)) := by
    ext b d
    simp [partialTraceLeft, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun a _ ↦ h.submatrix (fun b ↦ (a, b)))

theorem partialTraceRight_posSemidef {A B : Type*} [Fintype B]
    {joint : Matrix (A × B) (A × B) ℂ} (h : joint.PosSemidef) :
    (partialTraceRight joint).PosSemidef := by
  have heq : partialTraceRight joint =
      ∑ b : B, joint.submatrix (fun a ↦ (a, b)) (fun a ↦ (a, b)) := by
    ext a c
    simp [partialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun b _ ↦ h.submatrix (fun a ↦ (a, b)))

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private def localConjugate (U : Matrix A A ℂ)
    (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (U.conjTranspose ⊗ₖ (1 : Matrix B B ℂ)) * M * (U ⊗ₖ (1 : Matrix B B ℂ))

omit [DecidableEq A] in
private theorem local_entries (U : Matrix A A ℂ)
    (M : Matrix (A × B) (A × B) ℂ) (x y : A) (b d : B) :
    localConjugate U M (x,b) (y,d) =
      ∑ a, ∑ c, star (U a x) * M (a,b) (c,d) * U c y := by
  unfold localConjugate
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
    Finset.mul_sum, mul_assoc]

omit [DecidableEq A] in
private theorem local_right (U : Matrix A A ℂ)
    (M : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (localConjugate U M) =
      U.conjTranspose * partialTraceRight M * U := by
  rw [Matrix.mul_assoc]
  ext x y
  simp only [partialTraceRight, local_entries, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

private theorem local_left (U : Matrix A A ℂ) (hU : U * U.conjTranspose = 1)
    (M : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (localConjugate U M) = partialTraceLeft M := by
  ext b d
  let S : Matrix A A ℂ := fun a c ↦ M (a,b) (c,d)
  have heq : partialTraceLeft (localConjugate U M) b d =
      (U.conjTranspose * S * U).trace := by
    change (∑ x, localConjugate U M (x,b) (x,d)) =
      ∑ x, ∑ c, (∑ a, star (U a x) * M (a,b) (c,d)) * U c x
    apply Finset.sum_congr rfl
    intro x _
    rw [local_entries, Finset.sum_comm]
    simp only [Finset.sum_mul, mul_assoc]
  rw [heq, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  rfl

private theorem local_density (U : Matrix A A ℂ) (hU : U * U.conjTranspose = 1)
    (M : Matrix (A × B) (A × B) ℂ) (hM : M.PosSemidef) :
    (localConjugate U M).PosSemidef ∧ (localConjugate U M).trace = M.trace := by
  have hJ : (U ⊗ₖ (1 : Matrix B B ℂ)) *
      (U.conjTranspose ⊗ₖ (1 : Matrix B B ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  constructor
  · simpa only [localConjugate, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] using
        hM.mul_mul_conjTranspose_same (U.conjTranspose ⊗ₖ (1 : Matrix B B ℂ))
  · rw [localConjugate, Matrix.trace_mul_cycle, hJ, Matrix.one_mul]

variable {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

omit [DecidableEq D] [DecidableEq F] in
private theorem reindex_trace (M : Matrix D D ℂ) (e : F ≃ D) :
    (M.submatrix e e).trace = M.trace := e.sum_comp (fun i ↦ M i i)

private theorem eigenbasis_diagonal {M : Matrix D D ℂ} (h : M.IsHermitian) :
    (h.eigenvectorUnitary : Matrix D D ℂ).conjTranspose * M * h.eigenvectorUnitary =
      diagonal (fun i ↦ (h.eigenvalues i : ℂ)) := by
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      h.conjStarAlgAut_star_eigenvectorUnitary

private theorem reciprocal_reindex (M : Matrix D D ℂ) (e : F ≃ D) (t : ℝ) :
    reciprocalDet t (M.submatrix e e) = reciprocalDet t M := by
  have h : 1 + t • M.submatrix e e = (1 + t • M).submatrix e e := by
    simp [Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_one_equiv]
  unfold reciprocalDet
  rw [h, Matrix.det_submatrix_equiv_self]

private theorem reciprocal_local (M : Matrix (D × F) (D × F) ℂ) (U : Matrix D D ℂ)
    (hu : U * U.conjTranspose = 1) (t : ℝ) :
    reciprocalDet t (localConjugate U M) = reciprocalDet t M := by
  let J := U.conjTranspose ⊗ₖ (1 : Matrix F F ℂ)
  have hJ : J.conjTranspose * J = 1 := by
    simp only [J, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hu,
      Matrix.one_kronecker_one]
  have hd := Matrix.det_one_add_mul_comm (t • (J*M)) J.conjTranspose
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc J.conjTranspose J M,
    hJ, Matrix.one_mul] at hd
  apply congrArg (fun z : ℂ ↦ z.re⁻¹)
  simpa only [J, localConjugate, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] using hd

/-- Both marginal matrices are diagonal in these coordinates. The
same coordinate change preserves the reciprocal determinant for every t. -/
theorem marginal_eigenbasis_determinants (M : Matrix (D × F) (D × F) ℂ) (hM : M.PosSemidef) :
    let hA := (partialTraceRight_posSemidef hM).isHermitian
    let hB := (partialTraceLeft_posSemidef hM).isHermitian
    ∃ K : Matrix (D × F) (D × F) ℂ, K.PosSemidef ∧ K.trace = M.trace ∧
      partialTraceRight K = diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) ∧
      partialTraceLeft K = diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) ∧
      ∀ t, reciprocalDet t K = reciprocalDet t M := by
  let hA := (partialTraceRight_posSemidef hM).isHermitian
  let hB := (partialTraceLeft_posSemidef hM).isHermitian
  let U : Matrix D D ℂ := hA.eigenvectorUnitary
  let V : Matrix F F ℂ := hB.eigenvectorUnitary
  have hU : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hV : V * V.conjTranspose = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  let e := Equiv.prodComm F D
  let N := M.submatrix e e
  let L := localConjugate V N
  let P := L.submatrix e.symm e.symm
  let K := localConjugate U P
  have hL := local_density V hV N (hM.submatrix e)
  have hK := local_density U hU P (hL.1.submatrix e.symm)
  have ht : K.trace = M.trace := hK.2.trans ((reindex_trace L e.symm).trans
    (hL.2.trans (reindex_trace M e)))
  have hright : partialTraceRight K = diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
    rw [show partialTraceRight K = _ from local_right U P,
      show partialTraceRight P = partialTraceLeft L from rfl, local_left V hV N]
    exact eigenbasis_diagonal hA
  have hleft : partialTraceLeft K = diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) := by
    rw [show partialTraceLeft K = _ from local_left U hU P,
      show partialTraceLeft P = partialTraceRight L from rfl, local_right V N]
    exact eigenbasis_diagonal hB
  refine ⟨K,hK.1,ht,hright,hleft,fun t ↦ ?_⟩
  exact (reciprocal_local P U hU t).trans ((reciprocal_reindex L e.symm t).trans
    ((reciprocal_local N V hV t).trans (reciprocal_reindex M e t)))

end Papers.arxiv_2611_30220.DeterminantComparison
