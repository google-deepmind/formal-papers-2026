/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSchurEigenvalue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! # Multiplicities and nullities of a definite pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Module

/-- The multiplicity of a root of a symmetric definite pencil is the nullity
of its shift, including when the shift is invertible. -/
theorem OrderedPencilBasis.root_count_eq_shift_nullity {d : Type*} [Fintype d] [DecidableEq d]
    {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B) (t : ℝ) :
    (Finset.univ.filter (fun j ↦ F.root j = t)).card =
      finrank ℝ (LinearMap.ker (t • B - C).mulVecLin) := by
  classical
  let K := t • B - C
  let T := B⁻¹ * K
  have hu := B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit
  have hvec (j) : T *ᵥ F.basis j = (t - F.root j) • F.basis j := by
    simp only [T, K, ← mulVec_mulVec, sub_mulVec, smul_mulVec, F.eigen, ← sub_smul, mulVec_smul]
    rw [mulVec_mulVec, nonsing_inv_mul B hu, one_mulVec]
  have hdiag : LinearMap.toMatrix F.basis F.basis T.mulVecLin =
      diagonal (fun j ↦ t - F.root j) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change F.basis.repr (T *ᵥ F.basis j) i = _
    rw [hvec, map_smul, F.basis.repr_self, diagonal_apply]
    by_cases h : i = j <;> simp [h]
  have hr : K.rank = (Finset.univ.filter (fun j ↦ F.root j ≠ t)).card := calc
    K.rank = T.rank := (rank_mul_eq_right_of_isUnit_det B⁻¹ K
      (B⁻¹.isUnit_iff_isUnit_det.mp F.metric_pos.inv.isUnit)).symm
    _ = (LinearMap.toMatrix F.basis F.basis T.mulVecLin).rank := by
      rw [Matrix.rank_eq_finrank_range_toLin _ F.basis F.basis, Matrix.toLin_toMatrix, Matrix.finrank_range_mulVecLin]
    _ = _ := by
      rw [hdiag, rank_diagonal, Fintype.card_subtype]
      simp only [sub_ne_zero, @ne_comm _ t]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j ↦ F.root j = t)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have dim := K.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at dim
  rw [hr, finrank_fintype_fun_eq_card] at dim
  change _ = finrank ℝ (LinearMap.ker K.mulVecLin)
  exact Nat.add_right_cancel (hsplit.trans ((Nat.add_comm _ _).trans dim).symm)

/-- The number of zero ordered Schur eigenvalues is the dimension of the Schur kernel. -/
theorem signedSampleSchurEigenvalue_zero_count_eq_nullity {r p q : ℕ} (n : ℕ)
    (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ) (x y t : ℝ) :
    (Finset.univ.filter (fun j : Fin p ↦ signedSampleSchurEigenvalue n X Y x y t j = 0)).card =
      finrank ℝ (LinearMap.ker (signedSampleSchur n X Y x y t).mulVecLin) := by
  classical
  let H := signedSampleSchur n X Y x y t
  let hH := signedSampleSchur_isHermitian n X Y x y t
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
    (β := Fin p)
  let f := (finCongr (Fintype.card_fin p).symm).trans e
  have hr : (Finset.univ.filter (fun j : Fin p ↦ signedSampleSchurEigenvalue n X Y x y t j ≠ 0)).card =
      H.rank := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    change _ = (Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0)).card
    apply Finset.card_equiv f
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ hH.eigenvalues₀ (e.symm (e (j.cast (Fintype.card_fin p).symm))) ≠ 0
    rw [e.symm_apply_apply]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin p ↦ signedSampleSchurEigenvalue n X Y x y t j = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have dim := H.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at dim
  rw [← hr, finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
  change _ = finrank ℝ (LinearMap.ker H.mulVecLin)
  exact Nat.add_right_cancel (hsplit.trans ((Nat.add_comm _ _).trans dim).symm)

end Papers.arxiv_2612_50207
