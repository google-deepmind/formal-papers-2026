/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! # The finite-rank change of the complex resolvent under signal restoration -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {J K d : Type*} [Fintype J] [Fintype K] [Fintype d]
variable [DecidableEq J] [DecidableEq K] [DecidableEq d]

/-- Restoring a principal block changes the zero-padded inverse by rank at most the
number of restored coordinates. For a single signal pair, the bound is two. -/
theorem complexPrincipalResolvent_rank_sub_le (A : Matrix (J ⊕ K) (J ⊕ K) ℂ)
    (hA : IsUnit A.det) (hD : IsUnit A.toBlocks₂₂.det) :
    (A⁻¹ - fromBlocks 0 0 0 A.toBlocks₂₂⁻¹).rank ≤ Fintype.card J := by
  let L : Matrix (J ⊕ K) J ℂ := fromRows 1 0
  let R : Matrix J (J ⊕ K) ℂ := fromCols 1 (-(A.toBlocks₁₂ * A.toBlocks₂₂⁻¹))
  let G : Matrix (J ⊕ K) (J ⊕ K) ℂ := fromBlocks 0 0 0 A.toBlocks₂₂⁻¹
  have h : 1 - A*G = L*R := by
    unfold G
    conv_lhs => enter [2,1]; rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_multiply, show L*R = _ from fromRows_mul_fromCols ..]
    simp only [mul_zero, zero_add, mul_nonsing_inv _ hD, one_mul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hinv : A⁻¹ - G = A⁻¹ * (1-A*G) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,nonsing_inv_mul _ hA,Matrix.one_mul]
  change (A⁻¹-G).rank ≤ Fintype.card J
  rw [hinv,h]
  exact (rank_mul_le_right ..).trans ((rank_mul_le_left L R).trans L.rank_le_card_width)

/-- The same rank bound holds after compressing the inverse difference to the bulk. -/
theorem complexPrincipalResolvent_bulk_rank_sub_le (A : Matrix (J ⊕ K) (J ⊕ K) ℂ)
    (hA : IsUnit A.det) (hD : IsUnit A.toBlocks₂₂.det) :
    (A⁻¹.toBlocks₂₂ - A.toBlocks₂₂⁻¹).rank ≤ Fintype.card J := by
  let Δ := A⁻¹ - fromBlocks 0 0 0 A.toBlocks₂₂⁻¹
  have heq : Δ.submatrix Sum.inr Sum.inr = A⁻¹.toBlocks₂₂ - A.toBlocks₂₂⁻¹ := by
    ext i j
    rfl
  rw [← heq]
  exact (rank_submatrix_le Δ Sum.inr Sum.inr).trans (complexPrincipalResolvent_rank_sub_le A hA hD)

/-- Extend a bulk matrix by zero in the signal coordinates and return to the original order. -/
noncomputable def complexEmbedBulk (e : (J ⊕ K) ≃ d) (D : Matrix K K ℂ) :
    Matrix d d ℂ :=
  (fromBlocks (0 : Matrix J J ℂ) 0 0 D).submatrix e.symm e.symm

/-- The resolvent rank comparison in the original coordinate ordering. -/
theorem complexPrincipalResolvent_reindex_rank_sub_le (e : (J ⊕ K) ≃ d) (A : Matrix d d ℂ)
    (hA : IsUnit A.det) (hD : IsUnit (A.submatrix e e).toBlocks₂₂.det) :
    (A⁻¹ - complexEmbedBulk e (A.submatrix e e).toBlocks₂₂⁻¹).rank ≤ Fintype.card J := by
  have h := complexPrincipalResolvent_rank_sub_le (A.submatrix e e)
    (by simpa only [det_submatrix_equiv_self] using hA) hD
  let G : Matrix (J ⊕ K) (J ⊕ K) ℂ := fromBlocks 0 0 0 (A.submatrix e e).toBlocks₂₂⁻¹
  have heq : (A⁻¹ - complexEmbedBulk e (A.submatrix e e).toBlocks₂₂⁻¹).submatrix e e =
      (A.submatrix e e)⁻¹ - G := by
    rw [inv_submatrix_equiv]
    ext i j
    change A⁻¹ (e i) (e j) - G (e.symm (e i)) (e.symm (e j)) = A⁻¹ (e i) (e j) - G i j
    rw [e.symm_apply_apply,e.symm_apply_apply]
  rw [← rank_submatrix _ e e,heq]
  exact h

omit [DecidableEq J] [DecidableEq K] in
private theorem complexNormSq_split (z : J ⊕ K → ℂ) :
    ‖toLp 2 z‖^2 = ‖toLp 2 (z ∘ Sum.inl)‖^2 + ‖toLp 2 (z ∘ Sum.inr)‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  rfl

private theorem complexNorm_relabel {a b : Type*} [Fintype a] [Fintype b] (e : a ≃ b)
    (v : b → ℂ) : ‖toLp 2 (v ∘ e)‖ = ‖toLp 2 v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun i ↦ ‖v i‖^2)

/-- Padding and permutation preserve the upper bound on the complex bulk operator norm. -/
theorem complexEmbedBulk_norm_le (e : (J ⊕ K) ≃ d) (D : Matrix K K ℂ) :
    ‖complexEmbedBulk e D‖ ≤ ‖D‖ := by
  let G : Matrix (J ⊕ K) (J ⊕ K) ℂ := fromBlocks 0 0 0 D
  have hG : ‖G‖ ≤ ‖D‖ := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    let y := toLp 2 (z.ofLp ∘ Sum.inr)
    have hy : ‖y‖ ≤ ‖z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (complexNormSq_split z.ofLp).symm
    have he : ‖toLp 2 (G *ᵥ z.ofLp)‖^2 = ‖toLp 2 (D *ᵥ y.ofLp)‖^2 := by
      rw [complexNormSq_split, show G *ᵥ z.ofLp = Sum.elim (0 : J → ℂ) (D *ᵥ y.ofLp) by
        simp [G,y,fromBlocks_mulVec]]
      change ‖(0 : EuclideanSpace ℂ J)‖^2 + _ = _
      simp
    change ‖toLp 2 (G *ᵥ z.ofLp)‖ ≤ ‖D‖ * ‖z‖
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
    exact (D.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  apply le_trans _ hG
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖toLp 2 (G.submatrix e.symm e.symm *ᵥ x.ofLp)‖ ≤ ‖G‖ * ‖x‖
  rw [submatrix_mulVec_equiv,complexNorm_relabel]
  exact (G.l2_opNorm_mulVec (toLp 2 (x.ofLp ∘ e))).trans_eq
    (congrArg (‖G‖ * ·) (complexNorm_relabel e x.ofLp))

end Papers.arxiv_2612_50207
