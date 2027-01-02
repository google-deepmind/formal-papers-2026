/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorCouplingNorm
import Mathlib.Tactic

@[expose] public section
/-! # Signal coordinates for the comparison of inverse traces -/

namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

private theorem norm_relabel {ι j : Type*} [Fintype ι] [Fintype j] (e : j ≃ ι) (v : ι → ℝ) :
    ‖toLp 2 (v ∘ e)‖ = ‖toLp 2 v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact e.sum_comp (fun i ↦ (v i)^2)

/-- Reordering coordinates cannot increase the Euclidean operator norm. -/
theorem deletedInverse_reindex_norm_le {ι j : Type*} [Fintype ι] [Fintype j]
    [DecidableEq ι] [DecidableEq j] (e : j ≃ ι) (A : Matrix ι ι ℝ) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖toLp 2 ((A.submatrix e e) *ᵥ x.ofLp)‖ ≤ _
  rw [submatrix_mulVec_equiv, norm_relabel]
  exact (A.l2_opNorm_mulVec (toLp 2 (x.ofLp ∘ e.symm))).trans_eq
    (congrArg (‖A‖ * ·) (norm_relabel e.symm x.ofLp))

/-- The defect of the zero-extended bulk inverse is supported on the two signal rows. -/
theorem deletedInverse_signal_defect_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) (hu : IsUnit A.toBlocks₂₂.det) :
    (1 - A * fromBlocks 0 0 0 A.toBlocks₂₂⁻¹).rank ≤ 2 := by
  let L : Matrix (Fin 2 ⊕ κ) (Fin 2) ℝ := fromRows 1 0
  let R : Matrix (Fin 2) (Fin 2 ⊕ κ) ℝ := fromCols 1 (-(A.toBlocks₁₂ * A.toBlocks₂₂⁻¹))
  have h : 1 - A * fromBlocks 0 0 0 A.toBlocks₂₂⁻¹ = L*R := by
    conv_lhs => enter [2,1]; rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_multiply, show L*R = _ from fromRows_mul_fromCols ..]
    simp only [mul_zero, zero_add, mul_nonsing_inv _ hu, one_mul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [h]
  exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- The inverse in signal-first coordinates, returned to the original view ordering. -/
noncomputable def deletedInverseUnorder {p q : ℕ}
    (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
  (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 D).submatrix
    (order p q).symm (order p q).symm

/-- Restoring each signal coordinate adds a zero diagonal entry in that view. -/
theorem deletedInverseUnorder_traces {p q : ℕ}
    (D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    (deletedInverseUnorder D).toBlocks₁₁.trace = D.toBlocks₁₁.trace ∧
      (deletedInverseUnorder D).toBlocks₂₂.trace = D.toBlocks₂₂.trace := by
  constructor <;> (unfold Matrix.trace; rw [Fin.sum_univ_succ]; exact zero_add _)

/-- Conjugation by a block orthogonal frame preserves each marginal trace. -/
theorem deletedInverse_frame_traces {p q : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    (Y : Matrix (Fin q) (Fin q) ℝ) (hx : Xᵀ*X=1) (hy : Yᵀ*Y=1)
    (G : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    ((frame X Y)ᵀ * G * frame X Y).toBlocks₁₁.trace = G.toBlocks₁₁.trace ∧
    ((frame X Y)ᵀ * G * frame X Y).toBlocks₂₂.trace = G.toBlocks₂₂.trace := by
  have hx' := mul_eq_one_comm.mp hx
  have hy' := mul_eq_one_comm.mp hy
  have h (B : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
      (frame X Y)ᵀ * B * frame X Y =
      fromBlocks (Xᵀ * B.toBlocks₁₁ * X) (Xᵀ * B.toBlocks₁₂ * Y)
        (Yᵀ * B.toBlocks₂₁ * X) (Yᵀ * B.toBlocks₂₂ * Y) := by
    conv_lhs => enter [1,2]; rw [← fromBlocks_toBlocks B]
    simp [frame, fromBlocks_transpose, fromBlocks_multiply]
  rw [h]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂]
  constructor
  · rw [trace_mul_cycle, hx',one_mul]
  · rw [trace_mul_cycle, hy',one_mul]

end Papers.arxiv_2612_50207.SphericalDesign
