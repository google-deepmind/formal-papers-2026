/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Real.Star

/-! # The posterior matrix in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- For the joint sample covariance `S` and aspect ratios `γx, γy`, this is the
matrix `Kₙ = diag(γx I, γy I) − ℬₙ` in the posterior identity. -/
noncomputable def posteriorOracleMatrix (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (γx γy ρ : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  diagonal (Sum.elim (fun _ ↦ γx) (fun _ ↦ γy)) -
    (1 - ρ ^ 2)⁻¹ • fromBlocks ((-(ρ ^ 2)) • S.toBlocks₁₁) (ρ • S.toBlocks₁₂)
      (ρ • S.toBlocks₂₁) ((-(ρ ^ 2)) • S.toBlocks₂₂)

/-- Symmetry of the joint sample covariance gives the symmetry required in Lemma A.1. -/
theorem posteriorOracleMatrix_isHermitian (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hS : S.IsHermitian)
    (γx γy ρ : ℝ) : (posteriorOracleMatrix S γx γy ρ).IsHermitian := by
  apply (isHermitian_diagonal _).sub
  apply Matrix.IsHermitian.smul _ (IsSelfAdjoint.all _)
  apply Matrix.IsHermitian.fromBlocks
  · exact (hS.submatrix Sum.inl).smul (IsSelfAdjoint.all _)
  · ext i j
    simpa [conjTranspose_apply, toBlocks₁₂, toBlocks₂₁] using
      congrArg (ρ * ·) (hS.apply (Sum.inr i) (Sum.inl j))
  · exact (hS.submatrix Sum.inr).smul (IsSelfAdjoint.all _)

end Papers.arxiv_2612_50207
