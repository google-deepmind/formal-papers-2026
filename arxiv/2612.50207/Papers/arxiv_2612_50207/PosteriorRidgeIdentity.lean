/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOracleMatrix
public import Papers.arxiv_2612_50207.RidgeRoots
import Mathlib.Tactic

/-! # The posterior matrix and the ridge pencil at the oracle penalties -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The oracle ridge penalty for one view with aspect ratio γ and correlation ρ. -/
noncomputable def oracleRidgePenalty (γ ρ : ℝ) : ℝ :=
  γ * (1 - ρ ^ 2) / ρ ^ 2

/-- Appendix A.1, the exact identity between the posterior matrix and the oracle ridge pencil. -/
theorem oracle_ridge_pencil_identity (S : Matrix I I ℝ) (γx γy ρ : ℝ)
    (hρ : ρ ≠ 0) (hr : 1 - ρ ^ 2 ≠ 0) :
    ρ • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (oracleRidgePenalty γx ρ)
      (oracleRidgePenalty γy ρ) - ridgeCrossMatrix S =
        ((1 - ρ ^ 2) / ρ) • posteriorOracleMatrix S γx γy ρ := by
  ext (i | i) (j | j) <;>
    simp [ridgeMatrix, ridgeCrossMatrix, posteriorOracleMatrix, oracleRidgePenalty,
      Matrix.diagonal_apply, Matrix.one_apply] <;>
    (try split_ifs) <;> field_simp [hρ, hr] <;> ring

/-- The same identity at the empirical Gram matrix and the two finite-sample aspect ratios. -/
theorem sample_oracle_ridge_pencil_identity {n : ℕ} (Z : Matrix (Fin n) I ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    let S := empiricalGram Z
    let γx := (p : ℝ) / n
    let γy := (q : ℝ) / n
    ρ • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (oracleRidgePenalty γx ρ)
      (oracleRidgePenalty γy ρ) - ridgeCrossMatrix S =
        ((1 - ρ ^ 2) / ρ) • posteriorOracleMatrix S γx γy ρ := by
  apply oracle_ridge_pencil_identity _ _ _ _ hρ.ne'
  exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))).ne'

end Papers.arxiv_2612_50207
