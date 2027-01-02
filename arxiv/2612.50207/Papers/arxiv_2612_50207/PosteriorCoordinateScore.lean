/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorResidual
import Mathlib.Tactic

/-! # Coordinate tests and the quadratic interaction in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "A" => Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ
local notation "E" => EuclideanSpace ℝ ι
local notation "G" => EuclideanSpace ℝ κ

/-- The interaction matrix in the quadratic log posterior. -/
noncomputable def posteriorInteractionMatrix (S : A) (ρ : ℝ) : A :=
  (1 - ρ ^ 2)⁻¹ • fromBlocks ((-(ρ ^ 2)) • S.toBlocks₁₁) (ρ • S.toBlocks₁₂)
    (ρ • S.toBlocks₂₁) ((-(ρ ^ 2)) • S.toBlocks₂₂)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- For symmetric sample covariance the interaction matrix is symmetric. -/
theorem posteriorInteractionMatrix_isHermitian (S : A) (hS : S.IsHermitian) (ρ : ℝ) :
    (posteriorInteractionMatrix S ρ).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (IsSelfAdjoint.all _)
  apply Matrix.IsHermitian.fromBlocks
  · exact (hS.submatrix Sum.inl).smul (IsSelfAdjoint.all _)
  · ext i j
    simpa [conjTranspose_apply, toBlocks₁₂, toBlocks₂₁] using
      congrArg (ρ * ·) (hS.apply (Sum.inr i) (Sum.inl j))
  · exact (hS.submatrix Sum.inr).smul (IsSelfAdjoint.all _)

/-- The two directions stacked into one column. -/
def posteriorJoined (u : E) (v : G) : ι ⊕ κ → ℝ := Sum.elim u.ofLp v.ofLp

/-- Tangential derivative of coordinate j in the sphere of coordinate i. -/
noncomputable def posteriorCoordinateTest (u : E) (v : G) : ι ⊕ κ → ι ⊕ κ → ℝ
  | .inl i, .inl j => (1 : Matrix ι ι ℝ) i j - u i * u j
  | .inr i, .inr j => (1 : Matrix κ κ ℝ) i j - v i * v j
  | .inl _, .inr _ | .inr _, .inl _ => 0

end Papers.arxiv_2612_50207
