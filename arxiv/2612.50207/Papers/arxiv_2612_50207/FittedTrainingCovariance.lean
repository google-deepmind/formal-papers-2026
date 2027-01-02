/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreScaleTransfer
import Mathlib.Tactic

/-! # Training and population covariance of the fitted scores -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I

/-- The training covariance uses the same score covariance form as the fresh-observation
covariance, evaluated at the empirical Gram matrix with divisor n. -/
theorem trainingScoreCovariance_eq_scoreCovariance (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) :
    let S := empiricalGram Z
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    trainingScoreCovariance dim x y Z =
      scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  intro S w
  have h : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact ((empiricalGram_posSemidef Z).isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  change (w ∘ Sum.inr) ⬝ᵥ (S.toBlocks₂₁ *ᵥ (w ∘ Sum.inl)) = _
  rw [h, dotProduct_transpose_mulVec]
  rfl

/-- Ridge normalization bounds the operator norm of the training score covariance
by one for every design and every pair of positive penalties. -/
theorem trainingScoreCovariance_opNorm_le_one (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (Z : Matrix (Fin n) I ℝ) : ‖trainingScoreCovariance dim x y Z‖ ≤ 1 := by
  rw [← sum_fullLeadingScore_outer_eq_trainingScoreCovariance]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (sum_fullLeadingScore_normSq_le_one dim hx hy Z))
  intro i _
  let u := fullLeadingScore dim x y Z i
  change ‖vecMulVec (ofLp u) (ofLp u)‖ ≤ ‖u‖^2
  have he := InnerProductSpace.symm_toEuclideanLin_rankOne u u
  have h : toEuclideanLin (vecMulVec (ofLp u) (ofLp u)) =
      (InnerProductSpace.rankOne ℝ u u).toLinearMap := by
    simpa only [star_trivial, LinearEquiv.apply_symm_apply] using
      (congrArg (toEuclideanLin (𝕜 := ℝ)) he).symm
  rw [l2_opNorm_def]
  change ‖LinearMap.toContinuousLinearMap (toEuclideanLin (vecMulVec (ofLp u) (ofLp u)))‖ ≤ _
  rw [h]
  exact (InnerProductSpace.norm_rankOne u u).le.trans_eq (sq ‖u‖).symm

end Papers.arxiv_2612_50207
