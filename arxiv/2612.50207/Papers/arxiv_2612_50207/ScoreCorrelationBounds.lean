/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedTrainingCovariance
public import Papers.arxiv_2612_50207.PointwiseScoreCorrelation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! # Bounds for squared score correlations at every fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "design" r => viewData (observationColumns r) id

/-- A positive semidefinite two-score covariance gives a squared correlation in [0,1],
including the value zero when either variance vanishes. -/
theorem covarianceCorrSq_mem_Icc (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosSemidef) :
    covarianceCorrSq H ∈ Icc 0 1 := by
  have hd : 0 ≤ H 0 0 * H 1 1 := mul_nonneg hH.diag_nonneg hH.diag_nonneg
  by_cases h : H 0 0 * H 1 1 = 0
  · simp [covarianceCorrSq, h]
  have hsym : H 1 0 = H 0 1 := (hH.isHermitian.apply 1 0).symm
  have hdet := hH.det_nonneg
  rw [det_fin_two, hsym] at hdet
  exact ⟨div_nonneg (sq_nonneg _) hd, (div_le_one (lt_of_le_of_ne hd (Ne.symm h))).2
    (by nlinarith only [hdet])⟩

theorem scoreCovariance_posSemidef (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    (scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ a b).PosSemidef := by
  have hs : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  rw [scoreCovariance_eq_congruence, ← hs, fromBlocks_toBlocks]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (scoreMap a b)

/-- The training score covariance is positive semidefinite for every fit. -/
theorem trainingScoreCovariance_posSemidef (dim : 2 ≤ N) (x y : ℝ) (Z : Matrix (Fin n) I ℝ) :
    (trainingScoreCovariance dim x y Z).PosSemidef := by
  rw [trainingScoreCovariance_eq_scoreCovariance]
  exact scoreCovariance_posSemidef _ (empiricalGram_posSemidef Z) _ _

/-- The target is a squared correlation for every realization of the fitted direction. -/
theorem fittedScoreCorrSq_mem_Icc (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ N) (x y : ℝ) (r : Rows) :
    covarianceCorrSq (fittedScorePopulation S dim x y r) ∈ Icc 0 1 :=
  covarianceCorrSq_mem_Icc _ (scoreCovariance_posSemidef S hS _ _)

/-- Congruence preserves positive semidefiniteness of the training score covariance.
The zero matrix used at a tie or a singular correction also satisfies this property. -/
theorem traceCorrectedScoreCovariance_posSemidef (dim : 2 ≤ N) (x y : ℝ) (r : Rows) :
    (traceCorrectedScoreCovariance dim x y r).PosSemidef := by
  have hV := trainingScoreCovariance_posSemidef dim x y (design r)
  unfold traceCorrectedScoreCovariance
  dsimp only
  split
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      hV.mul_mul_conjTranspose_same (traceCorrectionMatrix dim x y (design r))⁻¹
  · exact PosSemidef.zero

/-- The reported value lies in [0,1] for every sample, including singular corrections
and the estimator's zero fallback. -/
theorem traceCorrectedScoreCorrSq_mem_Icc (dim : 2 ≤ N) (x y : ℝ) (r : Rows) :
    traceCorrectedScoreCorrSq dim x y r ∈ Icc 0 1 := by
  have hH := traceCorrectedScoreCovariance_posSemidef dim x y r
  unfold traceCorrectedScoreCorrSq
  dsimp only
  split
  · exact covarianceCorrSq_mem_Icc _ hH
  · simp

end Papers.arxiv_2612_50207
