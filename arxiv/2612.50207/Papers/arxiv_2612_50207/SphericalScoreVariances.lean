/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalGaussianRows
public import Papers.arxiv_2612_50207.ScoreScaleTransfer

/-! # The two population score variances with identity marginal covariances -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp

variable {p q : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)

/-- The diagonal entries of the population score covariance are the squared lengths
of the coefficient blocks. This applies to every choice of the leading vector at a tie. -/
theorem scoreCovariance_diagonal (ρ : ℝ) (u : X → ℝ) (v : Y → ℝ) (w : X ⊕ Y → ℝ) :
    let S := covariance ρ u v
    let M := scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    M 0 0 = ‖toLp 2 (w ∘ Sum.inl)‖^2 ∧ M 1 1 = ‖toLp 2 (w ∘ Sum.inr)‖^2 := by
  change (w ∘ Sum.inl) ⬝ᵥ ((1 : Matrix X X ℝ) *ᵥ (w ∘ Sum.inl)) = _ ∧
    (w ∘ Sum.inr) ⬝ᵥ ((1 : Matrix Y Y ℝ) *ᵥ (w ∘ Sum.inr)) = _
  simp only [one_mulVec]
  exact ⟨dot_self_eq_normSq _, dot_self_eq_normSq _⟩

/-- The same diagonal identities for the fitted population matrix used in the estimator. -/
theorem fittedScorePopulation_diagonal {n : ℕ} (ρ : ℝ) (u : X → ℝ) (v : Y → ℝ)
    (dim : 2 ≤ Fintype.card (X ⊕ Y)) (x y : ℝ) (r : Fin n → EuclideanSpace ℝ (X ⊕ Y)) :
    let M := fittedScorePopulation (covariance ρ u v) dim x y r
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
      (empiricalGram (viewData (observationColumns r) id))
    M 0 0 = ‖toLp 2 (w ∘ Sum.inl)‖^2 ∧ M 1 1 = ‖toLp 2 (w ∘ Sum.inr)‖^2 :=
  scoreCovariance_diagonal ρ u v _

end Papers.arxiv_2612_50207.SphericalDesign
