/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredTraceCorrection
public import Papers.arxiv_2612_50207.GaussianCenteringContrast
import Mathlib.Tactic

/-! # Comparing score estimates at a common empirical Gram matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q n m : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I
local notation "rows[" A "]" => (fun i ↦ toLp 2 (A i))

/-- At a common trace divisor and penalty pair the ordinary estimates depend on the data
only through their Gram matrix. This also preserves the zero-output conventions. -/
theorem traceEstimates_eq_of_gram_eq (X : Matrix (Fin n) I ℝ) (Y : Matrix (Fin m) I ℝ)
    (he : empiricalGram X = empiricalGram Y) (dim : 2 ≤ N) (x y : ℝ) :
    traceCovarianceWithDivisor m dim x y X = traceCorrectedScoreCovariance dim x y (rows[Y]) ∧
    traceCorrSqWithDivisor m dim x y X = traceCorrectedScoreCorrSq dim x y (rows[Y]) := by
  have ht : trainingScoreCovariance dim x y X = trainingScoreCovariance dim x y Y := by
    simp only [trainingScoreCovariance_eq_scoreCovariance, he]
  obtain ⟨hm, hq⟩ := traceEstimatesWithDivisor_eq_knownMeans dim x y Y
  rw [← hm, ← hq]
  have hcov : traceCovarianceWithDivisor m dim x y X = traceCovarianceWithDivisor m dim x y Y := by
    simp only [traceCovarianceWithDivisor, ht, he]
  exact ⟨hcov, by simp only [traceCorrSqWithDivisor, he, hcov]⟩

/-- At equal Gram matrices, changing the population covariance by a factor c changes the
fresh score covariance by the same factor. -/
theorem fittedScorePopulation_smul_of_gram_eq (X : Matrix (Fin n) I ℝ) (Y : Matrix (Fin m) I ℝ)
    (he : empiricalGram X = empiricalGram Y) (S : M) (dim : 2 ≤ N) (x y c : ℝ) :
    fittedScorePopulation (c • S) dim x y (rows[Y]) =
      c • fittedScorePopulation S dim x y (rows[X]) := by
  let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
  change scoreCovariance (c • S.toBlocks₁₁) (c • S.toBlocks₁₂) (c • S.toBlocks₂₂)
    (w (empiricalGram Y) ∘ Sum.inl) (w (empiricalGram Y) ∘ Sum.inr) =
    c • scoreCovariance _ _ _ (w (empiricalGram X) ∘ Sum.inl) (w (empiricalGram X) ∘ Sum.inr)
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scoreCovariance, smul_mulVec, dotProduct_smul]

/-- The target covariance has norm at most ‖Σ‖/ℓ at every fit. Joint ridge normalization
suffices, including when the leading root is tied or zero. -/
theorem fittedScorePopulation_opNorm_le (X : Matrix (Fin n) I ℝ) (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    ‖fittedScorePopulation S dim x y (rows[X])‖ ≤ ‖S‖ / ℓ := by
  let G := empiricalGram X
  let j := (0 : Fin 2).castLE dim
  let w := selectedRidgeDirection x y j G
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have hG := empiricalGram_posSemidef X
  obtain ⟨F, _, hw⟩ := selectedRidgeBasis_spec G hG (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hn := F.orth j j
  simp only [hw j, eq_self, ite_true] at hn
  have hlo := ridgeMatrix_lower_bound _ _ (hG.submatrix Sum.inl) (hG.submatrix Sum.inr) hx hy
  change ℓ • 1 ≤ ridgeMatrix G.toBlocks₁₁ G.toBlocks₂₂ x y at hlo
  have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg w
  change w ⬝ᵥ (ridgeMatrix G.toBlocks₁₁ G.toBlocks₂₂ x y *ᵥ w) = 1 at hn
  have hnorm : ℓ * ‖toLp 2 w‖^2 ≤ 1 := by
    simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hn, dot_self_eq_normSq, sub_nonneg] using h
  have hsum : ‖toLp 2 w‖^2 = ‖toLp 2 a‖^2 + ‖toLp 2 b‖^2 := by
    simp only [← dot_self_eq_normSq]
    exact dotProduct_block _ _
  have hm : max (‖toLp 2 a‖^2) (‖toLp 2 b‖^2) ≤ 1 / ℓ := by
    apply le_trans (b := ‖toLp 2 w‖^2)
    · rw [hsum]
      exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
    · apply (le_div_iff₀ hℓ).mpr
      rwa [mul_comm]
  have hsym : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i k
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl k)).symm
  have hscore := scoreCovariance_opNorm_le S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ a b
  rw [← hsym, fromBlocks_toBlocks] at hscore
  exact hscore.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg S)).trans_eq (by ring))

end Papers.arxiv_2612_50207
