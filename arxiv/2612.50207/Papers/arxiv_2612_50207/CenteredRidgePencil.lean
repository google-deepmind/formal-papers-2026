/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteringContrast
public import Papers.arxiv_2612_50207.RidgePencilScaling
public import Papers.arxiv_2612_50207.FittedTrainingCovariance
import Mathlib.Tactic

/-! # Ridge fits to centered observations and to their orthonormal contrasts -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real WithLp

variable {m p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I
local notation "c[" m "]" => ((m : ℝ)/(m+1 : ℕ))
local notation "rows[" A "]" => (fun i ↦ toLp 2 (A i))

/-- In equation (centering-exact), both pencil matrices have the same positive scale
and the ordered signed roots agree, with multiplicities and without a separation assumption. -/
theorem IsCenteringContrast.ridgePencil_eq {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) (Z : Matrix (Fin (m+1)) I ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let c := c[m]
    let S := empiricalGram (sampleCenter (m+1) * Z)
    let S' := empiricalGram (Oᵀ*Z)
    ridgeCrossMatrix S = c • ridgeCrossMatrix S' ∧
      ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y =
        c • ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ (x/c) (y/c) ∧
      ∀ j, selectedRidgeRoot x y j S = selectedRidgeRoot (x/c) (y/c) j S' := by
  intro c S S'
  have hc : 0 < c := by dsimp [c]; positivity
  have hgram : S = c • S' := hO.empiricalGram_eq hm Z
  have h := ridgePencil_smul S' (x/c) (y/c) c
  have hcancel (a : ℝ) : c*(a/c) = a := by field_simp
  rw [hcancel, hcancel] at h
  refine ⟨hgram ▸ h.1, hgram ▸ h.2, ?_⟩
  intro j
  simpa only [hgram, hcancel] using selectedRidgeRoot_smul S' (empiricalGram_posSemidef _)
    (div_pos hx hc) (div_pos hy hc) hc j

/-- The actual selected leading directions agree up to one common sign and the change
of ridge normalization. A positive centered gap ensures the leading line is unique. -/
theorem IsCenteringContrast.leadingDirection_eq {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) (Z : Matrix (Fin (m+1)) I ℝ)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < leadingRidgeGap dim x y (empiricalGram (sampleCenter (m+1) * Z))) :
    let c := c[m]
    let k := (0 : Fin 2).castLE dim
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      selectedRidgeDirection x y k (empiricalGram (sampleCenter (m+1) * Z)) =
        (s*(√c)⁻¹) • selectedRidgeDirection (x/c) (y/c) k (empiricalGram (Oᵀ*Z)) := by
  intro c k
  have hc : 0 < c := by dsimp [c]; positivity
  let S' := empiricalGram (Oᵀ*Z)
  have hr := (hO.ridgePencil_eq hm Z hx hy).2.2
  have hg' : 0 < leadingRidgeGap dim (x/c) (y/c) S' := by
    simpa only [leadingRidgeGap, hr] using hg
  have hcancel (a : ℝ) : c*(a/c) = a := by field_simp
  rw [hO.empiricalGram_eq hm Z]
  simpa only [hcancel] using selectedRidgeDirection_smul_of_gap S' (empiricalGram_posSemidef _)
    dim (div_pos hx hc) (div_pos hy hc) hc hg'

private theorem scoreCovariance_scale (T : M) (w : I → ℝ) (a b : ℝ) :
    scoreCovariance (a • T.toBlocks₁₁) (a • T.toBlocks₁₂) (a • T.toBlocks₂₂)
      ((b • w) ∘ Sum.inl) ((b • w) ∘ Sum.inr) =
    (a*b^2) • scoreCovariance T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₂
      (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  change scoreCovariance _ _ _ (b • (w ∘ Sum.inl)) (b • (w ∘ Sum.inr)) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scoreCovariance, smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct] <;> ring

/-- A nonzero scalar multiple of a two-score covariance gives the same squared ratio,
also under the zero-variance convention. -/
theorem covarianceCorrSq_smul (H : Matrix (Fin 2) (Fin 2) ℝ) {a : ℝ} (ha : a ≠ 0) :
    covarianceCorrSq (a • H) = covarianceCorrSq H := by
  unfold covarianceCorrSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow]
  rw [show a*H 0 0*(a*H 1 1) = a^2*(H 0 0*H 1 1) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

/-- The training score covariance is unchanged, the fresh-observation covariance is
multiplied by 1/c, and its squared correlation is unchanged. These equalities concern
the actual selected fits and do not depend on the sign convention. -/
theorem IsCenteringContrast.fittedScoreCovariances_eq {O : Matrix (Fin (m+1)) (Fin m) ℝ}
    (hO : IsCenteringContrast O) (hm : 0 < m) (Z : Matrix (Fin (m+1)) I ℝ)
    (T : M) (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < leadingRidgeGap dim x y (empiricalGram (sampleCenter (m+1) * Z))) :
    let c := c[m]
    let Z₀ := sampleCenter (m+1) * Z
    let Z' := Oᵀ*Z
    let A := fittedScorePopulation T dim x y (rows[Z₀])
    let A' := fittedScorePopulation T dim (x/c) (y/c) (rows[Z'])
    trainingScoreCovariance dim x y Z₀ = trainingScoreCovariance dim (x/c) (y/c) Z' ∧
      A = c⁻¹ • A' ∧ covarianceCorrSq A = covarianceCorrSq A' := by
  intro c Z₀ Z' A A'
  let k := (0 : Fin 2).castLE dim
  let w := selectedRidgeDirection (x/c) (y/c) k (empiricalGram Z')
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨s, hs, hw⟩ := hO.leadingDirection_eq hm Z dim hx hy hg
  let b := s*(√c)⁻¹
  have hsq : b^2 = c⁻¹ := by
    rcases hs with hs | hs <;> simp [b, hs, inv_pow, sq_sqrt hc.le]
  have hA : A = c⁻¹ • A' := by
    change scoreCovariance _ _ _ (selectedRidgeDirection x y k (empiricalGram Z₀) ∘ Sum.inl)
      (selectedRidgeDirection x y k (empiricalGram Z₀) ∘ Sum.inr) =
      c⁻¹ • scoreCovariance T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    rw [hw]
    simpa only [one_smul, one_mul, hsq] using scoreCovariance_scale T w 1 b
  refine ⟨?_, hA, hA ▸ covarianceCorrSq_smul A' (inv_ne_zero hc.ne')⟩
  rw [trainingScoreCovariance_eq_scoreCovariance, trainingScoreCovariance_eq_scoreCovariance]
  rw [hw, hO.empiricalGram_eq hm Z]
  let S' := empiricalGram Z'
  change scoreCovariance (c • S'.toBlocks₁₁) (c • S'.toBlocks₁₂) (c • S'.toBlocks₂₂)
    ((b • w) ∘ Sum.inl) ((b • w) ∘ Sum.inr) =
    scoreCovariance S'.toBlocks₁₁ S'.toBlocks₁₂ S'.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
  simpa only [hsq, mul_inv_cancel₀ hc.ne', one_smul] using
    scoreCovariance_scale (empiricalGram Z') w c b

end Papers.arxiv_2612_50207
