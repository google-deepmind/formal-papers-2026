/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CoefficientOuterPerturbation
public import Papers.arxiv_2612_50207.ScoreCovariancePerturbation
public import Papers.arxiv_2612_50207.FittedTrainingCovariance
import Mathlib.Tactic

/-! # Penalty bounds for the training and fresh-observation score covariances -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- For directions fitted using S, evaluate both sets of scores at the same covariance H.
Only the leading gap at the first penalty pair is needed in the two-point inequality. -/
theorem fittedScoreCovariance_sub_opNorm_le_penalty (S H : M) (hS : S.PosSemidef)
    (hH : H.IsHermitian) (dim : 2 ≤ N) {M₀ g ℓ : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g)
    (hℓ : 0 < ℓ) (z w : ℝ × ℝ) (hz : ℓ ≤ z.1 ∧ ℓ ≤ z.2) (hw : ℓ ≤ w.1 ∧ ℓ ≤ w.2)
    (hgap : g ≤ leadingRidgeGap dim z.1 z.2 S) :
    let Q := fun t : ℝ × ℝ ↦
      let u := selectedRidgeDirection t.1 t.2 ((0 : Fin 2).castLE dim) S
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (u ∘ Sum.inl) (u ∘ Sum.inr)
    ‖Q z - Q w‖ ≤ (4*‖H‖*coefficientOuterLipschitzBound M₀ ℓ g)*dist z w := by
  intro Q
  let u := fun t : ℝ × ℝ ↦ selectedRidgeDirection t.1 t.2 ((0 : Fin 2).castLE dim) S
  have h := ridgeCoefficientOuter_sub_opNorm_le_penalty S hS dim hM hg hℓ
    hz.1 hz.2 hw.1 hw.2 hgap
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, mul_assoc]
  exact (scoreCovariance_sub_opNorm_le_outer H hH (u z) (u w)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

/-- On a separated search set, Vₙ and Mₙ inherit the same penalty bound with the
norm of the empirical Gram matrix or of the population covariance, respectively. -/
theorem fittedScoreCovariances_lipschitzOnWith (r : Fin n → EuclideanSpace ℝ I)
    (H : M) (hH : H.IsHermitian) (dim : 2 ≤ N) {M₀ g ℓ : ℝ}
    (hM : ‖empiricalGram (design r)‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ) (K : Set (ℝ × ℝ))
    (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 (empiricalGram (design r))) :
    let L := coefficientOuterLipschitzBound M₀ ℓ g
    LipschitzOnWith (Real.toNNReal (4*M₀*L))
      (fun t : ℝ × ℝ ↦ trainingScoreCovariance dim t.1 t.2 (design r)) K ∧
    LipschitzOnWith (Real.toNNReal (4*‖H‖*L))
      (fun t : ℝ × ℝ ↦ fittedScorePopulation H dim t.1 t.2 r) K := by
  intro L
  let S := empiricalGram (design r)
  have hS : S.PosSemidef := empiricalGram_posSemidef _
  have hm₀ := (norm_nonneg S).trans hM
  have hl : 0 ≤ L := by dsimp [L, coefficientOuterLipschitzBound]; positivity
  constructor <;> apply LipschitzOnWith.of_dist_le_mul <;> intro z hz w hw
  · rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity : 0 ≤ 4*M₀*L),
      trainingScoreCovariance_eq_scoreCovariance, trainingScoreCovariance_eq_scoreCovariance]
    have hp := fittedScoreCovariance_sub_opNorm_le_penalty S S hS hS.isHermitian dim hM hg hℓ z w
      ⟨(hk z hz).1, (hk z hz).2.1⟩ ⟨(hk w hw).1, (hk w hw).2.1⟩ (hk z hz).2.2
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4)) hl)
      (dist_nonneg))
  · rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity : 0 ≤ 4*‖H‖*L)]
    exact fittedScoreCovariance_sub_opNorm_le_penalty S H hS hH dim hM hg hℓ z w
      ⟨(hk z hz).1, (hk z hz).2.1⟩ ⟨(hk w hw).1, (hk w hw).2.1⟩ (hk z hz).2.2

end Papers.arxiv_2612_50207
