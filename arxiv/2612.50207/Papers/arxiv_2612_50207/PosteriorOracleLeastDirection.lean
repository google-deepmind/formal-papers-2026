/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorLeastDirection
import Mathlib.Tactic

/-! # Comparing the oracle ridge fit with the least posterior eigendirection -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- At the empirical aspect ratios, the oracle coefficient pair is within `K |ε|`
of every nonzero least posterior eigenvector after separate block normalization
and one common choice of sign. The constants are uniform in the data and dimensions. -/
theorem empirical_oracle_directions_of_least_posterior_eigenvector (ρ g M C ℓ : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hM : 0 < M) (hC : 0 < C) (hℓ : 0 < ℓ) :
    ∃ K > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n p q : ℕ}
      (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)),
      let S := empiricalGram Z
      let γx := (p : ℝ) / n
      let γy := (q : ℝ) / n
      let P := posteriorOracleMatrix S γx γy ρ
      let hP := posteriorOracleMatrix_isHermitian S (empiricalGram_posSemidef Z).isHermitian γx γy ρ
      let κ₁ := hP.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 1, by omega⟩
      let κ₂ := hP.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 2, by omega⟩
      let ε := (1 - ρ ^ 2) * κ₁ / ρ ^ 2
      let x := oracleRidgePenalty γx ρ
      let y := oracleRidgePenalty γy ρ
      let B' := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x - ε) (y - ε)
      let k := (0 : Fin 2).castLE dim
      κ₁ + g ≤ κ₂ → B' ≤ M • 1 → ‖S‖ ≤ C → ℓ ≤ x → ℓ ≤ y → |ε| < η →
      ∀ w : Fin p ⊕ Fin q → ℝ, w ≠ 0 → P *ᵥ w = κ₁ • w →
        normalizedBlocksWithin (selectedRidgeDirection x y k S) w (K * |ε|) := by
  obtain ⟨K, hK, η, hη, hbound⟩ := empirical_oracle_commonShift_directions ρ g M C ℓ
    hρ hρ₁ hg hM hC hℓ
  have hhalf : 0 < ℓ / 2 := by positivity
  refine ⟨K, hK, min η (ℓ / 2), lt_min hη hhalf, ?_⟩
  intro n p q Z dim S γx γy P hP κ₁ κ₂ ε x y B' k hgap hBM hS hx hy hε w hw he
  have hs := (le_abs_self ε).trans (hε.trans_le (min_le_right _ _)).le
  have hpsd : S.PosSemidef := empiricalGram_posSemidef Z
  have hB : B'.PosDef := (posDef_and_inverse_norm_of_lower_bound B' hhalf
    (ridgeMatrix_lower_bound _ _ (hpsd.submatrix Sum.inl) (hpsd.submatrix Sum.inr)
      (show ℓ / 2 ≤ x - ε by linarith) (show ℓ / 2 ≤ y - ε by linarith))).1
  let v := selectedRidgeDirection x y k S
  let u := selectedRidgeDirection (x - ε) (y - ε) k S
  have hfit : normalizedBlocksWithin v u (K * |ε|) :=
    hbound Z dim hgap hBM hS hx hy (hε.trans_le (min_le_left _ _))
  obtain ⟨_, hunit, _, hsign⟩ := least_posterior_eigenvector_shifted_direction S
    hpsd.isHermitian γx γy ρ hρ hρ₁ dim (by change κ₁ < κ₂; linarith) hB w hw he
  refine ⟨hfit.1, hunit, ?_⟩
  change min ‖toLp 2 (normalizeBlocks v - normalizeBlocks w)‖
    ‖toLp 2 (normalizeBlocks v + normalizeBlocks w)‖ ≤ K * |ε|
  change normalizeBlocks w = normalizeBlocks u ∨ normalizeBlocks w = -normalizeBlocks u at hsign
  rcases hsign with h | h
  · rw [h]
    exact hfit.2.2
  · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
    exact hfit.2.2

end Papers.arxiv_2612_50207
