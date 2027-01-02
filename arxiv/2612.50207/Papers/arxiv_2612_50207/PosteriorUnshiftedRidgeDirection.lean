/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CommonPenaltyShift
public import Papers.arxiv_2612_50207.PosteriorSecondRidgeRoot
import Mathlib.Tactic

/-! # Removing the posterior penalty shift in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The separately normalized oracle and shifted coefficient pairs differ by at most
`K |ε|` up to a common sign. Both constants can be chosen before the sample and its
dimensions. A penalty floor at the oracle pair suffices for a sufficiently small shift. -/
theorem empirical_oracle_commonShift_directions (ρ g M C ℓ : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hM : 0 < M) (hC : 0 < C) (hℓ : 0 < ℓ) :
    ∃ K > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n p q : ℕ}
      (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)),
      let S := empiricalGram Z
      let γx := (p : ℝ) / n
      let γy := (q : ℝ) / n
      let hK := posteriorOracleMatrix_isHermitian S (empiricalGram_posSemidef Z).isHermitian γx γy ρ
      let κ₁ := hK.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 1, by omega⟩
      let κ₂ := hK.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 2, by omega⟩
      let ε := (1 - ρ ^ 2) * κ₁ / ρ ^ 2
      let x := oracleRidgePenalty γx ρ
      let y := oracleRidgePenalty γy ρ
      let B' := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (x - ε) (y - ε)
      let k := (0 : Fin 2).castLE dim
      κ₁ + g ≤ κ₂ → B' ≤ M • 1 → ‖S‖ ≤ C → ℓ ≤ x → ℓ ≤ y → |ε| < η →
        normalizedBlocksWithin (selectedRidgeDirection x y k S)
          (selectedRidgeDirection (x - ε) (y - ε) k S) (K * |ε|) := by
  let d := (1 - ρ ^ 2) * g / (ρ * M)
  have hr : 0 < 1 - ρ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hd : 0 < d := div_pos (mul_pos hr hg) (mul_pos hρ hM)
  have hfloor : 0 < ℓ / 2 := by positivity
  obtain ⟨K, hK, η, hη, hpert⟩ :=
    exists_commonShift_normalizedDirections_bound C (ℓ / 2) d hC hfloor hd
  refine ⟨K, hK, min η (ℓ / 2), lt_min hη hfloor, ?_⟩
  intro n p q Z dim S γx γy hpost κ₁ κ₂ ε x y B' k hgap hBM hS hx hy hε
  have hsmall := lt_of_lt_of_le hε (min_le_right _ _)
  have hε' := (le_abs_self ε).trans hsmall.le
  have hx' : ℓ / 2 ≤ x - ε := by linarith
  have hy' : ℓ / 2 ≤ y - ε := by linarith
  have hpsd : S.PosSemidef := empiricalGram_posSemidef Z
  have hB : B'.PosDef := (posDef_and_inverse_norm_of_lower_bound B' hfloor
    (ridgeMatrix_lower_bound _ _ (hpsd.submatrix Sum.inl) (hpsd.submatrix Sum.inr) hx' hy')).1
  obtain ⟨hfirst, hsecond⟩ := empirical_shifted_ridge_root_gap Z ρ g M hρ hρ₁ hg hM dim
    hgap hB hBM
  have hridge : d ≤ leadingRidgeGap dim (x - ε) (y - ε) S := by
    unfold leadingRidgeGap
    change selectedRidgeRoot (x - ε) (y - ε) k S = ρ at hfirst
    change selectedRidgeRoot (x - ε) (y - ε) ((1 : Fin 2).castLE dim) S ≤ ρ - d at hsecond
    linarith only [hfirst, hsecond]
  exact hpert S dim x y ε hpsd hS hx' hy' (by linarith) (by linarith) hridge
    (lt_of_lt_of_le hε (min_le_left _ _))

end Papers.arxiv_2612_50207
