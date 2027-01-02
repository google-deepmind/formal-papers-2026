/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CoefficientOuterPerturbation
public import Papers.arxiv_2612_50207.PenaltyShiftBlockNormalization
import Mathlib.Tactic

/-! # Removing a common shift from the two ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)

/-- An explicit common-sign bound for the two fitted directions, before and after
normalizing each block. Only the shifted pencil needs a gap. -/
theorem commonShift_directions_bound (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card I) {C ℓ d x y ε : ℝ}
    (hC : 0 < C) (hS' : ‖S‖ ≤ C) (hℓ : 0 < ℓ) (hd : 0 < d)
    (hxs : ℓ ≤ x - ε) (hys : ℓ ≤ y - ε) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hgap : d ≤ leadingRidgeGap dim (x - ε) (y - ε) S) :
    let m := d / (4 * C * √(1 / ℓ))
    let A := (2 / m) * coefficientOuterLipschitzBound C ℓ d
    A * |ε| < m →
      commonSignDirectionsWithin (selectedRidgeDirection x y (lead dim) S)
        (selectedRidgeDirection (x - ε) (y - ε) (lead dim) S)
        (A * |ε|) (((2 / m) * A) * |ε|) := by
  intro m A hsmall
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨hL, hR⟩ := leadingDirection_block_norm_floor S hS dim hxs hys hℓ hC hS' hgap
  have hout := ridgeCoefficientOuter_sub_opNorm_le_penalty S hS dim hS' hd hℓ hxs hys hx hy hgap
  rw [show x - ε - x = -ε by ring, show y - ε - y = -ε by ring, abs_neg, max_self] at hout
  have h := commonSignDirectionsWithin_of_outer_bound
    (selectedRidgeDirection x y (lead dim) S)
    (selectedRidgeDirection (x - ε) (y - ε) (lead dim) S)
    (δ := coefficientOuterLipschitzBound C ℓ d * |ε|)
    hm (by simpa only [A, mul_assoc] using hsmall) hL hR hout
  simpa only [A, mul_assoc] using h

/-- Under fixed norm, penalty, and gap bounds, the radius and Lipschitz constant
for the block-normalized directions are uniform in the data and dimensions. -/
theorem exists_commonShift_normalizedDirections_bound (C ℓ d : ℝ)
    (hC : 0 < C) (hℓ : 0 < ℓ) (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {p q : ℕ}
      (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
      (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (x y ε : ℝ),
      S.PosSemidef → ‖S‖ ≤ C → ℓ ≤ x - ε → ℓ ≤ y - ε → ℓ ≤ x → ℓ ≤ y →
      d ≤ leadingRidgeGap dim (x - ε) (y - ε) S → |ε| < η →
      normalizedBlocksWithin (selectedRidgeDirection x y (lead dim) S)
        (selectedRidgeDirection (x - ε) (y - ε) (lead dim) S) (K * |ε|) := by
  let m := d / (4 * C * √(1 / ℓ))
  let A := (2 / m) * coefficientOuterLipschitzBound C ℓ d
  have hm : 0 < m := by dsimp [m]; positivity
  have hA : 0 < A := by dsimp [A, coefficientOuterLipschitzBound]; positivity
  refine ⟨(2 / m) * A, by positivity, m / A, div_pos hm hA, ?_⟩
  intro p q S dim x y ε hS hS' hxs hys hx hy hgap hε
  have hsmall : A * |ε| < m := by simpa only [mul_comm] using (lt_div_iff₀ hA).mp hε
  obtain ⟨hv, hw, hs⟩ :=
    commonShift_directions_bound S hS dim hC hS' hℓ hd hxs hys hx hy hgap hsmall
  exact ⟨hv, hw, hs.elim (fun h ↦ (min_le_left _ _).trans h.2)
    (fun h ↦ (min_le_right _ _).trans h.2)⟩

end Papers.arxiv_2612_50207
