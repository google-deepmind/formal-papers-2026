/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingResolventOrder
public import Papers.arxiv_2612_50207.GaussianUniformScoreVariances

/-! # Exterior resolvent bound for a fitted ridge direction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder

/-- Above the largest ridge root, the inverse shifted pencil bounds the outer
product of every leading direction normalized in the ridge metric. -/
theorem IsNormalizedLeadingRidgeDirection.resolvent_bound {p q : ℕ}
    {S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hS : S.PosSemidef)
    {dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)} {z : ℝ × ℝ} {w : Fin p ⊕ Fin q → ℝ}
    (hw : IsNormalizedLeadingRidgeDirection S dim z w) (hx : 0 < z.1) (hy : 0 < z.2)
    {t : ℝ} (ht : selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S < t) :
    let s := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S
    let H := t • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2 - ridgeCrossMatrix S
    H.PosDef ∧ vecMulVec w w ≤ (t - s) • H⁻¹ := by
  intro s H
  let j := (0 : Fin 2).castLE dim
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have d : 0 < Fintype.card (Fin p ⊕ Fin q) := by omega
  have hs : F.root ⟨0, d⟩ = s := hr j
  have ht' : F.root ⟨0, d⟩ < t := hs.trans_lt ht
  have he : ridgeCrossMatrix S *ᵥ w =
      F.root ⟨0, d⟩ • (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2 *ᵥ w) := by
    rw [hs]
    exact hw.2
  exact ⟨F.exterior_shift_posDef d ht', by
    simpa only [hs] using F.leading_outer_le_scaled_inverse d ht' hw.1 he⟩

end Papers.arxiv_2612_50207
