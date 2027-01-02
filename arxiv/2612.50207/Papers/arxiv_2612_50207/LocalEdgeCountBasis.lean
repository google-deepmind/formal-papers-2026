/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncation
public import Papers.arxiv_2612_50207.MeasurableRidgeBasis

/-! # The local edge count in an arbitrary ordered ridge eigenbasis -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

/-- The local count and the distance from its center to the leading root depend only on
the ordered roots, including multiplicities, for every choice of ordered ridge eigenbasis. -/
theorem OrderedPencilBasis.hasLocalEdgeCount_iff_selected {p q : ℕ}
    {S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} {x y : ℝ}
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y) (dim : 0 < Fintype.card (Fin p ⊕ Fin q))
    (n : ℕ) (η R₀ b C E : ℝ) :
    HasLocalEdgeCount n F.root (F.root ⟨0, dim⟩) η R₀ b C E ↔
      HasLocalEdgeCount n (fun j ↦ selectedRidgeRoot x y j S)
        (selectedRidgeRoot x y ⟨0, dim⟩ S) η R₀ b C E := by
  obtain ⟨D, hD, _⟩ := selectedRidgeBasis_spec S hS hx hy
  rw [(F.root_eq D).trans (funext hD)]

end Papers.arxiv_2612_50207
