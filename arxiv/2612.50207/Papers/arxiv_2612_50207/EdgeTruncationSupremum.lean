/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SelectedEdgeTruncation

/-! # The supremum over exterior evaluation levels in Lemma C.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set SphericalDesign
open scoped Matrix.Norms.L2Operator

/-- The pointwise operator norm bound for every ordered basis is equivalent to
the supremum bound of equation (sm-tail), with the same constant at ties. -/
theorem hasUniformEdgeTruncation_iff_sup {n p q : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card (Fin p ⊕ Fin q)) (τ η b : ℝ) :
    HasUniformEdgeTruncation n S x y dim τ η b ↔
      ∀ F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y),
        let s := F.root ⟨0,dim⟩
        let values := smoothedEdgeTailNorms n F.root (fun j ↦ edgeModeWeight S (F.basis j)) s τ η
        BddAbove values ∧ sSup values ≤ b := by
  constructor
  · intro h F s values
    have upper : b ∈ upperBounds values := by
      rintro _ ⟨t,ht,rfl⟩
      exact h F t ht
    have ne : values.Nonempty := ⟨_,s,le_rfl,rfl⟩
    exact ⟨⟨b,upper⟩,csSup_le ne upper⟩
  · intro h F t ht
    have hb := h F
    exact (le_csSup hb.1 ⟨t,ht,rfl⟩).trans hb.2

end Papers.arxiv_2612_50207
