/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrderedPencil

/-! # Deterministic comparison of the full and deleted ridge roots

Appendix B.1 compares the two pencils using their respective leading subspaces.
All Gram matrices here retain the original divisor n after a deletion.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- Construct an ordered basis for the ridge pencil, also when S is singular. -/
noncomputable def orderedRidgeBasis (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) := by
  apply OrderedPencilBasis.ofPosDef
  · apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first
      | exact hS.isHermitian.apply _ _
      | simp [ridgeCrossMatrix]
  · exact (posDef_and_inverse_norm_of_lower_bound _ (lt_min hx hy)
      (ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr)
        (min_le_left x y) (min_le_right x y))).1

/-- The ordered list contains exactly the signed roots defined by the original pencil equation. -/
theorem isRidgeRoot_iff_exists_ordered_root (S : Matrix I I ℝ) {x y r : ℝ}
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)) :
    IsRidgeRoot S x y r ↔ ∃ k, F.root k = r := by
  constructor
  · rintro ⟨v, hv, he⟩
    let c := F.basis.repr v
    have hn : ∃ k, c k ≠ 0 := by
      by_contra! h
      apply hv
      apply F.basis.repr.injective
      ext k
      simpa [c] using h k
    obtain ⟨k, hk⟩ := hn
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    have hpart (A : Matrix I I ℝ) :
        F.basis k ⬝ᵥ (A *ᵥ v) = ∑ l, c l * (F.basis k ⬝ᵥ (A *ᵥ F.basis l)) := by
      conv_lhs => rw [← F.basis.sum_repr v]
      simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, c]
    have hb : F.basis k ⬝ᵥ (B *ᵥ v) = c k := by rw [hpart]; simp [B, F.orth, mul_ite]
    have hc : F.basis k ⬝ᵥ (ridgeCrossMatrix S *ᵥ v) = F.root k * c k := by
      rw [hpart]
      simp [F.eigen, dotProduct_smul, F.orth, mul_comm]
    rw [he, dotProduct_smul, smul_eq_mul, hb] at hc
    exact ⟨k, mul_right_cancel₀ hk hc.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨F.basis k, F.basis.ne_zero k, F.eigen k⟩

/-- The two trial spaces may come from any ordered eigenbases of the fitted pencils.
Index k denotes the (k+1)st root in decreasing order, including multiplicities. -/
theorem leaveOneOut_ordered_root_comparison (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin (Fintype.card I)) :
    let S := empiricalGram Z
    let S' := leaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
    let h := fun v ↦ rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i
    ∀ (F : OrderedPencilBasis (ridgeCrossMatrix S) B) (D : OrderedPencilBasis (ridgeCrossMatrix S') B'),
      let δ := ∑ a, ‖h (F.leading k a)‖^2
      let δ' := ∑ a, ‖h (D.leading k a)‖^2
      δ < 1 → F.root k - 2*δ/(1-δ) ≤ D.root k ∧ D.root k ≤ F.root k + 2*δ' := by
  intro S S' B B' h F D δ δ' hδ
  exact F.compare D k
    (leaveOneOut_rayleigh_on_full_span Z i hx hy (F.leading k) (F.leading_orth k) hδ)
    (leaveOneOut_rayleigh_on_deleted_span Z i hx hy (D.leading k) (D.leading_orth k))

/-- Concrete data version of the deterministic step in eq:deleted-roots. Both spectra
and both score sums are constructed from the data and the positive penalties. -/
theorem leaveOneOut_ordered_roots (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin (Fintype.card I)) :
    let F := orderedRidgeBasis (empiricalGram Z) (empiricalGram_posSemidef Z) hx hy
    let D := orderedRidgeBasis (leaveOneOutGram Z i)
      (retainedGram_posSemidef (Finset.univ.erase i) (fun j ↦ Z j.val) id) hx hy
    let h := fun v ↦ rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i
    let δ := ∑ a, ‖h (F.leading k a)‖^2
    let δ' := ∑ a, ‖h (D.leading k a)‖^2
    δ < 1 → F.root k - 2*δ/(1-δ) ≤ D.root k ∧ D.root k ≤ F.root k + 2*δ' := by
  intro F D
  exact leaveOneOut_ordered_root_comparison Z i hx hy k F D

end Papers.arxiv_2612_50207
