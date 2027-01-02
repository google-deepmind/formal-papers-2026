/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PenaltyRootPerturbation
public import Papers.arxiv_2612_50207.RankOneProjector

/-! # Leading direction and orthogonal projector of the whitened ridge pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "M" => Matrix I I ℝ
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)

/-- For a selected generalized eigenvector w, the corresponding Euclidean eigenvector
is WBw, where B is the ridge metric and W its inverse square root. -/
noncomputable def whitenedRidgeDirection (S : M) (x y : ℝ) (k : Fin N) : I → ℝ :=
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  (W * B) *ᵥ selectedRidgeDirection x y k S

/-- The Euclidean eigenvector of H corresponding to the fitted leading direction. -/
noncomputable def whitenedLeadingDirection (S : M) (dim : 2 ≤ N) (x y : ℝ) : I → ℝ :=
  whitenedRidgeDirection S x y (lead dim)

/-- The orthogonal projector onto the line of the leading whitened direction. -/
noncomputable def ridgeLeadingProjector (S : M) (dim : 2 ≤ N) (x y : ℝ) : M :=
  unitVectorProjector (whitenedLeadingDirection S dim x y)

/-- The selected Euclidean direction is the positive square root of the ridge metric
applied to the selected generalized eigenvector. -/
theorem whitenedRidgeDirection_eq_sqrt_mulVec (S : M) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin N) :
    whitenedRidgeDirection S x y k =
      CFC.sqrt (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) *ᵥ selectedRidgeDirection x y k S := by
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  obtain ⟨F, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hb : B.PosDef := F.metric_pos
  have hs := (CFC.isUnit_sqrt_iff B hb.posSemidef.nonneg).2 hb.isUnit
  have h : CFC.sqrt B⁻¹ * B = CFC.sqrt B := by
    calc
      _ = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B) := by
        rw [hb.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg]
      _ = _ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((CFC.sqrt B).isUnit_iff_isUnit_det.mp hs),
          one_mul]
  exact congrArg (fun A ↦ A *ᵥ selectedRidgeDirection x y k S) h

/-- Transporting the fitted directions preserves the order of the roots and gives
an orthonormal eigenbasis for H. The inverse transformation recovers each ridge direction. -/
theorem selectedWhitenedRidgeBasis_spec (S : M) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ G : OrderedPencilBasis (whitenedRidgePencil S x y) 1,
      (∀ k, G.root k = selectedRidgeRoot x y k S) ∧
      (∀ k, G.basis k = whitenedRidgeDirection S x y k) ∧
      ∀ k, ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ G.basis k =
        selectedRidgeDirection x y k S := by
  obtain ⟨F, hF, hv⟩ := selectedRidgeBasis_spec S hS hx hy
  obtain ⟨G, hG, hu, hw⟩ := F.exists_whitened_with_basis
  exact ⟨G, fun k ↦ (congrFun hG k).trans (hF k),
    fun k ↦ (hu k).trans (by rw [hv k]; rfl), fun k ↦ (hw k).trans (hv k)⟩

/-- The top member of a whitened ordered eigenbasis agrees with the selected fitted direction
after transformation to Euclidean coordinates. -/
theorem exists_selectedWhitenedBasis (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ G : OrderedPencilBasis (whitenedRidgePencil S x y) 1,
      (∀ k, G.root k = selectedRidgeRoot x y k S) ∧
      G.basis (lead dim) = whitenedLeadingDirection S dim x y := by
  obtain ⟨G, hr, hu, _⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  exact ⟨G, hr, hu (lead dim)⟩

/-- Applying W to the leading unit eigenvector of H gives the original fitted ridge direction. -/
theorem ridgeWhitening_mulVec_whitenedLeadingDirection (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ whitenedLeadingDirection S dim x y =
      selectedRidgeDirection x y (lead dim) S := by
  obtain ⟨G, _, hu, hw⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  simpa only [hu, whitenedLeadingDirection] using hw (lead dim)

/-- On the selected orthonormal eigenbasis, P acts as one on the leading vector and
zero on each complementary vector. -/
theorem ridgeLeadingProjector_mulVec_whitenedRidgeDirection (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin N) :
    ridgeLeadingProjector S dim x y *ᵥ whitenedRidgeDirection S x y k =
      if (lead dim) = k then whitenedLeadingDirection S dim x y else 0 := by
  obtain ⟨G, _, hu, _⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  have h := G.orth (lead dim) k
  simp only [one_mulVec] at h
  rw [ridgeLeadingProjector, unitVectorProjector_mulVec, whitenedLeadingDirection,
    ← hu (lead dim), ← hu k, h]
  split <;> simp

end Papers.arxiv_2612_50207
