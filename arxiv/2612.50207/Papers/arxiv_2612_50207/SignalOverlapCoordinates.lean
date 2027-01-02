/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalRestoredPencil
public import Papers.arxiv_2612_50207.SphericalScoreVariances

/-! # The two signal coordinates of the fitted coefficient vector -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

variable {p q : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)

private theorem first_coordinate {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (u a : Fin (d+1) → ℝ) (hA : Aᵀ * A = 1) (hu : Aᵀ *ᵥ u = Pi.single 0 1) :
    (Aᵀ *ᵥ a) 0 = u ⬝ᵥ a := by
  have hcol : A.col 0 = u := by
    rw [← mulVec_single_one, ← hu, mulVec_mulVec, mul_eq_one_comm.mp hA, one_mulVec]
  change A.col 0 ⬝ᵥ a = u ⬝ᵥ a
  rw [hcol]

/-- The first two coordinates after rotating the population directions onto the
coordinate axes and reordering the views are the two signed signal overlaps. -/
theorem signal_overlap_coordinates (A : Matrix X X ℝ) (B : Matrix Y Y ℝ)
    (u : X → ℝ) (v : Y → ℝ) (w : X ⊕ Y → ℝ) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1) :
    let l := fun i : Fin 2 ↦ ((frame A B)ᵀ *ᵥ w) (order p q (Sum.inl i))
    l 0 = u ⬝ᵥ (w ∘ Sum.inl) ∧ l 1 = v ⬝ᵥ (w ∘ Sum.inr) := by
  change ((frame A B)ᵀ *ᵥ w) (Sum.inl 0) = _ ∧ ((frame A B)ᵀ *ᵥ w) (Sum.inr 0) = _
  simpa only [frame, fromBlocks_transpose, transpose_zero, fromBlocks_mulVec, zero_mulVec,
    add_zero, zero_add, Sum.elim_inl, Sum.elim_inr] using
    And.intro (first_coordinate A u (w ∘ Sum.inl) hA hu)
      (first_coordinate B v (w ∘ Sum.inr) hB hv)

/-- In the spherical one-pair model, the fresh-score covariance is the population
correlation times the product of the two signed signal overlaps. -/
theorem scoreCovariance_offDiagonal (ρ : ℝ) (u : X → ℝ) (v : Y → ℝ) (w : X ⊕ Y → ℝ) :
    let H := covariance ρ u v
    let M := scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    M 0 1 = ρ * (u ⬝ᵥ (w ∘ Sum.inl)) * (v ⬝ᵥ (w ∘ Sum.inr)) ∧
      M 1 0 = ρ * (u ⬝ᵥ (w ∘ Sum.inl)) * (v ⬝ᵥ (w ∘ Sum.inr)) := by
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have h : a ⬝ᵥ ((ρ • vecMulVec u v) *ᵥ b) = ρ * (u ⬝ᵥ a) * (v ⬝ᵥ b) := by
    rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_comm a u]
    change ρ * ((u ⬝ᵥ a) * (v ⬝ᵥ b)) = _
    ring
  exact ⟨h, h⟩

end Papers.arxiv_2612_50207.SphericalDesign
