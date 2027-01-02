/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedLeadingDirection
public import Papers.arxiv_2612_50207.ShiftedLeadingInverse
public import Papers.arxiv_2612_50207.TraceCorrection
public import Papers.arxiv_2612_50207.LeadingAngleBound
import Mathlib.Tactic

/-! # The reduced inverse in the whitened eigenbasis -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "M" => Matrix I I ℝ
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)

/-- The shifted, whitened pencil in Appendix B.1. The leading projector restores
the eigenvalue on the one-dimensional nullspace of H − sI to one. -/
noncomputable def ridgeShiftedLeadingMatrix (S : M) (dim : 2 ≤ N) (x y : ℝ) : M :=
  whitenedRidgePencil S x y - selectedRidgeRoot x y (lead dim) S • 1 + ridgeLeadingProjector S dim x y

private theorem matrix_eq_sum_projectors {H A : M} (G : OrderedPencilBasis H 1) (c : Fin N → ℝ)
    (h : ∀ j, A *ᵥ G.basis j = c j • G.basis j) :
    A = ∑ j, c j • unitVectorProjector (G.basis j) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  conv_lhs => rw [← G.basis.sum_repr v]
  simp only [mulVec_sum, mulVec_smul, h, Matrix.sum_mulVec, smul_mulVec,
    unitVectorProjector_mulVec, G.repr_eq_dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _

private theorem reduced_eq_sandwich_of_basis_action (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 0 < leadingRidgeGap dim x y S)
    (G : OrderedPencilBasis (whitenedRidgePencil S x y) 1)
    (hr : ∀ j, G.root j = selectedRidgeRoot x y j S)
    (hw : ∀ j, ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ G.basis j =
      selectedRidgeDirection x y j S) (A : M)
    (hA : ∀ j, A *ᵥ G.basis j = (G.root j - G.root (lead dim))⁻¹ • G.basis j) :
    let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
    reducedRidgeInverse dim x y S = W * A * W := by
  intro W
  let k := lead dim
  let c (j : Fin N) := (G.root j - G.root k)⁻¹
  let f (j : Fin N) := c j • unitVectorProjector (selectedRidgeDirection x y j S)
  have hW : Wᵀ = W := by
    simpa only [W, ridgeWhitening, conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg ((ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)⁻¹)).posSemidef.isHermitian.eq
  change ∀ j, W *ᵥ G.basis j = selectedRidgeDirection x y j S at hw
  have hcong (j : Fin N) : W * unitVectorProjector (G.basis j) * W =
      unitVectorProjector (selectedRidgeDirection x y j S) := by
    calc
      _ = W * unitVectorProjector (G.basis j) * Wᵀ := by rw [hW]
      _ = _ := by simp only [unitVectorProjector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hw]
  have heq : W * A * W = ∑ j, f j := by
    rw [matrix_eq_sum_projectors G c hA]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hcong, f]
  have htail : ∑ j, f j = ∑ j : {j : Fin N // j ≠ k}, f j.val := by
    rw [← Finset.sum_subtype (Finset.univ.erase k)
      (fun j ↦ by simp : ∀ j : Fin N, j ∈ Finset.univ.erase k ↔ j ≠ k) f,
      ← Finset.sum_erase_add _ f (Finset.mem_univ k)]
    simp [f, c]
  rw [heq, htail]
  ext a b
  rw [reducedRidgeInverse_entry dim hx hy S hS hgap, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, c, hr, k, Matrix.smul_apply, smul_eq_mul, unitVectorProjector,
    vecMulVec_apply, div_eq_mul_inv]
  ring

private theorem shifted_eq_of_basis (S : M) (dim : 2 ≤ N) (x y : ℝ)
    (G : OrderedPencilBasis (whitenedRidgePencil S x y) 1)
    (hr : ∀ j, G.root j = selectedRidgeRoot x y j S)
    (hu : G.basis (lead dim) = whitenedLeadingDirection S dim x y) :
    ridgeShiftedLeadingMatrix S dim x y = G.shiftedLeadingMatrix dim := by
  simp only [ridgeShiftedLeadingMatrix, OrderedPencilBasis.shiftedLeadingMatrix,
    ridgeLeadingProjector, hr, hu]

/-- At a positive leading gap the shifted matrix is invertible. -/
theorem ridgeShiftedLeadingMatrix_isUnit (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 0 < leadingRidgeGap dim x y S) :
    IsUnit (ridgeShiftedLeadingMatrix S dim x y) := by
  obtain ⟨G, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [shifted_eq_of_basis S dim x y G hr hu]
  exact G.shiftedLeadingMatrix_isUnit dim hgap (by simp only [hr, leadingRidgeGap, le_refl])

/-- The shifted matrix is invertible exactly when the selected leading root is simple. -/
theorem ridgeShiftedLeadingMatrix_isUnit_iff (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsUnit (ridgeShiftedLeadingMatrix S dim x y) ↔ 0 < leadingRidgeGap dim x y S := by
  obtain ⟨G, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [shifted_eq_of_basis S dim x y G hr hu]
  simpa only [hr, leadingRidgeGap] using G.shiftedLeadingMatrix_isUnit_iff dim

/-- The inverse acts as the identity on the first direction and has absolute
weights at most 1/g on the rest of the orthonormal basis. -/
theorem ridgeShiftedLeadingMatrix_inv_opNorm_le (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y g : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖(ridgeShiftedLeadingMatrix S dim x y)⁻¹‖ ≤ max 1 (1/g) := by
  obtain ⟨G, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [shifted_eq_of_basis S dim x y G hr hu]
  exact G.shiftedLeadingMatrix_inv_opNorm_le dim hg (by simpa only [hr, leadingRidgeGap] using hgap)

/-- Subtracting the leading projector leaves only the reciprocal-gap weights. -/
theorem ridgeShiftedLeadingMatrix_inv_sub_projector_opNorm_le (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y g : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 < g)
    (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖(ridgeShiftedLeadingMatrix S dim x y)⁻¹ - ridgeLeadingProjector S dim x y‖ ≤ 1/g := by
  obtain ⟨G, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [shifted_eq_of_basis S dim x y G hr hu, ridgeLeadingProjector, ← hu]
  exact G.shiftedLeadingMatrix_inv_sub_projector_opNorm_le dim hg
    (by simpa only [hr, leadingRidgeGap] using hgap)

/-- The second root attains the reciprocal gap on the nonleading subspace.
The leading direction contributes the additional inverse eigenvalue one. -/
theorem ridgeShiftedLeadingMatrix_inv_opNorm_eq (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 0 < leadingRidgeGap dim x y S) :
    ‖(ridgeShiftedLeadingMatrix S dim x y)⁻¹‖ = max 1 (1 / leadingRidgeGap dim x y S) := by
  obtain ⟨G, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [shifted_eq_of_basis S dim x y G hr hu]
  simpa only [hr, leadingRidgeGap] using G.shiftedLeadingMatrix_inv_opNorm_eq dim
    (by simpa only [hr, leadingRidgeGap] using hgap)

/-- The whitened reduced inverse has norm equal to the reciprocal of the observed gap. -/
theorem ridgeShiftedLeadingMatrix_inv_sub_projector_opNorm_eq (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 0 < leadingRidgeGap dim x y S) :
    ‖(ridgeShiftedLeadingMatrix S dim x y)⁻¹ - ridgeLeadingProjector S dim x y‖ =
      1 / leadingRidgeGap dim x y S := by
  obtain ⟨G, hr, hu⟩ := exists_selectedWhitenedBasis S hS dim hx hy
  rw [shifted_eq_of_basis S dim x y G hr hu, ridgeLeadingProjector, ← hu]
  simpa only [hr, leadingRidgeGap] using G.shiftedLeadingMatrix_inv_sub_projector_opNorm_eq dim
    (by simpa only [hr, leadingRidgeGap] using hgap)

/-- Appendix B.1's resolvent formula holds for the reduced inverse used in the
normalized trace matrix, with the original fitted coefficient directions. -/
theorem reducedRidgeInverse_eq_whitened_sandwich (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 0 < leadingRidgeGap dim x y S) :
    let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
    reducedRidgeInverse dim x y S =
      W * ((ridgeShiftedLeadingMatrix S dim x y)⁻¹ - ridgeLeadingProjector S dim x y) * W := by
  obtain ⟨G, hr, hu, hw⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  have hu₀ : G.basis (lead dim) = whitenedLeadingDirection S dim x y := hu _
  apply reduced_eq_sandwich_of_basis_action S hS dim hx hy hgap G hr hw
  intro j
  have ho := G.orth (lead dim) j
  simp only [one_mulVec] at ho
  rw [sub_mulVec, shifted_eq_of_basis S dim x y G hr hu₀,
    G.shiftedLeadingMatrix_inv_mulVec_basis dim hgap (by simp only [hr, leadingRidgeGap, le_refl]),
    ridgeLeadingProjector, ← hu₀, unitVectorProjector_mulVec, ho]
  by_cases hj : j = lead dim
  · simp [hj]
  · simp [hj, Ne.symm hj]

end Papers.arxiv_2612_50207
