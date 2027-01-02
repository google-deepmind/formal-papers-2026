/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FrobeniusSpectralLipschitz
public import Papers.arxiv_2612_50207.WhitenedLeadingDirection
public import Papers.arxiv_2612_50207.SampleCentering
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! # Perturbations of fitted ridge roots in Frobenius norm -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.Frobenius

/-- The Euclidean operator norm of a finite real matrix is bounded by its
Frobenius norm. The indices may be empty. -/
theorem realMatrix_opNorm_le_frobenius {r p : Type*} [Fintype r] [Fintype p] [DecidableEq p]
    (A : Matrix r p ℝ) : Matrix.instL2OpNormedAddCommGroup.norm A ≤ ‖A‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg z))).mp
  change ‖toLp 2 (A *ᵥ ofLp z)‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (ofLp z)

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Rows" d => Matrix (Fin n) (Fin d) ℝ

/-- Weyl's bound for every ordered fitted root at two data matrices and two
positive penalty pairs. No gap is required at either end. -/
theorem selectedRidgeRoot_frobenius_sub_le (S S' : Matrix I I ℝ)
    (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (k : Fin (Fintype.card I)) :
    |selectedRidgeRoot x y k S - selectedRidgeRoot x' y' k S'| ≤
      ‖whitenedRidgePencil S x y - whitenedRidgePencil S' x' y'‖ := by
  obtain ⟨F, hF, _⟩ := selectedWhitenedRidgeBasis_spec S hS hx hy
  obtain ⟨G, hG, _⟩ := selectedWhitenedRidgeBasis_spec S' hS' hx' hy'
  rw [← hF k, ← hG k]
  exact (F.root_sub_le_opNorm G k).trans (realMatrix_opNorm_le_frobenius _)

/-- At fixed penalties this compares the actual selected sample roots of two paired
datasets. The first index gives the fitted leading root, including at ties. -/
theorem empiricalRidgeRoot_frobenius_sub_le (X X' : Rows p) (Y Y' : Rows q)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin (Fintype.card I)) :
    let S := empiricalGram (fromCols X Y)
    let S' := empiricalGram (fromCols X' Y')
    |selectedRidgeRoot x y k S - selectedRidgeRoot x y k S'| ≤
      ‖whitenedRidgePencil S x y - whitenedRidgePencil S' x y‖ :=
  selectedRidgeRoot_frobenius_sub_le _ _ (empiricalGram_posSemidef _)
    (empiricalGram_posSemidef _) hx hy hx hy k

end Papers.arxiv_2612_50207
