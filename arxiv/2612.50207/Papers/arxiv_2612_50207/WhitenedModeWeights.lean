/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedPencilProducts
public import Papers.arxiv_2612_50207.WhitenedTraceWeights
public import Papers.arxiv_2612_50207.EdgeModeWeights
import Mathlib.Tactic

/-! # Score covariance as three quadratic forms in whitened coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem whitened_bilinear {p q : ℕ} (U : Matrix (Fin p) (Fin p) ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin q) (Fin q) ℝ) (hU : Uᵀ = U)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    (U *ᵥ a) ⬝ᵥ (T *ᵥ (V *ᵥ b)) = a ⬝ᵥ ((U*T*V) *ᵥ b) := by
  rw [dotProduct_comm (U *ᵥ a), ← dotProduct_transpose_mulVec, hU, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

/-- For any vector in the whitened coordinates, the two variances and the covariance
of its empirical scores are the quadratic forms of the three symmetric weights.
No eigenvalue simplicity or normalization of the vector is required. -/
theorem edgeModeWeight_eq_whitenedWeight_quadratics
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : I → ℝ) :
    let S := empiricalGram (fromCols X Y)
    let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
    let A := ridgeWhitenedSample X x
    let B := ridgeWhitenedSample Y y
    let c := v ⬝ᵥ (whitenedWeightXY A B *ᵥ v)
    SphericalDesign.edgeModeWeight S (W *ᵥ v) =
      (!![v ⬝ᵥ (whitenedWeightXX A q *ᵥ v), c; c, v ⬝ᵥ (whitenedWeightYY p B *ᵥ v)] : Two) := by
  intro S W A B c
  let U := CFC.sqrt ((empiricalGram X + x • 1)⁻¹)
  let V := CFC.sqrt ((empiricalGram Y + y • 1)⁻¹)
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  have hU : Uᵀ = U := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hV : Vᵀ = V := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hS := empiricalGram_fromCols_eq_blocks X Y
  have hW : W = fromBlocks U 0 0 V := by
    dsimp only [W, S]
    rw [hS, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
    exact ridgeWhitening_eq_fromBlocks _ _ (empiricalGram_posSemidef X)
      (empiricalGram_posSemidef Y) hx hy
  have hleft : (W *ᵥ v) ∘ Sum.inl = U *ᵥ a := by simp [hW, fromBlocks_mulVec, a]
  have hright : (W *ᵥ v) ∘ Sum.inr = V *ᵥ b := by simp [hW, fromBlocks_mulVec, b]
  have hxx : v ⬝ᵥ (whitenedWeightXX A q *ᵥ v) = a ⬝ᵥ ((Aᵀ*A) *ᵥ a) := by
    rw [dotProduct_block]
    simp [whitenedWeightXX, fromBlocks_mulVec, a]
  have hyy : v ⬝ᵥ (whitenedWeightYY p B *ᵥ v) = b ⬝ᵥ ((Bᵀ*B) *ᵥ b) := by
    rw [dotProduct_block]
    simp [whitenedWeightYY, fromBlocks_mulVec, b]
  have hxy : c = a ⬝ᵥ ((Aᵀ*B) *ᵥ b) := by
    have hswap : b ⬝ᵥ ((Bᵀ*A) *ᵥ a) = a ⬝ᵥ ((Aᵀ*B) *ᵥ b) := by
      simpa only [transpose_mul, transpose_transpose] using dotProduct_transpose_mulVec (Aᵀ*B) b a
    dsimp only [c, whitenedWeightXY]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_block]
    simp [ridgeDataDilation, fromBlocks_mulVec, a, b]
    rw [hswap]
    ring
  rw [SphericalDesign.edgeModeWeight, hleft, hright, hxx, hyy, hxy]
  dsimp only [S, scoreCovariance]
  rw [hS, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂]
  rw [whitened_bilinear _ _ _ hU, whitened_bilinear _ _ _ hU, whitened_bilinear _ _ _ hV]
  simp only [A, B, ridgeWhitenedSample_transpose_mul, U, V, empiricalGram]

end Papers.arxiv_2612_50207
