/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic

/-! # The Schur complement in observation coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

variable {r p q : ℕ}

/-- The ridge hat matrix of the second view, with penalty scaled by the Gram divisor. -/
noncomputable def ridgeHatMatrix (n : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ) (y : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Y*(Yᵀ*Y + ((n:ℝ)*y) • 1)⁻¹*Yᵀ

/-- The first-view Schur complement expressed as a signed quadratic form in its rows. -/
noncomputable def signedSampleSchur (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (t*x) • 1 + (n:ℝ)⁻¹ • (Xᵀ*(t • 1 - t⁻¹ • ridgeHatMatrix n Y y)*X)

/-- Eliminating the second-view coordinates of the shifted sample pencil gives the
signed quadratic form. The number of design rows may differ from the divisor `n`. -/
theorem samplePencil_schurComplement_eq_signedSampleSchur (n : ℕ)
    (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ) (x : ℝ)
    {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (hn : 0 < n) :
    let K := bulkShiftedPencil n (fromCols X Y) x y t
    K.toBlocks₁₁ - K.toBlocks₁₂*K.toBlocks₂₂⁻¹*K.toBlocks₂₁ =
      signedSampleSchur n X Y x y t := by
  intro K
  let a := (n:ℝ)⁻¹
  let M := Yᵀ*Y + ((n:ℝ)*y) • (1 : Matrix (Fin q) (Fin q) ℝ)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := inv_pos.mpr hn₀
  have hG : (Yᵀ*Y).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
  have hM : M.PosDef := PosDef.posSemidef_add hG (PosDef.one.smul (mul_pos hn₀ hy))
  have hD : t • (a • (Yᵀ*Y) + y • 1) = (t*a) • M := by
    rw [← smul_smul t a]
    congr 1
    simp only [M,smul_add,smul_smul]
    rw [show a*((n:ℝ)*y) = y by dsimp only [a]; field_simp [hn₀.ne']]
  have hK : K = fromBlocks (t • (a • (Xᵀ*X) + x • 1)) (-(a • (Xᵀ*Y)))
      (-(a • (Yᵀ*X))) ((t*a) • M) := by
    rw [← hD]
    simp only [K,bulkShiftedPencil,bulkGram,ridgeMatrix,ridgeCrossMatrix,transpose_fromCols,
      fromRows_mul_fromCols,fromBlocks_smul,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,smul_zero]
    ext (i|i) (j|j) <;> simp [fromBlocks,a]
  have hinv : ((t*a) • M)⁻¹ = (t*a)⁻¹ • M⁻¹ := by
    let := invertibleOfNonzero (mul_pos ht ha).ne'
    simpa only [invOf_eq_inv] using M.inv_smul (t*a) (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  rw [hK]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂]
  rw [hinv]
  simp only [Matrix.neg_mul,Matrix.mul_neg,signedSampleSchur,ridgeHatMatrix,
    ← show M = Yᵀ*Y + ((n:ℝ)*y) • (1 : Matrix (Fin q) (Fin q) ℝ) from rfl,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc,smul_sub,smul_add,smul_smul,← show a = (n:ℝ)⁻¹ from rfl]
  match_scalars <;> field_simp [ht.ne',ha.ne']

end Papers.arxiv_2612_50207
