/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSchurDerivative
public import Papers.arxiv_2612_50207.RidgeHatContraction
import Mathlib.Tactic

/-! # Löwner bounds for the derivative of the sample Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder

private theorem transpose_congruence_mono {r p : ℕ} (X : Matrix (Fin r) (Fin p) ℝ)
    {A B : Matrix (Fin r) (Fin r) ℝ} (h : A ≤ B) : Xᵀ*A*X ≤ Xᵀ*B*X := by
  apply Matrix.le_iff.mpr
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same X

/-- On the whole interval t ≥ a > 0 the derivative is bounded below by xI.
A single bound on the first-view Gram matrix gives the upper bound throughout
the interval, since the ridge hat matrix lies between zero and the identity. -/
theorem signedSampleSchurDerivative_order {r p q : ℕ} (n : ℕ)
    (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ) (x : ℝ)
    {y a t M : ℝ} (hn : 0 < n) (hy : 0 < y) (ha : 0 < a) (hat : a ≤ t)
    (hGram : (n:ℝ)⁻¹ • (Xᵀ*X) ≤ M • 1) :
    x • 1 ≤ signedSampleSchurDerivative n X Y x y t ∧
    signedSampleSchurDerivative n X Y x y t ≤ (x+(1+(a^2)⁻¹)*M) • 1 := by
  let H := ridgeHatMatrix n Y y
  let D := 1 + (t^2)⁻¹ • H
  let c := 1 + (a^2)⁻¹
  obtain ⟨hH₀,hH₁⟩ := ridgeHatMatrix_nonneg_le_one n Y hn hy
  have hc : 0 ≤ c := add_nonneg zero_le_one (inv_nonneg.mpr (sq_nonneg _))
  have ht₀ : 0 ≤ (t^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hta : (t^2)⁻¹ ≤ (a^2)⁻¹ := inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hat 2)
  have hd₀ : 0 ≤ D := add_nonneg zero_le_one (smul_nonneg ht₀ hH₀)
  have hd₁ : D ≤ c • 1 := calc
    D ≤ 1 + (t^2)⁻¹ • 1 := add_le_add le_rfl (smul_le_smul_of_nonneg_left hH₁ ht₀)
    _ ≤ 1 + (a^2)⁻¹ • 1 := add_le_add le_rfl (smul_le_smul_of_nonneg_right hta zero_le_one)
    _ = c • 1 := by simp only [c,add_smul,one_smul]
  have hX₀ : 0 ≤ Xᵀ*D*X := by simpa using transpose_congruence_mono X hd₀
  have hX₁ : Xᵀ*D*X ≤ c • (Xᵀ*X) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using transpose_congruence_mono X hd₁
  have hn' : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  change x • 1 ≤ x • 1 + (n:ℝ)⁻¹ • (Xᵀ*D*X) ∧
    x • 1 + (n:ℝ)⁻¹ • (Xᵀ*D*X) ≤ (x+c*M) • 1
  refine ⟨le_add_of_nonneg_right (smul_nonneg hn' hX₀), ?_⟩
  have hs : (n:ℝ)⁻¹ • (Xᵀ*D*X) ≤ c • ((n:ℝ)⁻¹ • (Xᵀ*X)) := by
    simpa only [smul_comm (n:ℝ)⁻¹ c] using smul_le_smul_of_nonneg_left hX₁ hn'
  rw [add_smul, ← smul_smul]
  exact add_le_add le_rfl (hs.trans (smul_le_smul_of_nonneg_left hGram hc))

end Papers.arxiv_2612_50207
