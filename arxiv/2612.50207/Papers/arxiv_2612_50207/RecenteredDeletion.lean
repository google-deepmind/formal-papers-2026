/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedRayleigh
import Mathlib.Tactic

/-! # Recomputing the sample means after deleting one observation (Appendix D.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
variable {n p q : ℕ} {ι : Type*}

/-- Coordinate means of the retained observations. -/
noncomputable def retainedRowMean (Z : Matrix (Fin n) ι ℝ) (i : Fin n) (a : ι) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, Z j a

/-- Gram matrix of the retained, recentered observations, with the original divisor `n`. -/
noncomputable def recenteredLeaveOneOutGram (Z : Matrix (Fin n) ι ℝ) (i : Fin n) :
    Matrix ι ι ℝ :=
  leaveOneOutGram (Matrix.of fun j a ↦ Z j a - retainedRowMean Z i a) i

/-- The shift from the full mean to the retained mean is the same for every row. -/
theorem residual_recenter_after_deletion (hn : 1 < n) (Z : Matrix (Fin n) ι ℝ)
    (i j : Fin n) (a : ι) :
    Z j a - retainedRowMean Z i a =
      (sampleCenter n * Z) j a + (sampleCenter n * Z) i a / ((n : ℝ) - 1) := by
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  simp only [retainedRowMean, Finset.sum_erase_eq_sub (Finset.mem_univ i), sampleCenter_mul_apply]
  field_simp [ne_of_gt (by linarith : 0 < (n : ℝ)), ne_of_gt (by linarith : 0 < (n : ℝ)-1)]
  ring

/-- The omitted observation scored with retained means has factor `n/(n−1)`. -/
theorem heldOutResidual_eq_smul_centered (hn : 1 < n) (Z : Matrix (Fin n) ι ℝ)
    (i : Fin n) (a : ι) :
    Z i a - retainedRowMean Z i a = (n : ℝ)/((n : ℝ)-1) * (sampleCenter n * Z) i a := by
  rw [residual_recenter_after_deletion hn]
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  field_simp [ne_of_gt (by linarith : 0 < (n : ℝ)-1)]
  ring

/-- Deleting and recentering removes one outer product with coefficient `1/(n−1)`. -/
theorem recenteredLeaveOneOutGram_apply (hn : 1 < n) (Z : Matrix (Fin n) ι ℝ)
    (i : Fin n) (a b : ι) :
    let Y := sampleCenter n * Z
    recenteredLeaveOneOutGram Z i a b =
      empiricalGram Y a b - ((n : ℝ)-1)⁻¹ * (Y i a * Y i b) := by
  intro Y
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hm0 : (n : ℝ)-1 ≠ 0 := by linarith
  have hsum (k : ι) : ∑ j, Y j k = 0 := by
    simp [Y, sampleCenter_mul_apply, Finset.sum_sub_distrib, hn0]
  let d (k : ι) := Y i k / ((n : ℝ)-1)
  have hrow (j : Fin n) (k : ι) : Z j k - retainedRowMean Z i k = Y j k + d k :=
    residual_recenter_after_deletion hn Z i j k
  rw [recenteredLeaveOneOutGram, leaveOneOutGram_apply]
  simp only [empiricalGram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, hrow]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hsum, zero_mul, mul_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [d]
  field_simp [hn0, hm0]
  ring

local notation "I" => Fin p ⊕ Fin q

/-- The two columns of the centered deletion update in Appendix D.2. -/
noncomputable def recenteredDeletionMatrix (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    Matrix I (Fin 2) ℝ :=
  let Y := sampleCenter n * Z
  ((Real.sqrt ((n : ℝ)-1))⁻¹ • scoreMap (Y i ∘ Sum.inl) (Y i ∘ Sum.inr))ᵀ

/-- Relation to the known-mean deletion matrix evaluated on the same centered observations. -/
theorem recenteredDeletionMatrix_eq_smul (hn : 1 < n) (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    let Y := sampleCenter n * Z
    recenteredDeletionMatrix Z i = Real.sqrt ((n : ℝ)/((n : ℝ)-1)) •
      rowDeletionMatrix (Y.submatrix id Sum.inl) (Y.submatrix id Sum.inr) i := by
  intro Y
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have hroot : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  ext a k
  change (Real.sqrt ((n : ℝ)-1))⁻¹ * _ = _ * ((Real.sqrt (n : ℝ))⁻¹ * _)
  rw [Real.sqrt_div (by positivity)]
  field_simp
  rfl

/-- Both pencil matrices after deleting and recentering, including unchanged ridge penalties. -/
theorem recenteredLeaveOneOut_pencil_eq_sub (hn : 1 < n) (Z : Matrix (Fin n) I ℝ)
    (i : Fin n) (x y : ℝ) :
    let S := empiricalGram (sampleCenter n * Z)
    let S' := recenteredLeaveOneOutGram Z i
    let U := recenteredDeletionMatrix Z i
    ridgeCrossMatrix S' = ridgeCrossMatrix S - U * scoreExchange * Uᵀ ∧
      ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y =
        ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - U * Uᵀ := by
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have hscale (a b : ℝ) : ((Real.sqrt ((n : ℝ)-1))⁻¹ * a) *
      ((Real.sqrt ((n : ℝ)-1))⁻¹ * b) = ((n : ℝ)-1)⁻¹ * (a*b) := by
    calc
      _ = (Real.sqrt ((n : ℝ)-1))⁻¹ ^ 2 * (a*b) := by ring
      _ = _ := by rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hU (a : I) (k : Fin 2) :
      recenteredDeletionMatrix Z i a k = (Real.sqrt ((n : ℝ)-1))⁻¹ *
        scoreMap ((sampleCenter n * Z) i ∘ Sum.inl) ((sampleCenter n * Z) i ∘ Sum.inr) k a := rfl
  constructor <;> ext (a|a) (b|b) <;>
    simp [ridgeCrossMatrix, ridgeMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
      hU, scoreMap, Matrix.mul_apply, Fin.sum_univ_two, scoreExchange, recenteredLeaveOneOutGram_apply hn,
      hscale] <;> ring

/-- Each difference factors through the two columns of the deletion matrix. -/
theorem recenteredLeaveOneOut_pencil_rank_le_two (hn : 1 < n) (Z : Matrix (Fin n) I ℝ)
    (i : Fin n) (x y : ℝ) :
    let S := empiricalGram (sampleCenter n * Z)
    let T := recenteredLeaveOneOutGram Z i
    (ridgeCrossMatrix S - ridgeCrossMatrix T).rank ≤ 2 ∧
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y -
        ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y).rank ≤ 2 := by
  intro S T
  obtain ⟨hC, hB⟩ := recenteredLeaveOneOut_pencil_eq_sub hn Z i x y
  let U := recenteredDeletionMatrix Z i
  have hU : U.rank ≤ 2 := by simpa using U.rank_le_card_width
  rw [hC, hB, sub_sub_cancel, sub_sub_cancel]
  exact ⟨(rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans hU),
    (rank_mul_le_left ..).trans hU⟩

end Papers.arxiv_2612_50207
