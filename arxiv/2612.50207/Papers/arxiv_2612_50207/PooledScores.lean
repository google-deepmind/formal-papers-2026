/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExactDeletedScores
import Mathlib.Tactic

/-! # The full and deleted scores in the pooled covariance approximation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "design" r => viewData (observationColumns r) id

/-- Full fitted scores hᵢ, including the factor 1/√n. -/
noncomputable def fullLeadingScore (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr)
    (selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (empiricalGram Z)) i

/-- Held-out scores qᵢ for the deleted direction with full leading coefficient one. -/
noncomputable def rescaledDeletedScore (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr)
    (rescaledDeletedDirection dim x y Z i) i

/-- The four sample quadratic and cross forms in the first expression of eq:training-matrix. -/
noncomputable def trainingScoreCovariance (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let S := empiricalGram Z
  let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  !![a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a), a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b);
     b ⬝ᵥ (S.toBlocks₂₁ *ᵥ a), b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b)]

theorem sum_fullLeadingScore_normSq_le_one (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) : ∑ i, ‖fullLeadingScore dim x y Z i‖ ^ 2 ≤ 1 := by
  let S := empiricalGram Z
  let j := (0 : Fin 2).castLE dim
  obtain ⟨F,_,hw⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  apply sum_rowScore_normSq_le_one _ _ _ hx.le hy.le
  have h := F.orth j j
  simp only [hw j,eq_self,ite_true] at h
  exact h

/-- A rowwise bound with the full score norm, which can be summed without a factor n. -/
theorem rescaledDeletedScore_error_le (dim : 2 ≤ N) {x y γ B ε η : ℝ}
    (r : Fin n → EuclideanSpace ℝ I) (hi : allDeletedScoreIdentities dim x y r)
    (hb : exactDeletedCorrectionBounds dim x y γ B ε η r) (i : Fin n) :
    let h := fullLeadingScore dim x y (design r) i
    let A := (traceCorrectionMatrix dim x y (design r))⁻¹
    ‖rescaledDeletedScore dim x y (design r) i - toLp 2 (A *ᵥ ofLp h)‖ ≤ ε*‖h‖ := by
  intro h A
  let Q := (deletedRootCorrectionMatrix dim x y (design r) i)⁻¹
  have he : rescaledDeletedScore dim x y (design r) i = toLp 2 (Q *ᵥ ofLp h) :=
    congrArg (toLp 2) (hi i).2.2.2.2.2
  have hd : ‖Q-A‖ ≤ ε := (hb.2.2 i).2.2.2.2
  rw [he]
  change ‖toLp 2 (Q *ᵥ ofLp h - A *ᵥ ofLp h)‖ ≤ _
  rw [← sub_mulVec]
  exact ((Q-A).l2_opNorm_mulVec h).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

private theorem sum_score_product {a b : ℕ} (X : Matrix (Fin n) (Fin a) ℝ)
    (Y : Matrix (Fin n) (Fin b) ℝ) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    ∑ i, ((Real.sqrt n)⁻¹ * (X *ᵥ u) i) * ((Real.sqrt n)⁻¹ * (Y *ᵥ v) i) =
      u ⬝ᵥ (((n : ℝ)⁻¹ • (Xᵀ * Y)) *ᵥ v) := by
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,
    dotProduct_transpose_mulVec,dotProduct_comm (Y *ᵥ v)]
  change _ = (n : ℝ)⁻¹ * ∑ i, (X *ᵥ u) i * (Y *ᵥ v) i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ = (Real.sqrt n)⁻¹ ^ 2 * ((X *ᵥ u) i * (Y *ᵥ v) i) := by ring
    _ = _ := by rw [h]

/-- Summing full score outer products gives exactly the training covariance Vₙ. -/
theorem sum_fullLeadingScore_outer_eq_trainingScoreCovariance (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) :
    (∑ i, vecMulVec (ofLp (fullLeadingScore dim x y Z i)) (ofLp (fullLeadingScore dim x y Z i))) =
      trainingScoreCovariance dim x y Z := by
  let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (empiricalGram Z)
  let X := Z.submatrix id Sum.inl
  let Y := Z.submatrix id Sum.inr
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  ext j k
  simp only [Matrix.sum_apply, vecMulVec_apply, fullLeadingScore, rowScore_eq, ofLp_toLp]
  fin_cases j <;> fin_cases k
  · exact sum_score_product X X a a
  · exact sum_score_product X Y a b
  · exact sum_score_product Y X b a
  · exact sum_score_product Y Y b b

/-- At a positive leading root, the two penalized block energies both equal one half;
this gives the second expression for Vₙ in eq:training-matrix. -/
theorem trainingScoreCovariance_eq_of_pos_root (dim : 2 ≤ N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (Z : Matrix (Fin n) I ℝ) :
    let S := empiricalGram Z
    let j := (0 : Fin 2).castLE dim
    let s := selectedRidgeRoot x y j S
    let w := selectedRidgeDirection x y j S
    let a := w ∘ Sum.inl
    let b := w ∘ Sum.inr
    0 < s → trainingScoreCovariance dim x y Z =
      !![1/2 - x*‖toLp 2 a‖^2, s/2; s/2, 1/2 - y*‖toLp 2 b‖^2] := by
  intro S j s w a b hs
  let L := S.toBlocks₁₁ + x • 1
  let M := S.toBlocks₂₂ + y • 1
  have hS := empiricalGram_posSemidef Z
  obtain ⟨F,hr,hw⟩ := selectedRidgeBasis_spec S hS hx hy
  have he := F.eigen j
  rw [hr j,hw j] at he
  change ridgeCrossMatrix S *ᵥ w = s • (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ w) at he
  simp only [ridgeCrossMatrix,ridgeMatrix,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero] at he
  have hleft : S.toBlocks₁₂ *ᵥ b = s • (L *ᵥ a) := funext fun i ↦ congrFun he (Sum.inl i)
  have hright : S.toBlocks₂₁ *ᵥ a = s • (M *ᵥ b) := funext fun i ↦ congrFun he (Sum.inr i)
  have hnorm := F.orth j j
  simp only [hw j,eq_self,ite_true] at hnorm
  change w ⬝ᵥ (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ w) = 1 at hnorm
  rw [ridgeMatrix,fromBlocks_mulVec,dotProduct_block] at hnorm
  simp only [zero_mulVec,add_zero,zero_add] at hnorm
  change a ⬝ᵥ (L *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = 1 at hnorm
  have hsym : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i k
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl k)).symm
  have hc : b ⬝ᵥ (S.toBlocks₂₁ *ᵥ a) = a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) := by
    rw [hsym,dotProduct_transpose_mulVec]
  have hbal := hc
  rw [hright,hleft,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hbal
  have hab := mul_left_cancel₀ hs.ne' hbal
  have ha : a ⬝ᵥ (L *ᵥ a) = 1/2 := by linarith
  have hb : b ⬝ᵥ (M *ᵥ b) = 1/2 := by linarith
  have hxy : a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) = s/2 := by
    rw [hleft,dotProduct_smul,smul_eq_mul,ha]
    ring
  simp only [L, M, add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dot_self_eq_normSq] at ha hb
  change !![a ⬝ᵥ (S.toBlocks₁₁ *ᵥ a), a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b);
    b ⬝ᵥ (S.toBlocks₂₁ *ᵥ a), b ⬝ᵥ (S.toBlocks₂₂ *ᵥ b)] = _
  rw [hc,hxy,eq_sub_of_add_eq ha,eq_sub_of_add_eq hb]

end Papers.arxiv_2612_50207
