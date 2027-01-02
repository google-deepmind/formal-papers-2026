/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedWeightOperator
public import Papers.arxiv_2612_50207.PenaltyTraceFactor
public import Papers.arxiv_2612_50207.RidgeWhiteningBounds
import Mathlib.Tactic

/-! # Variation of the whitened pencil and trace weights with the ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "Rows" d => Matrix (Fin n) (Fin d) ℝ

/-- A cross product changes by at most the sum of the two factor changes when
the retained factors are contractions in Euclidean operator norm. -/
theorem whitenedProduct_opNorm_sub_le (A A' : Rows p) (B B' : Rows q)
    (hA' : ‖A'‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖Aᵀ*B-A'ᵀ*B'‖ ≤ ‖A-A'‖ + ‖B-B'‖ := by
  have eqn : Aᵀ*B-A'ᵀ*B' = (A-A')ᵀ*B + A'ᵀ*(B-B') := by
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have normt {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose M
  rw [eqn]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (l2_opNorm_mul ..).trans
    rw [normt]
    exact mul_le_of_le_one_right (norm_nonneg _) hB
  · apply (l2_opNorm_mul ..).trans
    rw [normt]
    exact mul_le_of_le_one_left (norm_nonneg _) hA'

/-- At fixed data the whitened pencil and both marginal trace weights vary by
at most the maximum coordinate change in the penalties divided by their common
positive floor. The cross weight has half this bound. -/
theorem whitenedSamplePencilWeights_penalty_sub_le (X : Rows p) (Y : Rows q)
    (z z' : ℝ × ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hx : ℓ ≤ z.1) (hy : ℓ ≤ z.2) (hx' : ℓ ≤ z'.1) (hy' : ℓ ≤ z'.2) :
    let A := ridgeWhitenedSample X z.1
    let A' := ridgeWhitenedSample X z'.1
    let B := ridgeWhitenedSample Y z.2
    let B' := ridgeWhitenedSample Y z'.2
    let H := fun u : ℝ × ℝ ↦ whitenedRidgePencil (empiricalGram (fromCols X Y)) u.1 u.2
    let d := dist z z'/ℓ
    ‖H z-H z'‖ ≤ d ∧ ‖whitenedWeightXX A q-whitenedWeightXX A' q‖ ≤ d ∧
      ‖whitenedWeightYY p B-whitenedWeightYY p B'‖ ≤ d ∧
      ‖whitenedWeightXY A B-whitenedWeightXY A' B'‖ ≤ d/2 := by
  intro A A' B B' H d
  have hxmax : |z.1-z'.1| ≤ dist z z' := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left ..
  have hymax : |z.2-z'.2| ≤ dist z z' := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right ..
  have ha : ‖A-A'‖ ≤ d/2 := (ridgeWhitenedSample_penalty_sub_le X hℓ hx hx').trans
    ((div_le_div_of_nonneg_right hxmax (by positivity : 0 ≤ 2*ℓ)).trans_eq (by dsimp [d]; ring))
  have hb : ‖B-B'‖ ≤ d/2 := (ridgeWhitenedSample_penalty_sub_le Y hℓ hy hy').trans
    ((div_le_div_of_nonneg_right hymax (by positivity : 0 ≤ 2*ℓ)).trans_eq (by dsimp [d]; ring))
  have ha₀ := ridgeWhitenedSample_opNorm_le_one X (hℓ.trans_le hx)
  have ha₁ := ridgeWhitenedSample_opNorm_le_one X (hℓ.trans_le hx')
  have hb₀ := ridgeWhitenedSample_opNorm_le_one Y (hℓ.trans_le hy)
  have hb₁ := ridgeWhitenedSample_opNorm_le_one Y (hℓ.trans_le hy')
  have hd₀ : 0 ≤ d := div_nonneg dist_nonneg hℓ.le
  have hxy := (whitenedProduct_opNorm_sub_le A A' B B' ha₁ hb₀).trans
    (show ‖A-A'‖+‖B-B'‖ ≤ d by linarith only [ha,hb])
  have hxx := (whitenedProduct_opNorm_sub_le A A' A A' ha₁ ha₀).trans
    (show ‖A-A'‖+‖A-A'‖ ≤ d by linarith only [ha])
  have hyy := (whitenedProduct_opNorm_sub_le B B' B B' hb₁ hb₀).trans
    (show ‖B-B'‖+‖B-B'‖ ≤ d by linarith only [hb])
  have he : ridgeDataDilation (Aᵀ*B) - ridgeDataDilation (A'ᵀ*B') =
      ridgeDataDilation (Aᵀ*B - A'ᵀ*B') := by
    ext (i|i) (j|j) <;> simp [ridgeDataDilation]
  have hh : ‖ridgeDataDilation (Aᵀ*B) - ridgeDataDilation (A'ᵀ*B')‖ ≤ d := by
    rw [he]
    exact (ridgeDataDilation_opNorm_le _).trans hxy
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [H,whitenedRidgePencil_eq_dilation X Y (hℓ.trans_le hx) (hℓ.trans_le hy),
      whitenedRidgePencil_eq_dilation X Y (hℓ.trans_le hx') (hℓ.trans_le hy')] using hh
  · have eqn : whitenedWeightXX A q - whitenedWeightXX A' q = fromBlocks (Aᵀ*A-A'ᵀ*A') 0 0 0 := by
      ext (i|i) (j|j) <;> simp [whitenedWeightXX]
    rw [eqn]
    exact blockDiag_norm_le _ _ hxx (by simpa using hd₀)
  · have eqn : whitenedWeightYY p B - whitenedWeightYY p B' = fromBlocks 0 0 0 (Bᵀ*B-B'ᵀ*B') := by
      ext (i|i) (j|j) <;> simp [whitenedWeightYY]
    rw [eqn]
    exact blockDiag_norm_le _ _ (by simpa using hd₀) hyy
  · rw [whitenedWeightXY,whitenedWeightXY,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [hh]

end Papers.arxiv_2612_50207
