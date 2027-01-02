/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedMatrixPerturbation
import Mathlib.Tactic

/-! # A common sensitivity bound on the original joint observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "Data" => Matrix (Fin n) J ℝ

private theorem columns_frobenius_sq (U V : Data) :
    ‖U.toCols₁-V.toCols₁‖^2 + ‖U.toCols₂-V.toCols₂‖^2 = ‖U-V‖^2 := by
  simp [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type, Finset.sum_add_distrib,
    toCols₁, toCols₂]

private theorem two_column_bounds {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hs : a^2+b^2=d^2) : a ≤ d ∧ b ≤ d ∧ Real.sqrt 2 * (a+b) ≤ 2*d := by
  refine ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg a], ?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),mul_pow]
  nlinarith [sq_nonneg (a-b)]

/-- Measured on the raw joint data, the pencil and both marginal weights have common
Frobenius Lipschitz constant 2/√(nℓ), and the cross weight has constant 1/√(nℓ).
The two fits use the same penalties and the same centering convention. -/
theorem whitenedJointPencilWeights_frobenius_sub_le {Ω Ω' : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ J) (R' : Fin n → Ω' → EuclideanSpace ℝ J)
    (m : EuclideanSpace ℝ J) (c : Bool) (ω : Ω) (ω' : Ω') {l x y : ℝ}
    (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    let Z := ccaAnalysisRows R m c ω
    let Z' := ccaAnalysisRows R' m c ω'
    let A := ridgeWhitenedSample Z.toCols₁ x
    let A' := ridgeWhitenedSample Z'.toCols₁ x
    let B := ridgeWhitenedSample Z.toCols₂ y
    let B' := ridgeWhitenedSample Z'.toCols₂ y
    let H := fun U : Data ↦ whitenedRidgePencil (empiricalGram U) x y
    let d := (Real.sqrt ((n:ℝ)*l))⁻¹ * ‖rowData R ω - rowData R' ω'‖
    ‖H Z - H Z'‖ ≤ 2*d ∧ ‖whitenedWeightXX A q - whitenedWeightXX A' q‖ ≤ 2*d ∧
      ‖whitenedWeightYY p B - whitenedWeightYY p B'‖ ≤ 2*d ∧
      ‖whitenedWeightXY A B - whitenedWeightXY A' B'‖ ≤ d := by
  intro Z Z' A A' B B' H d
  let K := (Real.sqrt ((n:ℝ)*l))⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfloor {z : ℝ} (hz : l ≤ z) : (Real.sqrt ((n:ℝ)*z))⁻¹ ≤ K := by
    cases n with
    | zero => simp [K]
    | succ n =>
      apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hl))
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  let a := ‖Z.toCols₁-Z'.toCols₁‖
  let b := ‖Z.toCols₂-Z'.toCols₂‖
  have hA : ‖A-A'‖ ≤ K*a := (ridgeWhitenedSample_frobenius_sub_le _ _ (hl.trans_le hx)).trans
    (mul_le_mul_of_nonneg_right (hfloor hx) (norm_nonneg _))
  have hB : ‖B-B'‖ ≤ K*b := (ridgeWhitenedSample_frobenius_sub_le _ _ (hl.trans_le hy)).trans
    (mul_le_mul_of_nonneg_right (hfloor hy) (norm_nonneg _))
  obtain ⟨ha,hb,hab⟩ := two_column_bounds (a := a) (b := b) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (columns_frobenius_sq Z Z')
  have hz : K * ‖Z-Z'‖ ≤ d := mul_le_mul_of_nonneg_left
    (ccaAnalysisRows_frobenius_sub_le R R' m c ω ω') hK
  have hA' := hA.trans ((mul_le_mul_of_nonneg_left ha hK).trans hz)
  have hB' := hB.trans ((mul_le_mul_of_nonneg_left hb hK).trans hz)
  have hsum : Real.sqrt 2 * (‖A-A'‖ + ‖B-B'‖) ≤ 2*d := calc
    _ ≤ Real.sqrt 2 * (K*a+K*b) := mul_le_mul_of_nonneg_left (add_le_add hA hB) (Real.sqrt_nonneg _)
    _ = K * (Real.sqrt 2 * (a+b)) := by ring
    _ ≤ K * (2*‖Z-Z'‖) := mul_le_mul_of_nonneg_left hab hK
    _ ≤ 2*d := by linarith only [hz]
  obtain ⟨hH,hxx,hyy,hxy⟩ := whitenedPencilWeights_frobenius_sub_le Z.toCols₁ Z'.toCols₁
    Z.toCols₂ Z'.toCols₂ (hl.trans_le hx) (hl.trans_le hy)
  refine ⟨?_,hxx.trans (by linarith only [hA']),hyy.trans (by linarith only [hB']),
    hxy.trans (by linarith only [hsum])⟩
  simpa only [H,fromCols_toCols] using hH.trans hsum

end Papers.arxiv_2612_50207
