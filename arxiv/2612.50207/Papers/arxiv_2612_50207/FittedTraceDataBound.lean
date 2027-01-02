/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedTraceWeightIdentity
public import Papers.arxiv_2612_50207.FittedResolventPerturbation
public import Papers.arxiv_2612_50207.FittedRootFrobenius
public import Papers.arxiv_2612_50207.WhitenedWeightOperator
public import Papers.arxiv_2612_50207.WhitenedJointPerturbation
import Mathlib.Tactic

/-! # Sensitivity of the normalized weighted trace at the fitted leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "Data" => Matrix (Fin n) J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "op" => Matrix.instL2OpNormedAddCommGroup.norm

private theorem op_nonneg (A : Mat) : 0 ≤ op A := by
  rw [l2_opNorm_def]
  exact norm_nonneg _

/-- One entry of the complex normalized trace matrix, evaluated at the largest
ridge root of these observations. The two off-diagonal weights coincide. -/
noncomputable def fittedRidgeEntryTrace (Z : Data) (dim : 2 ≤ Fintype.card J)
    (x y η : ℝ) (i j : Fin 2) : ℂ :=
  let S := empiricalGram Z
  let A := ridgeWhitenedSample Z.toCols₁ x
  let B := ridgeWhitenedSample Z.toCols₂ y
  let weights : Matrix (Fin 2) (Fin 2) Mat :=
    !![whitenedWeightXX A q, whitenedWeightXY A B; whitenedWeightXY A B, whitenedWeightYY p B]
  fittedWeightedResolventTrace n (whitenedRidgePencil S x y) (weights i j)
    (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S) η

/-- Taking real parts gives the entries used by the smoothed trace correction. -/
theorem fittedRidgeEntryTrace_re (Z : Data) (dim : 2 ≤ Fintype.card J)
    {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (i j : Fin 2) :
    (fittedRidgeEntryTrace Z dim x y η i j).re =
      smoothedRidgeTraceMatrix n (empiricalGram Z) dim x y η i j := by
  have h := smoothedRidgeTraceMatrix_eq_fittedWeightedResolventTrace Z.toCols₁ Z.toCols₂
    dim hx hy hη
  simp only [fromCols_toCols] at h
  rw [h]
  fin_cases i <;> fin_cases j <;> rfl

/-- With a common penalty floor, the complex traces are Lipschitz in the raw
joint observations at every positive bandwidth. Each fit supplies its own
leading root. The centering flag is shared, and both fits use divisor n. -/
theorem fittedRidgeEntryTrace_sub_le {Ω Ω' : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ J) (R' : Fin n → Ω' → EuclideanSpace ℝ J)
    (m : EuclideanSpace ℝ J) (c : Bool) (ω : Ω) (ω' : Ω') (dim : 2 ≤ Fintype.card J)
    {l x y η : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) (hη : 0 < η) (i j : Fin 2) :
    ‖fittedRidgeEntryTrace (ccaAnalysisRows R m c ω) dim x y η i j -
      fittedRidgeEntryTrace (ccaAnalysisRows R' m c ω') dim x y η i j‖ ≤
      (((p : ℝ)+q)/n) * (4/η^2 + 2/η) *
        ((Real.sqrt ((n:ℝ)*l))⁻¹ * ‖rowData R ω - rowData R' ω'‖) := by
  let Z := ccaAnalysisRows R m c ω
  let Z' := ccaAnalysisRows R' m c ω'
  let H (U : Data) := whitenedRidgePencil (empiricalGram U) x y
  let s (U : Data) := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram U)
  let b := (Real.sqrt ((n:ℝ)*l))⁻¹ * ‖rowData R ω - rowData R' ω'‖
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hH (U : Data) : (H U).IsHermitian := by
    have eqH := whitenedRidgePencil_eq_dilation U.toCols₁ U.toCols₂ (hl.trans_le hx) (hl.trans_le hy)
    simp only [fromCols_toCols] at eqH
    change (whitenedRidgePencil (empiricalGram U) x y).IsHermitian
    rw [eqH]
    exact ridgeDataDilation_isHermitian _
  obtain ⟨hp,hxx,hyy,hxy⟩ := whitenedJointPencilWeights_frobenius_sub_le R R' m c ω ω' hl hx hy
  have hp' : op (H Z - H Z') ≤ 2*b := (realMatrix_opNorm_le_frobenius _).trans hp
  have hs : |s Z-s Z'| ≤ 2*b :=
    (selectedRidgeRoot_frobenius_sub_le _ _ (empiricalGram_posSemidef _)
      (empiricalGram_posSemidef _) (hl.trans_le hx) (hl.trans_le hy) (hl.trans_le hx)
      (hl.trans_le hy) ((0 : Fin 2).castLE dim)).trans hp
  obtain ⟨_,wxx,wyy,wxy⟩ := whitenedSamplePencilWeights_opNorm_le Z'.toCols₁ Z'.toCols₂
    (hl.trans_le hx) (hl.trans_le hy)
  have bound (W W' : Mat) (hw : ‖W-W'‖ ≤ 2*b) (hw' : op W' ≤ 1) :
      ‖fittedWeightedResolventTrace n (H Z) W (s Z) η -
          fittedWeightedResolventTrace n (H Z') W' (s Z') η‖ ≤
        (((p:ℝ)+q)/n) * (4/η^2 + 2/η) * b := by
    have ht := fittedWeightedResolventTrace_sub_le n (H Z) (H Z') W W' (hH _) (hH _) (s Z) (s Z') hη
    have hd := (realMatrix_opNorm_le_frobenius (W-W')).trans hw
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at ht
    apply ht.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (2*b)/η + 1*(2*b+2*b)/η^2 :=
        add_le_add (div_le_div_of_nonneg_right hd hη.le)
          (div_le_div_of_nonneg_right
            (mul_le_mul hw' (add_le_add hp' hs) (add_nonneg (op_nonneg _) (abs_nonneg _))
              zero_le_one) (sq_nonneg _))
      _ = _ := by ring
  have hcross := bound _ _ (hxy.trans (by linarith only [hb])) (wxy.trans (by norm_num))
  fin_cases i <;> fin_cases j
  · exact bound _ _ hxx wxx
  · exact hcross
  · exact hcross
  · exact bound _ _ hyy wyy

end Papers.arxiv_2612_50207
