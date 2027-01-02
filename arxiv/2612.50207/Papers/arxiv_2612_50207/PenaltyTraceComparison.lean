/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PenaltyTraceWeights
public import Papers.arxiv_2612_50207.PenaltyTraceRealPart
public import Papers.arxiv_2612_50207.FittedTraceDataBound
public import Papers.arxiv_2612_50207.PenaltyRootPerturbation
import Mathlib.Tactic

/-! # Penalty sensitivity of the real smoothed ridge trace at its fitted leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem realTrace_change {d : Type*} [Fintype d] [DecidableEq d] (n : ℕ)
    (H H' W W' : Matrix d d ℝ) (s s' : ℝ) {η b : ℝ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) (hη : 0 < η)
    (h₁ : ‖H‖ ≤ 1) (hs₁ : |s| ≤ 1) (hw₁ : ‖W'‖ ≤ 1)
    (hΔH : ‖H-H'‖ ≤ b) (hΔs : |s-s'| ≤ b) (hΔW : ‖W-W'‖ ≤ b) :
    |(fittedWeightedResolventTrace n H W s η).re -
      (fittedWeightedResolventTrace n H' W' s' η).re| ≤
      ((Fintype.card d : ℝ)/n)*(4/η^2)*b := by
  let T (A V : Matrix d d ℝ) (t : ℝ) := (fittedWeightedResolventTrace n A V t η).re
  let r := (Fintype.card d : ℝ)/n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hw : |T H W s - T H W' s| ≤ r*(2/η^2)*b :=
    (fittedWeightedResolventTrace_weight_sub_re_le n H W W' hH s h₁ hs₁ hη).trans
      (mul_le_mul_of_nonneg_left hΔW (by positivity))
  have hp := fittedWeightedResolventTrace_sub_le n H H' W' W' hH hH' s s' hη
  simp only [sub_self, norm_zero, zero_div, zero_add] at hp
  have hpen : |T H W' s - T H' W' s'| ≤ r*(2/η^2)*b := by
    dsimp only [T]
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans (hp.trans _)
    calc
      _ ≤ r*(1*(b+b)/η^2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul hw₁ (add_le_add hΔH hΔs) (add_nonneg (norm_nonneg _) (abs_nonneg _))
          zero_le_one) (sq_nonneg _)) hr
      _ = _ := by ring
  calc
    _ = |(T H W s - T H W' s) + (T H W' s - T H' W' s')| := by dsimp [T]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hw hpen).trans_eq (by dsimp [r]; ring))

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "Data" => Matrix (Fin n) J ℝ
local notation "Mat" => Matrix J J ℝ

/-- For every positive bandwidth, moving the two penalties by at most δ in the
maximum norm changes each real smoothed entry by at most 4Dδ/(ℓη²). The two
levels are the leading roots of their own ridge pencils, with ties allowed. -/
theorem smoothedRidgeTraceMatrix_penalty_sub_le (Z : Data) (dim : 2 ≤ Fintype.card J)
    (z z' : ℝ × ℝ) {ℓ η D : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (hD : ((p:ℝ)+q)/n ≤ D) (hx : ℓ ≤ z.1) (hy : ℓ ≤ z.2)
    (hx' : ℓ ≤ z'.1) (hy' : ℓ ≤ z'.2) (i j : Fin 2) :
    |smoothedRidgeTraceMatrix n (empiricalGram Z) dim z.1 z.2 η i j -
      smoothedRidgeTraceMatrix n (empiricalGram Z) dim z'.1 z'.2 η i j| ≤
      (4*D/(ℓ*η^2))*dist z z' := by
  let S := empiricalGram Z
  let H (a : ℝ × ℝ) := whitenedRidgePencil S a.1 a.2
  let k := (0 : Fin 2).castLE dim
  let s (a : ℝ × ℝ) := selectedRidgeRoot a.1 a.2 k S
  let b := dist z z' / ℓ
  have hb : 0 ≤ b := div_nonneg dist_nonneg hℓ.le
  have hS : S.PosSemidef := empiricalGram_posSemidef Z
  have herm (a : ℝ × ℝ) (ha : 0 < a.1) (ha' : 0 < a.2) : (H a).IsHermitian := by
    have eqH := whitenedRidgePencil_eq_dilation Z.toCols₁ Z.toCols₂ ha ha'
    simp only [fromCols_toCols] at eqH
    change (whitenedRidgePencil (empiricalGram Z) a.1 a.2).IsHermitian
    rw [eqH]
    exact ridgeDataDilation_isHermitian _
  have weights := whitenedSamplePencilWeights_penalty_sub_le Z.toCols₁ Z.toCols₂ z z' hℓ hx hy hx' hy'
  simp only [fromCols_toCols] at weights
  obtain ⟨hH,hxx,hyy,hxy⟩ := weights
  have hsz : |s z - s z'| ≤ b := (selectedRidgeRoot_sub_le_whitened S hS
    (hℓ.trans_le hx) (hℓ.trans_le hy) (hℓ.trans_le hx') (hℓ.trans_le hy') k).trans hH
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hs : |s z| ≤ 1 := by
    change |selectedRidgeRoot z.1 z.2 k S| ≤ 1
    rw [← hr k]
    exact abs_le.mpr (ridgeRoot_mem_Icc S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
      ((isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k,rfl⟩))
  have first := whitenedSamplePencilWeights_opNorm_le Z.toCols₁ Z.toCols₂
    (hℓ.trans_le hx) (hℓ.trans_le hy)
  simp only [fromCols_toCols] at first
  obtain ⟨_,wxx,wyy,wxy⟩ := whitenedSamplePencilWeights_opNorm_le Z.toCols₁ Z.toCols₂
    (hℓ.trans_le hx') (hℓ.trans_le hy')
  have bound (W W' : Mat) (hw : ‖W-W'‖ ≤ b) (hw' : ‖W'‖ ≤ 1) :
      |(fittedWeightedResolventTrace n (H z) W (s z) η).re -
        (fittedWeightedResolventTrace n (H z') W' (s z') η).re| ≤ (4*D/(ℓ*η^2))*dist z z' := by
    have h := realTrace_change n (H z) (H z') W W' (s z) (s z')
      (herm z (hℓ.trans_le hx) (hℓ.trans_le hy))
      (herm z' (hℓ.trans_le hx') (hℓ.trans_le hy')) hη first.1 hs hw' hH hsz hw
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h
    apply h.trans
    calc
      _ ≤ (D*(4/η^2))*b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD (by positivity)) hb
      _ = _ := by dsimp only [b]; ring
  have cross := bound _ _ (hxy.trans (by change b/2 ≤ b; linarith only [hb])) (wxy.trans (by norm_num))
  rw [← fittedRidgeEntryTrace_re _ _ (hℓ.trans_le hx) (hℓ.trans_le hy) hη,
    ← fittedRidgeEntryTrace_re _ _ (hℓ.trans_le hx') (hℓ.trans_le hy') hη]
  fin_cases i <;> fin_cases j
  · exact bound _ _ hxx wxx
  · exact cross
  · exact cross
  · exact bound _ _ hyy wyy

end Papers.arxiv_2612_50207
