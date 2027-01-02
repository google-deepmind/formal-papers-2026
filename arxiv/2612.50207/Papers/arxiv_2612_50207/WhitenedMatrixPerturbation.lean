/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedTraceWeights
public import Papers.arxiv_2612_50207.WhitenedProductFrobenius
public import Papers.arxiv_2612_50207.WhitenedPencilProducts
import Mathlib.Tactic

/-! # Frobenius perturbations of the two-view ridge pencil and its trace weights -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p q : ℕ}
local notation "Rows" d => Matrix (Fin n) (Fin d) ℝ

/-- Product and block bounds before substituting the two data perturbations.
The two marginal weights depend only on their own view. -/
theorem whitenedPencilWeights_frobenius_sub_le (X X' : Rows p) (Y Y' : Rows q)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let A := ridgeWhitenedSample X x
    let A' := ridgeWhitenedSample X' x
    let B := ridgeWhitenedSample Y y
    let B' := ridgeWhitenedSample Y' y
    let H := fun (U : Rows p) (V : Rows q) ↦ whitenedRidgePencil (empiricalGram (fromCols U V)) x y
    let d := Real.sqrt 2 * (‖A-A'‖ + ‖B-B'‖)
    ‖H X Y - H X' Y'‖ ≤ d ∧
      ‖whitenedWeightXX A q - whitenedWeightXX A' q‖ ≤ 2 * ‖A-A'‖ ∧
      ‖whitenedWeightYY p B - whitenedWeightYY p B'‖ ≤ 2 * ‖B-B'‖ ∧
      ‖whitenedWeightXY A B - whitenedWeightXY A' B'‖ ≤ d/2 := by
  intro A A' B B' H d
  have ha := ridgeWhitenedSample_opNorm_le_one X hx
  have hb := ridgeWhitenedSample_opNorm_le_one Y hy
  have ha' := ridgeWhitenedSample_opNorm_le_one X' hx
  have hb' := ridgeWhitenedSample_opNorm_le_one Y' hy
  have hprod := whitenedProduct_frobenius_sub_le A A' B B' ha' hb
  have hd : ‖ridgeDataDilation (Aᵀ*B) - ridgeDataDilation (A'ᵀ*B')‖ ≤ d := by
    rw [ridgeDataDilation_frobenius_sub]
    exact mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [H,whitenedRidgePencil_eq_dilation _ _ hx hy] using hd
  · rw [whitenedWeightXX_frobenius_sub,two_mul]
    exact whitenedProduct_frobenius_sub_le A A' A A' ha' ha
  · rw [whitenedWeightYY_frobenius_sub,two_mul]
    exact whitenedProduct_frobenius_sub_le B B' B B' hb' hb
  · rw [whitenedWeightXY_frobenius_sub]
    linarith only [hd]

/-- Sensitivity to the raw paired observations, with either centering convention and
any fixed penalties above the respective positive floors. All four inequalities hold
for the same two fits, with divisor n for sample centering as well as for known means. -/
theorem whitenedAnalysisPencilWeights_frobenius_sub_le {Ω Ω' : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (R' : Fin n → Ω' → EuclideanSpace ℝ (Fin p))
    (T : Fin n → Ω → EuclideanSpace ℝ (Fin q)) (T' : Fin n → Ω' → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin q)) (c : Bool) (ω : Ω) (ω' : Ω')
    {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : a ≤ x) (hy : b ≤ y) :
    let X := ccaAnalysisRows R m c ω
    let X' := ccaAnalysisRows R' m c ω'
    let Y := ccaAnalysisRows T v c ω
    let Y' := ccaAnalysisRows T' v c ω'
    let A := ridgeWhitenedSample X x
    let A' := ridgeWhitenedSample X' x
    let B := ridgeWhitenedSample Y y
    let B' := ridgeWhitenedSample Y' y
    let H := fun (U : Rows p) (V : Rows q) ↦ whitenedRidgePencil (empiricalGram (fromCols U V)) x y
    let u := (Real.sqrt ((n:ℝ)*a))⁻¹ * ‖rowData R ω - rowData R' ω'‖
    let w := (Real.sqrt ((n:ℝ)*b))⁻¹ * ‖rowData T ω - rowData T' ω'‖
    ‖H X Y - H X' Y'‖ ≤ Real.sqrt 2 * (u+w) ∧
      ‖whitenedWeightXX A q - whitenedWeightXX A' q‖ ≤ 2*u ∧
      ‖whitenedWeightYY p B - whitenedWeightYY p B'‖ ≤ 2*w ∧
      ‖whitenedWeightXY A B - whitenedWeightXY A' B'‖ ≤ Real.sqrt 2 * (u+w)/2 := by
  intro X X' Y Y' A A' B B' H u w
  obtain ⟨hH,hxx,hyy,hxy⟩ := whitenedPencilWeights_frobenius_sub_le X X' Y Y'
    (ha.trans_le hx) (hb.trans_le hy)
  have hu : ‖A-A'‖ ≤ u := ridgeWhitenedAnalysisRows_frobenius_sub_le R R' m c ω ω' ha hx
  have hw : ‖B-B'‖ ≤ w := ridgeWhitenedAnalysisRows_frobenius_sub_le T T' v c ω ω' hb hy
  have hd := mul_le_mul_of_nonneg_left (add_le_add hu hw) (Real.sqrt_nonneg 2)
  exact ⟨hH.trans hd, hxx.trans (by linarith only [hu]), hyy.trans (by linarith only [hw]),
    hxy.trans (by linarith only [hd])⟩

end Papers.arxiv_2612_50207
