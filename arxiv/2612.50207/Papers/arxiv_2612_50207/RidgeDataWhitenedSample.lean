/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeDataDilationLipschitz
public import Papers.arxiv_2612_50207.RidgeDataPenaltyDerivative
import Mathlib.Tactic

/-! # Frobenius sensitivity of the ridge-whitened sample -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n d : ℕ}
local notation "Data" => Matrix (Fin n) (Fin d) ℝ

/-- The rectangular whitened data matrix in Appendix C. Both the scaling of the rows and the
empirical covariance use the original sample size. -/
noncomputable def ridgeWhitenedSample (X : Data) (l : ℝ) : Data :=
  ((Real.sqrt n)⁻¹ • X) * CFC.sqrt ((empiricalGram X + l • 1)⁻¹)

/-- Whitening the scaled design gives precisely the formula with the sample covariance. -/
theorem ridgeWhitenedSample_eq (X : Data) (l : ℝ) :
    ridgeWhitenedSample X l = ridgeDataWhitening ((Real.sqrt n)⁻¹ • X) l := by
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n:ℝ)⁻¹ := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp only [ridgeWhitenedSample, ridgeDataWhitening, empiricalGram, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]

/-- The whitened sample has operator norm at most one for every positive ridge penalty. -/
theorem ridgeWhitenedSample_opNorm_le_one (X : Data) {l : ℝ} (hl : 0 < l) :
    ‖ridgeWhitenedSample X l‖ ≤ 1 := by
  rw [ridgeWhitenedSample_eq]
  exact ridgeDataFactor_opNorm_le_one _ hl

/-- Varying the penalty with the data held fixed has a data-independent operator norm bound. -/
theorem ridgeWhitenedSample_norm_deriv_le (X : Data) {l : ℝ} (hl : 0 < l) :
    ‖deriv (ridgeWhitenedSample X) l‖ ≤ 1/(2*l) := by
  rw [show ridgeWhitenedSample X = ridgeDataWhitening ((Real.sqrt n)⁻¹ • X) from
    funext (ridgeWhitenedSample_eq X)]
  exact norm_deriv_ridgeDataFactor_le _ hl

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- Dimension-free Frobenius sensitivity in terms of the unscaled observations. -/
theorem ridgeWhitenedSample_frobenius_sub_le (X Y : Data) {l : ℝ} (hl : 0 < l) :
    ‖ridgeWhitenedSample X l - ridgeWhitenedSample Y l‖ ≤
      (Real.sqrt ((n:ℝ)*l))⁻¹ * ‖X-Y‖ := by
  rw [ridgeWhitenedSample_eq, ridgeWhitenedSample_eq, Real.sqrt_mul (Nat.cast_nonneg n)]
  calc
    _ ≤ (Real.sqrt l)⁻¹ * ‖(Real.sqrt n)⁻¹ • X - (Real.sqrt n)⁻¹ • Y‖ :=
      ridgeDataWhitening_frobenius_lipschitz _ _ hl
    _ = _ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), _root_.mul_inv_rev, mul_assoc]

/-- With a common penalty floor, the same Frobenius bound holds for all penalties above the
floor. The perturbation is measured on the raw rows for both centering conventions. -/
theorem ridgeWhitenedAnalysisRows_frobenius_sub_le {Ω Ω' : Type*}
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (R' : Fin n → Ω' → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (c : Bool) (ω : Ω) (ω' : Ω')
    {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : l₀ ≤ l) :
    ‖ridgeWhitenedSample (ccaAnalysisRows R m c ω) l -
        ridgeWhitenedSample (ccaAnalysisRows R' m c ω') l‖ ≤
      (Real.sqrt ((n:ℝ)*l₀))⁻¹ * ‖rowData R ω - rowData R' ω'‖ := by
  have h := ridgeWhitenedSample_frobenius_sub_le (ccaAnalysisRows R m c ω)
    (ccaAnalysisRows R' m c ω') (hl₀.trans_le hl)
  apply h.trans
  apply mul_le_mul _ (ccaAnalysisRows_frobenius_sub_le R R' m c ω ω') (norm_nonneg _) (by positivity)
  cases n with
  | zero => simp
  | succ n =>
    apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hl₀))
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

end Frobenius
end Papers.arxiv_2612_50207
