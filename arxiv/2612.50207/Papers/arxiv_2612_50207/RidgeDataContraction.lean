/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StrongSignalSeparation
public import Papers.arxiv_2612_50207.RidgeRootMonotonicity
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-! # Contraction of ridge data factors and of centering -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

section Operator
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The ridge-normalized data matrix is a contraction, including for singular or empty data. -/
theorem ridgeDataFactor_opNorm_le_one {r d : ℕ} (W : Matrix (Fin r) (Fin d) ℝ)
    {x : ℝ} (hx : 0 < x) : ‖W * CFC.sqrt ((Wᵀ * W + x • 1)⁻¹)‖ ≤ 1 := by
  let D := Wᵀ * W + x • 1
  have hgram : (Wᵀ * W).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self W
  have hD : D.PosDef := by
    dsimp [D]
    rw [add_comm]
    exact (PosDef.one.smul hx).add_posSemidef hgram
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  let w := CFC.sqrt D⁻¹ *ᵥ WithLp.ofLp v
  have hw : CFC.sqrt D *ᵥ w = WithLp.ofLp v := by
    rw [show CFC.sqrt D *ᵥ w = _ from mulVec_mulVec _ _ _, (sqrt_mul_inverse_sqrt hD).1, one_mulVec]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖WithLp.toLp 2 ((W * CFC.sqrt D⁻¹) *ᵥ WithLp.ofLp v)‖^2 ≤ ‖v‖^2
  rw [← mulVec_mulVec]
  change ‖WithLp.toLp 2 (W *ᵥ w)‖^2 ≤ ‖v‖^2
  have h := sqrt_norm_sq D hD.posSemidef w
  rw [hw, WithLp.toLp_ofLp] at h
  rw [h]
  simp only [D, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec, dot_self_eq_normSq]
  exact le_add_of_nonneg_right (mul_nonneg hx.le (sq_nonneg _))

private theorem sampleCenter_column_norm_le {r : ℕ} (v : Fin r → ℝ) :
    ‖toLp 2 (sampleCenter r *ᵥ v)‖ ≤ ‖toLp 2 v‖ := by
  cases r with
  | zero => exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
  | succ r =>
    exact (l2_opNorm_mulVec (sampleCenter _) (toLp 2 v)).trans
      ((mul_le_mul_of_nonneg_right (sampleCenter_opNorm_le_one (Nat.succ_pos r)) (norm_nonneg _)).trans
        (one_mul _).le)

end Operator

section Frobenius
open scoped Matrix.Norms.Frobenius

private theorem frobenius_sq_eq_sum_column_norm_sq {r : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin r) ι ℝ) : ‖W‖^2 = ∑ j, ‖toLp 2 (fun i ↦ W i j)‖^2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm]

/-- Subtracting column means is a contraction for the Frobenius norm. -/
theorem sampleCenter_frobenius_le {r : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin r) ι ℝ) : ‖sampleCenter r * W‖ ≤ ‖W‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sq_eq_sum_column_norm_sq, frobenius_sq_eq_sum_column_norm_sq]
  apply Finset.sum_le_sum
  intro j _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (sampleCenter_column_norm_le (fun i ↦ W i j))

/-- With either centering convention, the distance between analysis arrays is at most
the Frobenius distance between the raw observations. For known means the means cancel. -/
theorem ccaAnalysisRows_frobenius_sub_le {ι Ω Ω' : Type*} [Fintype ι] {n : ℕ}
    (R : Fin n → Ω → EuclideanSpace ℝ ι) (R' : Fin n → Ω' → EuclideanSpace ℝ ι)
    (m : EuclideanSpace ℝ ι) (c : Bool) (ω : Ω) (ω' : Ω') :
    ‖ccaAnalysisRows R m c ω - ccaAnalysisRows R' m c ω'‖ ≤ ‖rowData R ω - rowData R' ω'‖ := by
  cases c with
  | false =>
    have h : ccaAnalysisRows R m false ω - ccaAnalysisRows R' m false ω' =
        rowData R ω - rowData R' ω' := by
      ext i j
      change ((R i ω) j - m j) - ((R' i ω') j - m j) = (R i ω) j - (R' i ω') j
      abel
    rw [h]
  | true =>
    simpa only [ccaAnalysisRows, ite_true, Matrix.mul_sub] using
      sampleCenter_frobenius_le (rowData R ω - rowData R' ω')

end Frobenius
end Papers.arxiv_2612_50207
