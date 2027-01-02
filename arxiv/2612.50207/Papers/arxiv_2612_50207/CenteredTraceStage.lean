/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredTraceCorrection
import Mathlib.Tactic

/-! # Pooling the trace-corrected row scores in Appendix D.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real WithLp

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two view blocks of a row, with trace divisor `ν`. The input rows
have already been centered according to the convention of interest. -/
noncomputable def traceStageRowMatrix (ν : ℕ) (Y : Matrix (Fin n) I ℝ) (i : Fin n) :
    Matrix I (Fin 2) ℝ :=
  ((√ν)⁻¹ • scoreMap (Y i ∘ Sum.inl) (Y i ∘ Sum.inr))ᵀ

/-- The row average of the quadratic forms of the reduced inverse. -/
noncomputable def traceStageMean (ν : ℕ) (dim : 2 ≤ N) (x y : ℝ)
    (Y : Matrix (Fin n) I ℝ) : Two :=
  let U := traceStageRowMatrix ν Y
  let R := reducedRidgeInverse dim x y (empiricalGram Y)
  (n : ℝ)⁻¹ • ∑ i, (U i)ᵀ * R * U i

/-- The common unnormalized fitted scores, with no factor depending on the trace divisor. -/
theorem traceStageRowMatrix_scores {ν : ℕ} (hν : 0 < ν) (Y : Matrix (Fin n) I ℝ)
    (i : Fin n) (w : I → ℝ) :
    √ν • ((traceStageRowMatrix ν Y i)ᵀ *ᵥ w) =
      scoreMap (Y i ∘ Sum.inl) (Y i ∘ Sum.inr) *ᵥ w := by
  have h : √(ν : ℝ) ≠ 0 := by positivity
  simp only [traceStageRowMatrix, transpose_transpose, smul_mulVec, smul_smul,
    mul_inv_cancel₀ h, one_smul]

/-- With `ν = n−1`, the mean of the D.2 row matrices equals the published trace
with divisor `n−1`. More generally any positive trace divisor works. -/
theorem traceStageMean_eq_normalizedTraceMatrix {ν : ℕ} (hn : 0 < n) (hν : 0 < ν)
    (dim : 2 ≤ N) (x y : ℝ) (Y : Matrix (Fin n) I ℝ) :
    traceStageMean ν dim x y Y =
      normalizedTraceMatrix ν (reducedRidgeInverse dim x y (empiricalGram Y)) (empiricalGram Y) := by
  let c := √(n : ℝ) / √(ν : ℝ)
  let U := rowDeletionMatrix (Y.submatrix id Sum.inl) (Y.submatrix id Sum.inr)
  let R := reducedRidgeInverse dim x y (empiricalGram Y)
  have hs : √(n : ℝ) ≠ 0 := by positivity
  have hU (i : Fin n) : traceStageRowMatrix ν Y i = c • U i := by
    unfold traceStageRowMatrix U rowDeletionMatrix
    rw [transpose_smul, transpose_smul, smul_smul]
    congr 1
    dsimp [c]
    field_simp
  have hrow (i : Fin n) : rowResolventGram dim x y Y i = (U i)ᵀ * R * U i := by
    simp only [rowResolventGram, projectedDeletion, R, U, reducedRidgeInverse, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  have hscale : c * c * (n : ℝ)⁻¹ = (ν : ℝ)⁻¹ := by
    rw [← sq, show c^2 = (n : ℝ) / ν by simp [c, div_pow, Real.sq_sqrt]]
    field_simp
  calc
    traceStageMean ν dim x y Y = (c*c) • meanRowResolventGram dim x y Y := by
      unfold traceStageMean meanRowResolventGram
      simp_rw [hU, hrow]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← Finset.smul_sum]
      rw [mul_comm]
    _ = _ := by
      rw [meanRowResolventGram_eq_normalizedTraceMatrix]
      simp only [normalizedTraceMatrix, smul_smul, hscale]

/-- The sample second moment of the unnormalized two-dimensional row scores. -/
noncomputable def meanScoreOuter (r : Fin n → Fin 2 → ℝ) : Two :=
  (n : ℝ)⁻¹ • ∑ i, vecMulVec (r i) (r i)

theorem meanScoreOuter_smul (r : Fin n → Fin 2 → ℝ) (c : ℝ) :
    meanScoreOuter (fun i ↦ c • r i) = c^2 • meanScoreOuter r := by
  simp only [meanScoreOuter, smul_vecMulVec, vecMulVec_smul, smul_smul, ← Finset.smul_sum, sq]
  rw [mul_comm]

/-- A common nonzero rescaling of all held-out scores preserves their pooled squared correlation. -/
theorem covarianceCorrSq_meanScoreOuter_smul (r : Fin n → Fin 2 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    covarianceCorrSq (meanScoreOuter fun i ↦ c • r i) = covarianceCorrSq (meanScoreOuter r) := by
  rw [meanScoreOuter_smul, covarianceCorrSq_smul _ (pow_ne_zero 2 hc)]

private theorem meanScoreOuter_mulVec (r : Fin n → Fin 2 → ℝ) (A : Two) :
    meanScoreOuter (fun i ↦ A *ᵥ r i) = A * meanScoreOuter r * Aᵀ := by
  simp only [meanScoreOuter, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The pooled D.2 scores equal the ordinary corrected covariance. At a leading tie
the reported estimator uses zero; on a positive gap the common score factor is the
displayed inverse, with the usual zero value if it is singular. -/
theorem centeredTraceStage_covariance (hn : 1 < n) (dim : 2 ≤ N) (x y : ℝ)
    (Z : Matrix (Fin n) I ℝ) :
    let ν := n-1
    let Y := sampleCenter n * Z
    let S := empiricalGram Y
    let k := (0 : Fin 2).castLE dim
    let w := selectedRidgeDirection x y k S
    let t := selectedRidgeRoot x y k S
    let r := fun i ↦ √ν • ((traceStageRowMatrix ν Y i)ᵀ *ᵥ w)
    let G := traceStageMean ν dim x y Y
    let A : Two := if 0 < leadingRidgeGap dim x y S then (1 + G * deletionScoreMatrix t)⁻¹ else 0
    meanScoreOuter (fun i ↦ A *ᵥ r i) = traceCovarianceWithDivisor ν dim x y Y := by
  intro ν Y S k w t r G A
  have hn' : 0 < n := by omega
  have hν : 0 < ν := by dsimp [ν]; omega
  have hr (i : Fin n) :
      r i = √(n : ℝ) • ofLp (fullLeadingScore dim x y Y i) := by
    rw [show r i = scoreMap (Y i ∘ Sum.inl) (Y i ∘ Sum.inr) *ᵥ w from
      traceStageRowMatrix_scores hν Y i w]
    exact (traceStageRowMatrix_scores hn' Y i w).symm
  have hV : meanScoreOuter r = trainingScoreCovariance dim x y Y := by
    rw [show r = fun i ↦ √(n : ℝ) • ofLp (fullLeadingScore dim x y Y i) from funext hr,
      meanScoreOuter_smul, Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold meanScoreOuter
    rw [smul_smul, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul,
      sum_fullLeadingScore_outer_eq_trainingScoreCovariance]
  have hG := traceStageMean_eq_normalizedTraceMatrix hn' hν dim x y Y
  rw [meanScoreOuter_mulVec, hV]
  by_cases hg : 0 < leadingRidgeGap dim x y S
  · simp only [A, ite_eq_left hg, G, hG, traceCovarianceWithDivisor, S] at *
    simp_all [S, k, t]
  · simp [A, hg, traceCovarianceWithDivisor, S] at *

end Papers.arxiv_2612_50207
