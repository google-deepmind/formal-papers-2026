/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExactDeletedScores
public import Papers.arxiv_2612_50207.RecenteredDeletion
public import Papers.arxiv_2612_50207.CenteredTraceStage
import Mathlib.Tactic

/-! # Scores from a deletion with recomputed means (Appendix D.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation:max "Tail" dim:arg => {j : Fin N // j ≠ Fin.castLE dim (0 : Fin 2)}

/-- The two-score correction for a pencil update with columns `U`. The scalar `d`
allows the two score vectors to be expressed in their original units. -/
theorem rankTwoDeletion_score_eq (dim : 2 ≤ N) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (U : Matrix I (Fin 2) ℝ)
    (v : I → ℝ) (hv : v ≠ 0) (d : ℝ) (hp : ∀ j : Tail dim, selectedRidgeRoot x y j.val S ≠ t) :
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    let c := w ⬝ᵥ (B *ᵥ v)
    let R := reducedRidgeInverseAt dim x y S t
    let Q := 1 + Uᵀ * R * U * deletionScoreMatrix t
    (ridgeCrossMatrix S - U * scoreExchange * Uᵀ) *ᵥ v = t • ((B - U * Uᵀ) *ᵥ v) →
    IsUnit Q →
    c ≠ 0 ∧ w ⬝ᵥ (B *ᵥ (c⁻¹ • v)) = 1 ∧
      c⁻¹ • v = w - R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ (Uᵀ *ᵥ (c⁻¹ • v)))) ∧
      d • (Uᵀ *ᵥ (c⁻¹ • v)) = Q⁻¹ *ᵥ (d • (Uᵀ *ᵥ w)) := by
  intro B w c R Q he hQ
  have hres : pencilResidual (ridgeCrossMatrix S) B t v =
      -(U *ᵥ (deletionScoreMatrix t *ᵥ (Uᵀ *ᵥ v))) := by
    rw [sub_mulVec, sub_mulVec, smul_sub] at he
    simp only [← mulVec_mulVec] at he
    rw [pencilResidual, sub_mulVec, smul_mulVec, eq_add_of_sub_eq he, deletionScoreMatrix,
      sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
    abel
  obtain ⟨F, hr, hw⟩ := selectedRidgeBasis_spec S hS hx hy
  let k := (0 : Fin 2).castLE dim
  have h := F.reducedInverse_mulVec_residual k t v (fun j ↦ (hr j.val) ▸ hp j)
  have hb : ⇑F.basis = fun j ↦ selectedRidgeDirection x y j S := funext hw
  have hsplit : R *ᵥ pencilResidual (ridgeCrossMatrix S) B t v = v - c • w := by
    simpa only [R, B, c, w, reducedRidgeInverseAt, hb, hr, k] using h
  rw [hres, mulVec_neg] at hsplit
  have hv' : v = c • w - R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ (Uᵀ *ᵥ v))) := by
    calc
      v = (v - c • w) + c • w := (sub_add_cancel _ _).symm
      _ = _ := by rw [← hsplit]; abel
  have hscore : Q *ᵥ (Uᵀ *ᵥ v) = c • (Uᵀ *ᵥ w) := by
    have h' := congrArg (Uᵀ *ᵥ ·) hv'
    simp only [mulVec_sub, mulVec_smul] at h'
    simp only [Q, add_mulVec, one_mulVec, ← mulVec_mulVec]
    exact eq_sub_iff_add_eq.mp h'
  have hc : c ≠ 0 := by
    intro hz
    have hzq := (mulVec_injective_iff_isUnit.mpr hQ)
      (show Q *ᵥ (Uᵀ *ᵥ v) = Q *ᵥ 0 by rw [hscore, hz, zero_smul, mulVec_zero])
    exact hv (by simpa [hz, hzq] using hv')
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hc
  · have hdir := congrArg (fun z : I → ℝ ↦ c⁻¹ • z) hv'
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, mulVec_smul] using hdir
  · have hsolve : Q⁻¹ *ᵥ (c • (Uᵀ *ᵥ w)) = Uᵀ *ᵥ v := by
      rw [← hscore, mulVec_mulVec, nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ), one_mulVec]
    rw [mulVec_smul] at hsolve
    have hbase : Uᵀ *ᵥ (c⁻¹ • v) = Q⁻¹ *ᵥ (Uᵀ *ᵥ w) := by
      rw [mulVec_smul, ← hsolve, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hbase, mulVec_smul]

/-- Evaluating the shifted reduced inverse at the simple leading root gives the ordinary
reduced inverse in the trace stage. -/
theorem reducedRidgeInverseAt_leading_eq (dim : 2 ≤ N) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : 0 < leadingRidgeGap dim x y S) :
    reducedRidgeInverseAt dim x y S (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) S) =
      reducedRidgeInverse dim x y S := by
  ext a b
  rw [reducedRidgeInverseAt_entry, reducedRidgeInverse_entry dim hx hy S hS hg]

/-- The exact deleted-score equation in Appendix D.2, for an eigenpair of the pencil
formed by recomputing the retained means, keeping the Gram divisor equal to `n`.
The ordinary inverses in the displayed formula require an admissible shift and an
invertible two-dimensional correction. These conditions imply the overlap is nonzero. -/
theorem recenteredDeletedScore_eq (hn : 1 < n) (dim : 2 ≤ N) {x y t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (Z : Matrix (Fin n) I ℝ) (i : Fin n) (v : I → ℝ)
    (hv : v ≠ 0) :
    let S := empiricalGram (sampleCenter n * Z)
    let T := recenteredLeaveOneOutGram Z i
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let w := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    let c := w ⬝ᵥ (B *ᵥ v)
    let U := recenteredDeletionMatrix Z i
    let R := reducedRidgeInverseAt dim x y S t
    let Q := 1 + Uᵀ * R * U * deletionScoreMatrix t
    let d := Real.sqrt ((n : ℝ) - 1)
    (∀ j : Tail dim, selectedRidgeRoot x y j.val S ≠ t) →
    IsUnit Q →
    ridgeCrossMatrix T *ᵥ v = t • (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ v) →
    c ≠ 0 ∧ w ⬝ᵥ (B *ᵥ (c⁻¹ • v)) = 1 ∧
      c⁻¹ • v = w - R *ᵥ (U *ᵥ (deletionScoreMatrix t *ᵥ (Uᵀ *ᵥ (c⁻¹ • v)))) ∧
      d • (Uᵀ *ᵥ (c⁻¹ • v)) = Q⁻¹ *ᵥ (d • (Uᵀ *ᵥ w)) := by
  intro S T B w c U R Q d hp hQ he
  obtain ⟨hC, hB⟩ := recenteredLeaveOneOut_pencil_eq_sub hn Z i x y
  exact rankTwoDeletion_score_eq dim S (empiricalGram_posSemidef _) hx hy U v hv d hp
    (by rw [hC, hB] at he; exact he) hQ

/-- Express the D.2 deletion columns using the natural-number trace divisor `n−1`. -/
theorem recenteredDeletionMatrix_eq_traceStage (hn : 1 < n)
    (Z : Matrix (Fin n) I ℝ) (i : Fin n) :
    recenteredDeletionMatrix Z i = traceStageRowMatrix (n-1) (sampleCenter n * Z) i := by
  simp only [recenteredDeletionMatrix, traceStageRowMatrix,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]

/-- Pooled squared correlation for retained-mean scores equals the full-mean version
even when a different linear scoring map is used for each omitted observation. -/
theorem retainedMean_pooledCorrSq (hn : 1 < n) (Z : Matrix (Fin n) I ℝ)
    (A : Fin n → Matrix (Fin 2) I ℝ) :
    covarianceCorrSq (meanScoreOuter fun i ↦ A i *ᵥ (Z i - retainedRowMean Z i)) =
      covarianceCorrSq (meanScoreOuter fun i ↦ A i *ᵥ ((sampleCenter n * Z) i)) := by
  let c := (n : ℝ) / ((n : ℝ) - 1)
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have hc : c ≠ 0 := div_ne_zero (by linarith) (by linarith)
  have hrow (i : Fin n) : Z i - retainedRowMean Z i = c • (sampleCenter n * Z) i :=
    funext (heldOutResidual_eq_smul_centered hn Z i)
  simp_rw [hrow, mulVec_smul]
  exact covarianceCorrSq_meanScoreOuter_smul _ hc

end Papers.arxiv_2612_50207
