/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalEmpiricalSchur
public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic

/-! # The noise Gram matrix in the restored pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory

private theorem negative_gram_at_neg_one {p q : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    (-1:ℝ) • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ 0 0 - ridgeCrossMatrix S = -S := by
  ext (i|i) (j|j) <;> simp [ridgeMatrix,ridgeCrossMatrix,toBlocks₁₁,toBlocks₁₂,
    toBlocks₂₁,toBlocks₂₂]

/-- At level −1 and zero penalties the shifted pencil is the negative joint Gram.
Reading its bulk block therefore identifies the noise Gram even when the number of
independent contrast rows differs from the divisor `n`. -/
theorem RestoredPencil.noise_bulkGram_eq {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ) (ω : Ω) :
    bulkGram n (H.noise ω) = empiricalGram (bulkRows (T ω * U)) := by
  let D := bulkGram n (H.noise ω)
  have hblocks : (empiricalShiftedBlocks (T ω) 0 0 (-1) U (order p q)).toBlocks₂₂ =
      (-1:ℝ) • ridgeMatrix D.toBlocks₁₁ D.toBlocks₂₂ 0 0 - ridgeCrossMatrix D := by
    rw [H.blocks ω 0 0 (-1),toBlocks_fromBlocks₂₂]
    exact (pencil_design n (H.noise ω) 0 0 (-1)).symm
  simp only [empiricalShiftedBlocks,negative_gram_at_neg_one,
    Matrix.mul_neg,Matrix.neg_mul] at hblocks
  have hgram : Uᵀ * empiricalGram (T ω) * U = empiricalGram (T ω * U) := by
    simp only [empiricalGram,Matrix.mul_smul,Matrix.smul_mul,transpose_mul,Matrix.mul_assoc]
  rw [hgram] at hblocks
  ext i j
  exact (neg_inj.mp (congrFun (congrFun hblocks i) j)).symm

end Papers.arxiv_2612_50207.SphericalDesign
