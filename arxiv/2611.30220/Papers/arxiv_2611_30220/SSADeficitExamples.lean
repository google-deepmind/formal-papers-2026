/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedPinching
public import Papers.arxiv_2611_30220.UniformErrorEndpoint
public import Papers.arxiv_2611_30220.MarginalEigenbases

/-! The Bell-pair deficit in Section 5 and the uniform product deficit in Section 7. -/

public section
noncomputable section

namespace Papers.arxiv_2611_30220.SSAExamples
open Matrix Representations ClassicalCurve Pinching DeterminantComparison
open scoped ComplexOrder MatrixOrder Kronecker

/-- Computational basis of one qubit. -/
abbrev Qubit := Fin 2

/-- The Bell vector up to the global phase exp(iπ/4). Its projector is the usual Bell state. -/
@[expose] def bell (i : Qubit × Qubit) : ℂ := if i.1 = i.2 then (1 + Complex.I) / 2 else 0

/-- The maximally mixed qubit. -/
@[expose] def mixedBit : Matrix Qubit Qubit ℂ := diagonal (fun _ ↦ 1 / 2)

/-- The two-qubit state tensored with an independent maximally mixed qubit. -/
@[expose] def bellTriple := projector bell ⊗ₖ mixedBit

private theorem bell_norm : amplitude bell bell = 1 := by
  norm_num [amplitude, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bell,
    map_ofNat (starRingEnd ℂ) 2, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem product_marginals {A B : Type*} [Fintype A] [Fintype B]
    (R : Matrix A A ℂ) (S : Matrix B B ℂ) (hr : R.trace = 1) (hs : S.trace = 1) :
    partialTraceRight (R ⊗ₖ S) = R ∧ partialTraceLeft (R ⊗ₖ S) = S := by
  constructor
  · ext i j
    simp only [partialTraceRight, kroneckerMap_apply, ← Finset.mul_sum]
    change R i j * S.trace = R i j
    rw [hs, mul_one]
  · ext i j
    simp only [partialTraceLeft, kroneckerMap_apply, ← Finset.sum_mul]
    change R.trace * S i j = S i j
    rw [hr, one_mul]

private theorem mix_trace : mixedBit.trace = 1 := by
  norm_num [mixedBit, Matrix.trace, Fin.sum_univ_two]

private theorem bell_trace : (projector bell).trace = 1 := by
  simpa only [projector, Matrix.trace_vecMulVec, dotProduct_comm bell, amplitude] using bell_norm

private theorem bell_marginal : partialTraceLeft (projector bell) = mixedBit := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [partialTraceLeft, projector, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, bell, mixedBit, Matrix.diagonal_apply, Complex.ext_iff, Complex.mul_re,
    Complex.mul_im, map_ofNat (starRingEnd ℂ) 2]

private theorem uniform_values :
    matrixSubentropy mixedBit = Real.log 2 - 1 / 2 ∧
    matrixSubentropy (mixedBit ⊗ₖ mixedBit) = Real.log 4 - 13 / 12 := by
  have h2 := classical_subentropy_uniform (ι := Qubit) (by decide)
  have h4 := classical_subentropy_uniform (ι := Qubit × Qubit) (by decide)
  have hd : mixedBit ⊗ₖ mixedBit = diagonal (fun _ : Qubit × Qubit ↦ (1 / 4 : ℂ)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [mixedBit, kroneckerMap_apply, Matrix.diagonal_apply]
  rw [hd]
  norm_num [classicalSubentropy, Fintype.card_prod, harmonic_succ, harmonic_zero] at h2 h4
  constructor
  · unfold mixedBit
    convert h2 using 1
    norm_num
    ring
  · convert h4 using 1
    norm_num
    ring

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  have h := Real.log_pow (2 : ℝ) 2
  norm_num at h
  exact h

/-- Two independent maximally mixed qubits have subadditivity deficit exactly 1/12. -/
theorem uniform_product_subadditivity_deficit :
    let R := mixedBit ⊗ₖ mixedBit
    matrixSubentropy (partialTraceRight R) + matrixSubentropy (partialTraceLeft R) -
      matrixSubentropy R = 1 / 12 := by
  dsimp only
  obtain ⟨hr, hl⟩ := product_marginals mixedBit mixedBit mix_trace mix_trace
  rw [hr, hl, uniform_values.1, uniform_values.2, log_four]
  ring

/-- The AB Bell pair with an independent maximally mixed qubit C has SSA deficit −1/12.
All three reduced matrices in the statement are obtained by partial trace. -/
theorem bell_pair_ssa_deficit :
    let AB := partialTraceRight bellTriple
    let BC : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
      fun i j ↦ ∑ a : Qubit, bellTriple ((a,i.1),i.2) ((a,j.1),j.2)
    matrixSubentropy AB + matrixSubentropy BC - matrixSubentropy (partialTraceLeft AB) -
      matrixSubentropy bellTriple = -(1 / 12) := by
  intro AB BC
  have hab : AB = projector bell :=
    (product_marginals (projector bell) mixedBit bell_trace mix_trace).1
  have hbc : BC = mixedBit ⊗ₖ mixedBit := by
    ext ⟨i,b⟩ ⟨j,d⟩
    change (∑ a : Qubit, projector bell (a,i) (a,j) * mixedBit b d) = _
    rw [← Finset.sum_mul]
    change partialTraceLeft (projector bell) i j * mixedBit b d = _
    rw [bell_marginal]
    rfl
  have hν : mixedBit.PosSemidef := Matrix.PosSemidef.diagonal
    (fun _ : Qubit ↦ by
       rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
       exact Complex.zero_le_real.mpr (by norm_num) :
      ∀ _ : Qubit, (0 : ℂ) ≤ 1 / 2)
  have hj := Ancilla.pure_tensor_subentropy mixedBit hν bell bell_norm
  rw [hab, hbc, bell_marginal, show matrixSubentropy (projector bell) = 0 from
    matrixSubentropy_pure bell bell_norm, show matrixSubentropy bellTriple = _ from hj,
    uniform_values.1, uniform_values.2, log_four]
  ring

end Papers.arxiv_2611_30220.SSAExamples
