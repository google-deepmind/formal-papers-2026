/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.OrderPairNormalize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The reflection that makes a parallel total on two calls
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {F : Mat PairIx}

theorem both_trace (F : Mat PairIx) (x y : ℂ) :
    (both F * pairState x y).trace = (F * pairState x y).trace := by
  have hp : (pairState x y)ᵀ.submatrix Fin.rev Fin.rev = pairState x y := by
    ext i j
    rw [Matrix.submatrix_apply,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [pairState,qubit,high,mid,place,Fin.rev]
  let e : PairIx ≃ PairIx := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  have hh (A B : Mat PairIx) :
      (A.submatrix e e * B.submatrix e e).trace = (A * B).trace := by
    rw [Matrix.submatrix_mul_equiv A B e e e]
    exact e.sum_comp fun i => (A*B) i i
  have h := hh Fᵀ (pairState x y)ᵀ
  change (Fᵀ.submatrix Fin.rev Fin.rev * ((pairState x y)ᵀ.submatrix Fin.rev Fin.rev)).trace =
    (Fᵀ * (pairState x y)ᵀ).trace at h
  rw [hp,← Matrix.transpose_mul,trace_transpose,trace_mul_comm (pairState x y)] at h
  rw [both,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,h,smul_eq_mul]
  ring

theorem pair_diagonal (n : twoNormal F) : ∀ i j, i ≠ j → both F i j = 0 := by
  have h01 := pair_cancel n 0 1
  have h10 := pair_cancel n 1 0
  have h11 := pair_cancel n 1 1
  have h02 := pair_cancel n 0 2
  have h12 := pair_cancel n 1 2
  have h20 := pair_cancel n 2 0
  have h21 := pair_cancel n 2 1
  have h22 := pair_cancel n 2 2
  simp [pairEv, Fin.sum_univ_four, pick, code, topBit, botBit, place,
    high, mid, offset] at h01 h10 h11 h02 h12 h20 h21 h22
  intro i j h
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals simp [both,Fin.rev]
  · linear_combination h01
  · linear_combination h10
  · linear_combination h11
  · linear_combination h02
  · linear_combination h12
  · linear_combination h10
  · linear_combination h20
  · linear_combination h21
  · linear_combination h01
  · linear_combination h22
  · linear_combination h20
  · linear_combination h02

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
