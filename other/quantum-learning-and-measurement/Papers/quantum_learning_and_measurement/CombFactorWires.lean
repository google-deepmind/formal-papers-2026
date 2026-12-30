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

public import Papers.quantum_learning_and_measurement.CombFactorAlgebra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Contraction of adaptive tester wires

A joint vector is stored as a rectangular array, indexed by tester memory
(including the latest received output) and device memory. An adaptive input
is an isometry from the tester's current memory to a new input and a retained
register. This represents coherent feedback as well as measurements with a
record. No normalization or independence is assumed in the contraction lemma.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Finset
open scoped Matrix Kronecker

variable {A B D E G H I R : Type}

/-- Hilbert--Schmidt pairing, conjugate linear on the left. -/
def overlap [Fintype I] [Fintype R] (X Y : Matrix I R ℂ) : ℂ := trace (Xᴴ * Y)

theorem overlap_sum [Fintype I] [Fintype R] (X Y : Matrix I R ℂ) :
    overlap X Y = ∑ r, ∑ i, star (X i r) * Y i r := by
  simp only [overlap, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]

theorem overlap_transpose [Fintype I] [Fintype R] (X Y : Matrix I R ℂ) :
    overlap Xᵀ Yᵀ = overlap X Y := by
  simp only [overlap_sum, transpose_apply]
  rw [sum_comm]

theorem overlap_regroup [Fintype B] [Fintype I] [Fintype R]
    (X Y : Matrix (B × I) R ℂ) :
    overlap (regroup X) (regroup Y) = overlap X Y := by
  simp only [overlap_sum, Fintype.sum_prod_type, regroup, of_apply]
  rw [sum_comm]

theorem overlap_ungroup [Fintype B] [Fintype I] [Fintype R]
    (X Y : Matrix I (B × R) ℂ) :
    overlap (ungroup X) (ungroup Y) = overlap X Y :=
  (overlap_regroup (ungroup X) (ungroup Y)).symm

theorem overlap_add [Fintype I] [Fintype R] (X Y Z : Matrix I R ℂ) :
    overlap X (Y + Z) = overlap X Y + overlap X Z := by
  rw [overlap, overlap, overlap, Matrix.mul_add, trace_add]

theorem overlap_iso [Fintype I] [DecidableEq I] [Fintype R] [Fintype G]
    (T : Matrix G I ℂ) (hT : Isometric T) (X Y : Matrix I R ℂ) :
    overlap (T * X) (T * Y) = overlap X Y := by
  rw [overlap, overlap, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul]

theorem overlap_test [Fintype G] [Fintype I] [Fintype R] (C : Matrix G I ℂ)
    (X Y : Matrix I R ℂ) :
    overlap (C * X) (C * Y) = trace (Cᴴ * C * Y * Xᴴ) := by
  rw [overlap, conjTranspose_mul, trace_mul_comm (Cᴴ * C * Y), Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem regroup_mul_carry [Fintype A] [DecidableEq A] [Fintype H]
    (X : Matrix (A × E) H ℂ) (Y : Matrix H R ℂ) :
    regroup X * carry A Y = regroup (X * Y) := by
  ext e ⟨a, r⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, carry, kronecker_apply,
    Matrix.one_apply, regroup, of_apply]
  simp

theorem regroup_carry_mul [Fintype B] [DecidableEq B] [Fintype I]
    (X : Matrix E I ℂ) (Y : Matrix (B × I) D ℂ) :
    regroup (carry B X * Y) = X * regroup Y := by
  ext e ⟨b, d⟩
  simp only [regroup, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    carry, kronecker_apply, Matrix.one_apply]
  simp

theorem trace_carry_mul [Fintype B] [DecidableEq B] [Fintype I]
    (X : Matrix I I ℂ) (Y : Matrix (B × I) (B × I) ℂ) :
    trace (carry B X * Y) = trace (X * traceOut Y) := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, carry,
    kronecker_apply, Matrix.one_apply, traceOut, of_apply]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
      ↓reduceIte, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

section Interaction

variable [Fintype A] [Fintype G] [Fintype R]

/-- Joint state immediately before the gate, with the tester register
on the column side, so the gate acts by ordinary left multiplication. -/
def incoming (T : Matrix (A × E) G ℂ) (ψ : Matrix G R ℂ) : Matrix (A × R) E ℂ :=
  (regroup (T * ψ))ᵀ

/-- One adaptive interaction. The device is not given the retained register E. -/
def interact (U : Matrix (B × D) (A × R) ℂ)
    (T : Matrix (A × E) G ℂ) (ψ : Matrix G R ℂ) : Matrix (B × E) D ℂ :=
  ungroup (U * incoming T ψ)ᵀ

/-- The same joint state obtained by contracting the tester wires against
the serial device amplitude. This identity holds for arbitrary matrices. -/
theorem interact_eq [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype H]
    (U : Matrix (B × D) (A × R) ℂ) (T : Matrix (A × E) G ℂ)
    (C : Matrix G H ℂ) (W : Matrix H R ℂ) :
    interact U T (C * W) = carry B (regroup (T * C)) * assemble W U := by
  apply_fun regroup using (show Function.Injective
    (regroup : Matrix (B × E) D ℂ → Matrix E (B × D) ℂ) from
      Function.LeftInverse.injective (fun X => ungroup_regroup X))
  rw [interact, regroup_ungroup, transpose_mul, incoming, transpose_transpose,
    regroup_carry_mul, assemble, regroup_ungroup, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, regroup_mul_carry]

theorem overlap_incoming [Fintype E] [DecidableEq G] (T : Matrix (A × E) G ℂ)
    (hT : Isometric T) (ψ χ : Matrix G R ℂ) :
    overlap (incoming T ψ) (incoming T χ) = overlap ψ χ := by
  rw [incoming, incoming, overlap_transpose, overlap_regroup, overlap_iso T hT]

end Interaction

/-- If the latest Choi matrix satisfies its partial trace constraint,
normalization on that prefix reduces to normalization one turn earlier. -/
theorem normalization_step [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype G] [DecidableEq G] [Fintype E] [Fintype H]
    (C : Matrix G H ℂ) (T : Matrix (A × E) G ℂ) (hT : Isometric T)
    (J : Matrix (B × A × H) (B × A × H) ℂ) (K : Matrix H H ℂ)
    (hj : traceOut J = carry A K) :
    trace ((carry B (regroup (T * C)))ᴴ * carry B (regroup (T * C)) * J) =
      trace (Cᴴ * C * K) := by
  rw [carry_adjoint, carry_mul, trace_carry_mul, hj, Matrix.mul_assoc,
    regroup_mul_carry, ← overlap, overlap_regroup, Matrix.mul_assoc,
    overlap_iso T hT, overlap, Matrix.mul_assoc]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
