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

public import Papers.quantum_learning_and_measurement.GateTetraGates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Discarding the second output
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `lift` is given by `Matrix.of fun i j => if i.2.1 = j.2.1 then A (i.1,i.2.2) (j.1,j.2.2) else
0`. -/
def lift (A : Mat Core) : Mat Space :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then A (i.1,i.2.2) (j.1,j.2.2) else 0

lemma lift_pair (A : Mat Core) (p q : Port) (Y : Mat Port) :
    (∑ i : Port, ∑ j : Port, lift A (p,i) (q,j) * Y j i) =
    ∑ i : D, ∑ j : D, A (p,i) (q,j) * traceOut Y j i := by
  have one (x i : D) :
      (∑ j : Port, lift A (p,(x,i)) (q,j) * Y j (x,i)) =
        ∑ j : D, A (p,i) (q,j) * Y (x,j) (x,i) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp [lift]
    intro y _ hy
    simp [lift,Ne.symm hy]
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [traceOut,of_apply,Finset.mul_sum]

lemma lift_trace (A : Mat Core) (X Y : Mat Port) :
    (lift A * (X ⊗ₖ Y)).trace =
    (A * (X ⊗ₖ traceOut Y)).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs =>
    arg 2; ext i; rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext i; rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [mul_left_comm _ (X q p), ← Finset.mul_sum, lift_pair]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
