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

public import Papers.quantum_learning_and_measurement.GateTetraLift
public import Papers.quantum_learning_and_measurement.GateTetraTable
public import Papers.quantum_learning_and_measurement.GateTetraFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Partial traces of the two orientations
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `flip` is given by `A.submatrix (Equiv.prodComm Port Port) (Equiv.prodComm Port Port)`. -/
def flip (A : Mat Space) : Mat Space :=
  A.submatrix (Equiv.prodComm Port Port) (Equiv.prodComm Port Port)

lemma flip_trace (A : Mat Space) (X Y : Mat Port) :
    (flip A * (X ⊗ₖ Y)).trace = (A * (Y ⊗ₖ X)).trace := by
  have he : X ⊗ₖ Y = flip (Y ⊗ₖ X) := by
    ext i j
    change X i.1 j.1 * Y i.2 j.2 = Y i.2 j.2 * X i.1 j.1
    exact mul_comm _ _
  rw [he,flip,flip,submatrix_mul_equiv]
  exact Equiv.sum_comp (Equiv.prodComm Port Port) (fun i => (A * (Y ⊗ₖ X)) i i)

lemma trace_channel {X : Mat Port} (hx : Channel X) : X.trace = 3 := by
  rw [← foldTrace,hx.2,trace_one]
  norm_num [D]

lemma num_trace (X : Mat Port) :
    (ofInt N * (X ⊗ₖ (1 : Mat D))).trace = 64 * X.trace := by
  have he (i j : Port) :
      (∑ x : D, ofInt N (i,x) (j,x)) = if i = j then (64:ℂ) else 0 := by
    simp only [ofInt,of_apply,Fin.sum_univ_three,← Int.cast_add,tableTrace]
    split <;> norm_num
  simp only [trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext x; rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,he]

lemma test_trace {X Y : Mat Port} (hx : Channel X) (hy : Channel Y) :
    (lift (ofInt N) * (X ⊗ₖ Y)).trace = 192 := by
  rw [lift_trace,hy.2,num_trace,trace_channel hx]
  norm_num

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
