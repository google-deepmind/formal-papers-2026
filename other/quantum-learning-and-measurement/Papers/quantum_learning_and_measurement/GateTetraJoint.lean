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

public import Papers.quantum_learning_and_measurement.GateTetraEffects
public import Papers.quantum_learning_and_measurement.GateTetraNormalize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A two-slot general tester with zero error
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `route` in A two-slot general tester with zero error. -/
def route : Slots 2 D ≃ Space where
  toFun s := (s 0,s 1)
  invFun p := ![p.1,p.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- `routed` is given by `H.submatrix route route`. -/
def routed (H : Mat Space) : Mat (Slots 2 D) := H.submatrix route route

lemma routed_sum (H : Label → Mat Space) : (∑ g, routed (H g)) = routed (∑ g, H g) := by
  ext
  simp [routed,Matrix.sum_apply]

lemma routed_trace (H : Mat Space) (X : Fin 2 → Mat Port) :
    (routed H * Phase.tensor X).trace = (H * (X 0 ⊗ₖ X 1)).trace := by
  have ht : Phase.tensor X = routed (X 0 ⊗ₖ X 1) := by
    ext i j
    simp [routed,Phase.tensor,Fin.prod_univ_two]
    rfl
  rw [ht,routed,routed,submatrix_mul_equiv]
  exact route.sum_comp fun i => (H * (X 0 ⊗ₖ X 1)) i i

theorem admissible : JointTester (fun g => routed (effect g)) := by
  refine ⟨fun g => (valid_effect g).submatrix _, fun X h => ?_⟩
  rw [routed_sum,total,routed_trace]
  exact normalized_W (h 0) (h 1)

lemma gate_prob (A : Mat Space) (g : Label) :
    (A * (choiOp (gate g) ⊗ₖ choiOp (gate g))).trace = (Sᴴ * A * S) g g := by
  rw [choiOp, ← product_outer,trace_outer,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [dotProduct,mulVec,conjTranspose_apply,S,of_apply,Pi.star_apply,Matrix.mul_apply]

theorem perfect (g k : Label) :
    (routed (effect g) * copies 2 (choiOp (gate k))).trace = if g = k then 1 else 0 := by
  rw [copies,routed_trace,gate_prob,classified]
  simp [P,eq_comm]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
