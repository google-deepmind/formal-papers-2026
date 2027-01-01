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

public import Papers.quantum_learning_and_measurement.GateTetraReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The product record for arbitrary channel assignments and error tolerances
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open QuantumLearning.Reset.Ports

variable {n : ℕ}

/-- `readerRecord` is given by `fun b g => ∏ i, boxEffect b i (g i)`. -/
def readerRecord (n : ℕ) : Report n := fun b g => ∏ i, boxEffect b i (g i)

theorem reader_probability (b : Slots n) (g : Answers n) :
    readerRecord n b g =
    (built (strategy wire measure) g * Stream.tensor (productCalls b)).trace := by
  rw [built,Stream.tensor_pair]
  rfl

theorem reader_score (A B : Label → Mat Port) (m : ℕ) :
    boxRate (readerRecord n) A B m =
    pass (fun j => A j ⊗ₖ B j) (built (strategy wire measure) : Panel n) m := by
  unfold boxRate pass expected prob
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
  rw [reader_probability]
  rfl

lemma reader_positive (j : Label) : (strategy wire measure j).PosSemidef :=
  (valid_measure j).conjTranspose_mul_mul_same _

theorem reader_exact (n : ℕ) :
    boxRate (readerRecord n) (fun j => choiOp (gate j))
      (fun j => choiOp (gate j)) 0 = optimum^n := by
  rw [reader_score]
  change pass guess (built (strategy wire measure) : Panel n) 0 = _
  rw [pass_exact,repeat_score reader_positive,outcomes_eq,attained]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
