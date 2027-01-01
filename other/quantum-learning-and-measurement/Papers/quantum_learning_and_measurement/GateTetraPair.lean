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

public import Papers.quantum_learning_and_measurement.GateTetraTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The integer Gram test
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


/-- `ket` is given by `raw g i.1.1 i.1.2 * raw g i.2.1 i.2.2`. -/
def ket (g : Label) (i : Space) : ℤ :=
  raw g i.1.1 i.1.2 * raw g i.2.1 i.2.2

/-- `pair` is given by `∑ i : Space, ket g i * ∑ j : Space, w i j * ket k j`. -/
def pair (g k : Label) : ℤ :=
  ∑ i : Space, ket g i * ∑ j : Space, w i j * ket k j

theorem pair_exact : ∀ g k : Label,
    pair g k = if g = k then Z*489^4 else 0 := by decide +kernel

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
