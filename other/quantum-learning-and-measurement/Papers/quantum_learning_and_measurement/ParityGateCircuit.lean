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

public import Papers.quantum_learning_and_measurement.ParityGateOverlap
public import Papers.quantum_learning_and_measurement.ParityGatePaths
public import Papers.quantum_learning_and_measurement.ParityGateAxis
public import Papers.quantum_learning_and_measurement.ParityGateProjectors
public import Papers.quantum_learning_and_measurement.ParityGateAchieve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Link the optimal local instrument to the adaptive circuit model
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `ordered` in link the optimal local instrument to the adaptive circuit model. -/
def ordered : Recipe where
  prep := bell 1
  step := bridge
  read := rowK signedMeter
  init := bell_start
  mid := bridge_iso
  final := rows_complete meter_hermitian meter_iso

lemma read_coordinates (x : Col Joint) :
    response (rowK signedMeter) x = expectation (decoderᴴ * x) := by
  rw [rows_mean meter_hermitian meter_iso,expectation,overlapL]
  simp only [signedMeter,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem ordered_mean (k : Label) :
    ordered.signed k = expectation (out (pair k).1 (pair k).2) := by
  change response (rowK signedMeter) (beam (bell 1) bridge k) = _
  rw [read_coordinates,beam,first_action]
  rfl
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
