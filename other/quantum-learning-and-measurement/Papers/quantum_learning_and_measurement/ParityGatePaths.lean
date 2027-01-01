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

public import Papers.quantum_learning_and_measurement.ParityGateMix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The ordered output paths on the Pauli basis
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `out` is given by `decoderᴴ * applyGate B (bridge * bell A)`. -/
def out (A B : G) := decoderᴴ * applyGate B (bridge * bell A)

lemma read_payload (i f : Flag) : decoderᴴ * payload (pauli i) f = e i f := by
  rw [← decoder_col,← Matrix.mul_assoc,decoder_unit,Matrix.one_mul]

lemma out_I (B : G) : out 1 B = decoderᴴ * payload B 2 := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 0)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * unitCol (0,2)) = _
  rw [decoder_col,payload_gate]
  change decoderᴴ * payload (B*1) 2 = _
  rw [Matrix.mul_one]

lemma out_X (B : G) : out X B = decoderᴴ * payload B 0 := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 1)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * unitCol (0,0)) = _
  rw [decoder_col,payload_gate]
  change decoderᴴ * payload (B*1) 0 = _
  rw [Matrix.mul_one]

lemma out_Y (B : G) :
    out Y B = -τ • (decoderᴴ * payload (B*Z) 0) + τ • (decoderᴴ * payload B 1) := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 2)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * (-τ • unitCol (3,0) + τ • unitCol (0,1))) = _
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,decoder_col,decoder_col]
  have ha (x y : Col Joint) : applyGate B (-τ • x + τ • y) =
      -τ • applyGate B x + τ • applyGate B y := by
    rw [applyGate, Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
    rfl
  rw [ha,payload_gate,payload_gate,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  have h : pauli 0 = 1 := rfl
  rw [h, Matrix.mul_one]
  rfl

lemma out_Z (B : G) : out Z B = decoderᴴ * payload B 3 := by
  change decoderᴴ * applyGate B (bridge * bell (pauli 3)) = _
  rw [bridge_col]
  change decoderᴴ * applyGate B (decoder * unitCol (0,3)) = _
  rw [decoder_col,payload_gate]
  change decoderᴴ * payload (B*1) 3 = _
  rw [Matrix.mul_one]
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
