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

public import Papers.quantum_learning_and_measurement.ParityGatePaths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The six individual outputs and two cross terms of the ordered experiment
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

lemma read_I (f : Flag) : decoderᴴ * payload 1 f = e 0 f := read_payload 0 f
lemma read_X (f : Flag) : decoderᴴ * payload X f = e 1 f := read_payload 1 f
lemma read_Y (f : Flag) : decoderᴴ * payload Y f = e 2 f := read_payload 2 f
lemma read_Z (f : Flag) : decoderᴴ * payload Z f = e 3 f := read_payload 3 f

lemma out_XX : out X X = e 1 0 := by rw [out_X,read_X]
lemma out_YY : out Y Y = τ • e 1 0 + τ • e 2 1 := by
  rw [out_Y,gate_products.2.2.2.2.2.1,payload_negative,Matrix.mul_neg,read_X,read_Y]
  module
lemma out_XI : out X 1 = e 0 0 := by rw [out_X,read_I]
lemma out_IX : out 1 X = e 1 2 := by rw [out_I,read_X]
lemma out_XY : out X Y = e 2 0 := by rw [out_X,read_Y]

lemma out_YX : out Y X = -τ • e 2 0 + τ • e 1 1 := by
  have hh : X * Z = Y := by
    rw [← gate_products.2.2.2.1,← Matrix.mul_assoc,gate_products.1,Matrix.one_mul]
  rw [out_Y,hh,read_Y,read_X]

lemma out_YZ : out Y Z = τ • e 0 0 + τ • e 3 1 := by
  rw [out_Y,gate_products.2.2.1,payload_negative,Matrix.mul_neg,read_I,read_Z]
  module
lemma out_ZY : out Z Y = e 2 3 := by rw [out_Z,read_Y]
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
