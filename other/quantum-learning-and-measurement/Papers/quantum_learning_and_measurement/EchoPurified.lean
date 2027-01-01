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

public import Papers.quantum_learning_and_measurement.EchoDistance
public import Papers.quantum_learning_and_measurement.EchoReset

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Collective trace distance for the actual reset state
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor (Ket)
open QuantumLearning.Block.Lower

variable {h : Type} [Fintype h] [DecidableEq h] {T S A : Ket h}

theorem purified_trace {b x : ℝ} (ht : ‖T‖ = 1) (ha : ‖A‖ = 1)
    (hs : ‖S‖ ≤ 1) (hb : ‖S - T‖ ≤ b) (hx : ‖A - T‖ ≤ x)
    (hp : 1 - ‖S‖ ^ 2 ≤ x ^ 2) (n : ℕ) :
    traceNorm (copies n (outerKet T) - copies n (resetState S A))/2 ≤
      Real.sqrt (n * (b^2 + x^4)) := by
  apply trace_repeat (outer_positive T) (reset_positive hs A) _ (reset_normal _ ha)
  · rw [reset_pair]
    exact echo_overlap ht ha hs hb hx hp
  rw [outer_normal,ht,one_pow,Complex.ofReal_one]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
