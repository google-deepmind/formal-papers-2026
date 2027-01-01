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

public import Papers.quantum_learning_and_measurement.PaperAuditWordLift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A measurement in the record basis
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAudit.Output

variable {b : Type} [Fintype b] [DecidableEq b]

/-- `pin` is given by `diagonal (fun i => if i = j then (1 : ℂ) else 0)`. -/
def pin (j : b) : Mat b :=
  diagonal (fun i => if i = j then (1 : ℂ) else 0)

omit [Fintype b] in
theorem pin_pos (j : b) : (pin j).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (if i = j then 1 else 0)
  split
  · exact zero_le_one
  · exact le_rfl

theorem pin_one : ∑ j : b, pin j = 1 := by
  ext i l
  by_cases e : i = l
  · subst l
    simp [Matrix.sum_apply, pin]
  · simp [Matrix.sum_apply, pin, e]

theorem pin_trace (j : b) (X : Mat b) :
    (pin j * X).trace = X j j := by
  simp [trace, pin, diagonal_mul, ite_mul]

omit [DecidableEq b] in
theorem recover {X Y : Mat b} (h : ∀ E : Mat b, (X * E).trace = (Y * E).trace) :
    X = Y := by
  classical
  ext i j
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using
    h (Matrix.single j i 1)

end QuantumLearning.PaperAudit.Output

end

end Papers.quantum_learning_and_measurement
