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

public import Papers.quantum_learning_and_measurement.OrderOrbit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relabelling, reflection and the law of a three-slot experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


theorem turn3 (i : Ix) : turn (turn (turn i)) = i := by
  fin_cases i <;> rfl

theorem sw2 (i : Ix) : firstTwo (firstTwo i) = i := by
  fin_cases i <;> rfl

theorem rev2 (i : Ix) : flipBits (flipBits i) = i := by
  fin_cases i <;> rfl

/-- `cycleIx` is given by `⟨turn,fun i => turn (turn i), turn3,turn3⟩`. -/
def cycleIx : Ix ≃ Ix := ⟨turn,fun i => turn (turn i), turn3,turn3⟩
/-- `swapIx` is given by `⟨firstTwo,firstTwo,sw2,sw2⟩`. -/
def swapIx : Ix ≃ Ix := ⟨firstTwo,firstTwo,sw2,sw2⟩
/-- `oppositeIx` is given by `⟨flipBits,flipBits,rev2,rev2⟩`. -/
def oppositeIx : Ix ≃ Ix := ⟨flipBits,flipBits,rev2,rev2⟩

theorem bits (i : Ix) :
    high (turn i) = mid i ∧ mid (turn i) = low i ∧ low (turn i) = high i ∧
    high (firstTwo i) = mid i ∧ mid (firstTwo i) = high i ∧ low (firstTwo i) = low i ∧
    high (flipBits i) = Fin.rev (high i) ∧ mid (flipBits i) = Fin.rev (mid i) ∧
    low (flipBits i) = Fin.rev (low i) ∧
    flipBits (turn i) = turn (flipBits i) ∧ flipBits (firstTwo i) = firstTwo (flipBits i) := by
  fin_cases i <;> decide +kernel

theorem reverse_code (i j : Fin 2) : code (Fin.rev j) (Fin.rev i) = code i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem trace_permute (M N : CM) (e : Ix ≃ Ix) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  rw [Matrix.submatrix_mul_equiv M N e e e]
  exact e.sum_comp fun i => (M*N) i i

theorem trace_reflect (M N : CM) :
    (reflect M * reflect N).trace = (M*N).trace := by
  refine (trace_permute Mᵀ Nᵀ oppositeIx).trans ?_
  rw [← Matrix.transpose_mul, trace_transpose, trace_mul_comm]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
