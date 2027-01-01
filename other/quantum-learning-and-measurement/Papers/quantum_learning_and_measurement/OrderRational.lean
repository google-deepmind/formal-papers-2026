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

public import Papers.quantum_learning_and_measurement.OrderCube
public import Papers.quantum_learning_and_measurement.OrderSlice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact rational arithmetic for tensors of three qubit channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- Abbreviation for `Matrix (Fin 8) (Fin 8) ℚ`. -/
abbrev QMatrix := Matrix (Fin 8) (Fin 8) ℚ

/-- `dot8` is given by `M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j + M i 4 * N
4 j + M i 5 * N 5 j + M i 6 * N 6 j + M i 7 * N 7 j`. -/
def dot8 (M N : QMatrix) (i j : Fin 8) : ℚ :=
  M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j + M i 4 * N 4 j + M i 5 * N 5 j +
      M i 6 * N 6 j + M i 7 * N 7 j

theorem check8 (M N P : QMatrix) (h : ∀ i j, dot8 M N i j = P i j + (0 : ℚ)) : M*N = P := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_eight]
  simpa only [dot8, add_zero] using h i j

/-- `corr` has type `QMatrix` in exact rational arithmetic for tensors of three qubit channels. -/
def corr : QMatrix := !![1, 3/4, 3/4, 9/16, 3/4, 9/16, 9/16, 27/64;
  3/4, 1, 9/16, 3/4, 9/16, 3/4, 27/64, 9/16;
  3/4, 9/16, 1, 3/4, 9/16, 27/64, 3/4, 9/16;
  9/16, 3/4, 3/4, 1, 27/64, 9/16, 9/16, 3/4;
  3/4, 9/16, 9/16, 27/64, 1, 3/4, 3/4, 9/16;
  9/16, 3/4, 27/64, 9/16, 3/4, 1, 9/16, 3/4;
  9/16, 27/64, 3/4, 9/16, 3/4, 9/16, 1, 3/4;
  27/64, 9/16, 9/16, 3/4, 9/16, 3/4, 3/4, 1]

/-- `tangent` has type `QMatrix` in exact rational arithmetic for tensors of three qubit channels.
-/
def tangent : QMatrix := !![0, -3/4, -3/4, -9/8, -3/4, -9/8, -9/8, -81/64;
  3/4, 0, 0, -3/4, 0, -3/4, -27/64, -9/8;
  3/4, 0, 0, -3/4, 0, -27/64, -3/4, -9/8;
  9/8, 3/4, 3/4, 0, 27/64, 0, 0, -3/4;
  3/4, 0, 0, -27/64, 0, -3/4, -3/4, -9/8;
  9/8, 3/4, 27/64, 0, 3/4, 0, 0, -3/4;
  9/8, 27/64, 3/4, 0, 3/4, 0, 0, -3/4;
  81/64, 9/8, 9/8, 3/4, 9/8, 3/4, 3/4, 0]

/-- `weight` is given by `![0, 1, 1, 2, 1, 2, 2, 3]`. -/
def weight : Fin 8 → ℚ := ![0, 1, 1, 2, 1, 2, 2, 3]


theorem phase_commutator :
    diagonal weight * corr - corr * diagonal weight = tangent := by
  have q : ∀ i j : Fin 8, weight i * corr i j - corr i j * weight j = tangent i j + (0 : ℚ) := by
    decide +kernel
  ext i j
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
  simpa using q i j

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
