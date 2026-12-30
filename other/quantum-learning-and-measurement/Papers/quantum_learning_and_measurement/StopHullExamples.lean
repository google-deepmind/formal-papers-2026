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

public import Papers.quantum_learning_and_measurement.StopHullPacked

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The three-duration example with exact rational continuation values.
The computed atoms attain the optimum over all real distributions. -/

namespace QuantumLearning.StopHull

/-- `exA` in the companion construction. -/
def exA : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

/-- `exB` in the companion construction. -/
def exB : ℕ → ℚ
  | 1 => 22
  | 2 => 37/2
  | _ => 11/2

theorem sample : pack exA exB 3 =
    (905/37,[(3,196/1369),(2,480/1369),(1,693/1369)]) := by
  decide +kernel

theorem sample_optimal : Optimal 3 (embed exA) (embed exB) (↑(905/37 : ℚ))
    (fun i => ↑(lookup i ([(3,196/1369),(2,480/1369),(1,693/1369)] : Atoms ℚ))) := by
  have ha : Monotone exA := by
    apply monotone_nat_of_le_succ
    rintro (_|_|_|i) <;> norm_num [exA]
  have h := (sparse_bellman (A := exA) rfl ha exB (show 0 < 3 by decide)).2.2
  rw [sample] at h
  exact h


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
