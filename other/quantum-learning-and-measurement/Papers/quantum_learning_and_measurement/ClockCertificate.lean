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

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact row test for the probability of reaching prescribed time bins

Integer state i from 0 to 30 represents discrepancy i − 15.
The transition weights below are Poisson(32) probabilities with the
common denominator 62! exp(32) removed. Using 27183 / 10000 as an
upper bound for exp(1) gives the displayed integer inequalities.
-/

namespace QuantumLearning.ClockCertificate
open Finset

/-- Quadratic weight at discrepancy i minus fifteen. -/
def weight (i : ℕ) : ℕ := (i+1)*(31-i)
/-- Integer factorial ratio used to clear the Poisson denominators through index 62. -/
def scale (n : ℕ) : ℕ := Nat.factorial 62 / Nat.factorial n
/-- Weighted row sum after clearing the common Poisson denominator. -/
def row (i : ℕ) : ℕ :=
  ∑ j ∈ range 31, scale (32+j-i) * 32^(32+j-i) * weight j

theorem row_bound : ∀ i : Fin 31,
    20 * 10000^32 * row i.val ≥
    17 * 27183^32 * Nat.factorial 62 * weight i.val := by
  decide +kernel

end QuantumLearning.ClockCertificate

end Papers.quantum_learning_and_measurement
