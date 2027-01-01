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

public import Papers.quantum_learning_and_measurement.OrderSix
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operators on the two-dimensional Choi support
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- Abbreviation for `Fin 3 → ℂ`. -/
abbrev Wire := Fin 3 → ℂ
/-- `phase` is given by `![1,z,conj z]`. -/
def phase (z : ℂ) : Wire := ![1,z,conj z]

/-- `pick` is given by `fun j => if j = k then 1 else 0`. -/
def pick (k : Fin 3) : Wire := fun j => if j = k then 1 else 0
/-- `offset` is given by `if k = 0 then 1 else 0`. -/
def offset (k : Fin 3) : ℂ := if k = 0 then 1 else 0

/-- Code of the matrix entry multiplying the effect at (i,j). -/
def code (i j : Fin 2) : Fin 3 :=
  if i = j then 0 else if i = 0 then 1 else 2

/-- `qubit` is given by `(!![1,conj z; z,1] : Matrix (Fin 2) (Fin 2) ℂ)`. -/
def qubit (z : ℂ) := (!![1,conj z; z,1] : Matrix (Fin 2) (Fin 2) ℂ)

theorem on_support (z : ℂ) (i j : Fin 2) : phase z (code i j) = qubit z j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem wire_zero : pick 0 = phase 0 := by
  funext i
  fin_cases i <;> simp [pick,phase]

theorem wire_one :
    pick 1 = (1/2 : ℂ) • (phase 1 + (-Complex.I) • phase Complex.I +
      (Complex.I - 1) • phase 0) := by
  funext i
  fin_cases i <;> simp [pick,phase] <;> ring

theorem wire_two :
    pick 2 = (1/2 : ℂ) • (phase 1 + Complex.I • phase Complex.I +
      (-Complex.I - 1) • phase 0) := by
  funext i
  fin_cases i <;> simp [pick,phase] <;> ring

/-- Three actual processes suffice to extract each coefficient. -/
theorem coefficient (f : Wire →ₗ[ℂ] ℂ) (z : ℂ)
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → f (phase t) = z) (k : Fin 3) :
    f (pick k) = offset k * z := by
  have h₀ := h 0 (by simp)
  have h₁ := h 1 (by simp)
  have hi := h Complex.I (by simp)
  fin_cases k <;> simp [wire_zero,wire_one,wire_two, h₀,h₁,hi,offset] <;> ring

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
