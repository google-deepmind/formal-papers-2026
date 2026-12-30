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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliExchange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite ancilla, entangled input and arbitrary measurable unitary controls
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

/-- Fields of `Drive` for A finite ancilla, entangled input and arbitrary measurable unitary
controls: `input`, `unit`, `U`, `strong`, `left`, `right`. -/
structure Drive (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- `Drive.input` has type `Q H`. -/
  input : Q H
  /-- `Drive.unit` has type `‖input‖ = 1`. -/
  unit : ‖input‖ = 1
  /-- `Drive.U` has type `ℝ → Op (Q H)`. -/
  U : ℝ → Op (Q H)
  /-- `Drive.strong` has type `StronglyMeasurable U`. -/
  strong : StronglyMeasurable U
  /-- `Drive.left` has type `∀ t, star (U t) * U t = 1`. -/
  left : ∀ t, star (U t) * U t = 1
  /-- `Drive.right` has type `∀ t, U t * star (U t) = 1`. -/
  right : ∀ t, U t * star (U t) = 1

namespace Drive
variable (R : Drive H)

/-- `axis` is given by `star (R.U t) * pauli k * R.U t`. -/
def axis (k : Fin 3) (t : ℝ) := star (R.U t) * pauli k * R.U t

theorem axis_self (k : Fin 3) (t : ℝ) : star (R.axis k t) = R.axis k t := by
  rw [axis,star_mul,star_mul,star_star,star_pauli,mul_assoc]

theorem axis_bound (k : Fin 3) (t : ℝ) : ‖R.axis k t‖ ≤ 1 := by
  have hu : ‖R.U t‖ ≤ 1 := by
    apply Volterra.iso_le
    rw [← ContinuousLinearMap.star_eq_adjoint,R.left]
  exact mul_contract (mul_contract ((norm_star _).le.trans hu) (norm_pauli _)) hu

/-- `system` in A finite ancilla, entangled input and arbitrary measurable unitary controls. -/
def system : Bath (Q H) 1 where
  e := R.input
  unit := R.unit
  field := R.axis
  hermitian k t u v := by
    have hs := R.axis_self k t
    rw [ContinuousLinearMap.star_eq_adjoint] at hs
    simpa only [hs] using ContinuousLinearMap.adjoint_inner_left (R.axis k t) v u
  bochner k := (show Continuous (fun A : Op (Q H) => star A * pauli k * A) from
    by fun_prop).comp_stronglyMeasurable R.strong
  bound := R.axis_bound

/-- `bare` in A finite ancilla, entangled input and arbitrary measurable unitary controls. -/
def bare : Drive ℂ where
  input := prepare false (1:ℂ)
  unit := (Register.prepare_unit _ _).trans norm_one
  U _ := 1
  strong := stronglyMeasurable_const
  left _ := by simp
  right _ := by simp

theorem bare_axis (k : Fin 3) (t : ℝ) : bare.system.field k t = pauli k := by
  change star (1:Op (Q ℂ)) * pauli k * 1 = _
  simp

theorem late_left (t : ℝ) : star (exchange * lift (R.U t)) * (exchange * lift (R.U t)) = 1 := by
  rw [star_mul,star_lift,exchange_star,mul_assoc,← mul_assoc exchange,
    exchange_square,one_mul,← lift_mul,R.left,lift_one]

theorem late_right (t : ℝ) : (exchange * lift (R.U t)) * star (exchange * lift (R.U t)) = 1 := by
  rw [star_mul,star_lift,exchange_star,mul_assoc,← mul_assoc (lift _),
    ← lift_mul,R.right,lift_one,one_mul,exchange_square]


end Drive
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
