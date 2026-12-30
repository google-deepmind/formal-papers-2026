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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Swapping the exposed two-dimensional factor with a stored spin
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

/-- `exchange` is given by `join (join (first.comp first) (first.comp second)) (join (second.comp
first) (second.comp second))`. -/
def exchange : Op (Q (Q H)) :=
  join (join (first.comp first) (first.comp second))
    (join (second.comp first) (second.comp second))

omit [CompleteSpace H] in
theorem exchange_square : (exchange : Op (Q (Q H))) * exchange = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem exchange_star : star (exchange : Op (Q (Q H))) = exchange := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  simp only [exchange,inner_apply,fst_join,snd_join,ContinuousLinearMap.comp_apply,
    fst_apply,snd_apply]
  abel

omit [CompleteSpace H] in
theorem exchange_pauli (k : Fin 3) :
    (exchange : Op (Q (Q H))) * pauli k * exchange = lift (pauli k) := by
  fin_cases k <;> apply ContinuousLinearMap.ext <;> intro v <;> rfl

omit [CompleteSpace H] in
theorem lift_one : lift (1 : Op H) = 1 := diag_one

omit [CompleteSpace H] in
theorem lift_mul (A B : Op H) : lift (A*B) = lift A * lift B := diag_mul _ _ _ _

theorem exchange_conjugate (A : Op (Q H)) (k : Fin 3) :
    star (exchange * lift A) * pauli k * (exchange * lift A) =
      lift (star A * pauli k * A) := by
  rw [star_mul,exchange_star,star_lift,lift_mul,lift_mul,← exchange_pauli]
  simp only [mul_assoc]


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
