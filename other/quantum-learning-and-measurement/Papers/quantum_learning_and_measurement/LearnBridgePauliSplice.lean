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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliDrive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical implementation of one additional coherent time slot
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

namespace Drive
variable (R : Drive H) (C : Clock) (Yread : Bool)

/-- `insert` in physical implementation of one additional coherent time slot. -/
def insert (b : ℝ) : Drive (Q H) where
  input := prepare Yread R.input
  unit := (Register.prepare_unit _ _).trans R.unit
  U t := if t < b then gate (C.label t).1 (C.label t).2 else exchange * lift (R.U t)
  strong := StronglyMeasurable.ite (p := fun t => t < b) measurableSet_Iio
    (C.strong (f := fun j g _ => gate j g) (fun _ _ => stronglyMeasurable_const))
    ((show Continuous (fun A : Op (Q H) => exchange * lift A) from
      by fun_prop).comp_stronglyMeasurable R.strong)
  left t := by
    split
    · exact gate_inverse _ _
    exact R.late_left t
  right t := by
    split
    · exact inverse_gate _ _
    exact R.late_right t

theorem insert_field (b : ℝ) (k : Fin 3) (t : ℝ) :
    (R.insert C Yread b).system.field k t =
      (Register.expand R.system C Yread b).field k t := by
  by_cases h : t < b
  · rw [Register.early _ _ _ h]
    change (R.insert C Yread b).axis k t = _
    simp only [axis,insert,ite_eq_left h]
    rfl
  rw [Register.late _ _ _ (le_of_not_gt h)]
  change (R.insert C Yread b).axis k t = lift (R.axis k t)
  simp only [axis,insert,ite_eq_right h,exchange_conjugate]

omit [CompleteSpace H] in
theorem eq {X Y : Bath H 1} (he : X.e = Y.e) (hf : ∀ k t, X.field k t = Y.field k t) :
    X = Y := by
  have h : X.field = Y.field := funext fun k => funext (hf k)
  cases X
  cases Y
  cases he
  cases h
  rfl

theorem insert_system (b : ℝ) :
    (R.insert C Yread b).system = Register.expand R.system C Yread b :=
  eq rfl (R.insert_field C Yread b)


end Drive
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
