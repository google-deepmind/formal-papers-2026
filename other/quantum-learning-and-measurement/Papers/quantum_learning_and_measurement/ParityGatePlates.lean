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

public import Papers.quantum_learning_and_measurement.ParityGateMix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The real reflection for the two overlapping paths
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- Abbreviation for `(0,0)`. -/
abbrev leftKey : Logical := (0,0)
/-- Abbreviation for `(3,1)`. -/
abbrev rightKey : Logical := (3,1)

/-- `dark` is given by `decide (i = (2,0) ∨ i = (1,1) ∨ i = (2,3))`. -/
def dark (i : Logical) : Bool :=
  decide (i = (2,0) ∨ i = (1,1) ∨ i = (2,3))

/-- `axis` is given by `if i = leftKey then τ • (unitCol leftKey - unitCol rightKey) else if i =
rightKey then -(τ • (unitCol leftKey + unitCol rightKey)) else (bitSign (dark i):ℂ) • unitCol i`.
-/
def axis (i : Logical) : Col Logical :=
  if i = leftKey then τ • (unitCol leftKey - unitCol rightKey)
  else if i = rightKey then -(τ • (unitCol leftKey + unitCol rightKey))
  else (bitSign (dark i):ℂ) • unitCol i

/-- `observable` is given by `lay axis`. -/
def observable := lay axis

lemma axis_left : observable * unitCol leftKey = τ • (unitCol leftKey - unitCol rightKey) := by
  rw [observable,lay_eval,axis,ite_eq_left rfl]

lemma axis_right : observable * unitCol rightKey = -(τ • (unitCol leftKey + unitCol rightKey)) := by
  rw [observable,lay_eval,axis,ite_eq_right (by decide : rightKey ≠ leftKey),ite_eq_left rfl]

lemma axis_other (i : Logical) (hl : i ≠ leftKey) (hr : i ≠ rightKey) :
    observable * unitCol i = (bitSign (dark i):ℂ) • unitCol i := by
  rw [observable,lay_eval,axis,ite_eq_right hl,ite_eq_right hr]

lemma observable_square : observable * observable = 1 := by
  have h (i : Logical) : (observable * observable)*unitCol i = unitCol i := by
    rw [Matrix.mul_assoc]
    by_cases hl : i = leftKey
    · subst i
      rw [axis_left,Matrix.mul_smul,Matrix.mul_sub,axis_left,axis_right]
      simp only [smul_sub,smul_neg,smul_smul,tau_self]
      module
    by_cases hr : i = rightKey
    · subst i
      rw [axis_right,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_add,axis_left,axis_right]
      simp only [smul_add,smul_neg,smul_smul,tau_self]
      module
    rw [axis_other i hl hr,Matrix.mul_smul,axis_other i hl hr]
    cases dark i <;> simp [bitSign]
  ext i j
  have hc := congrArg (fun M : Col Logical => M i ()) (h j)
  change ((observable * observable)*unitCol j) i () = _ at hc
  rw [mul_unitCol] at hc
  simpa [unitCol,Matrix.one_apply] using hc
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
