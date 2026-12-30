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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open Phase.Certification.Integrated.Cuts.Sequential
variable [DecidableEq α] [DecidableEq β]
namespace Report
private def atom : Events where
  X := Unit
  measurable := ⊤
  mass := Measure.count
  finite := inferInstance
  accepted := Set.univ
  full := Filter.Eventually.of_forall fun _ => trivial

private instance : MeasurableSingletonClass atom.X := ⟨fun _ => trivial⟩

/-- `single` has type `Report β` in the companion construction. -/
def single (C : Operation β α) : Report β where
  events := {
    X := Unit
    measurable := ⊤
    mass := Measure.count
    finite := inferInstance
    accepted := Set.univ
    full := Filter.Eventually.of_forall fun _ => trivial }
  system _ := ⟨α,inferInstance,inferInstance⟩
  map _ := C
  integrable := by
    let _ : Fintype atom.X := inferInstanceAs (Fintype Unit)
    exact Integrable.of_finite

theorem single_effect (C : Operation β α) : (single C).effect = C.pull 1 := by
  let _ : Fintype atom.X := inferInstanceAs (Fintype Unit)
  let _ : Unique atom.X := inferInstanceAs (Unique Unit)
  change (∫ _ : atom.X, C.pull 1 ∂Measure.count) = _
  rw [integral_count,Fintype.sum_unique]

omit [Fintype Ω] in
theorem single_expected (C : Operation β α) (P : Ω → E → ℝ) :
    (single C).expected (fun _ => P) = P := by
  let _ : Fintype atom.X := inferInstanceAs (Fintype Unit)
  let _ : Unique atom.X := inferInstanceAs (Unique Unit)
  funext y x
  change (∫ _ : atom.X, P y x ∂Measure.count) = _
  rw [integral_count,Fintype.sum_unique]

omit [Fintype Ω] in
theorem single_measurable (C : Operation β α) (P : Ω → E → ℝ) :
    (single C).Measurable (fun _ => P) :=
  fun _ _ => aestronglyMeasurable_const

end Report
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
