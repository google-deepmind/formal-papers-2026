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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredArchive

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
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem count_branch [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {C : ∀ i, Operation α (A i)} (hc : Complete C) :
    Normalized Measure.count C :=
  ⟨Integrable.of_finite,(integral_count _).trans hc⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Ω] in
theorem marginal_count [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (G : ι → Ω → E → ℝ) : marginal G = Aggregate Measure.count G :=
  funext fun _ => funext fun _ => (integral_count _).symm

theorem finite (h : Archive Ω T X P) : Policy Ω T X P := by
  induction h with
  | measure _ hh => exact .measure _ hh
  | @process α I _ _ _ A _ _ C t X G hc _ ih =>
    let _ : MeasurableSpace I := ⊤
    let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    rw [marginal_count]
    exact .process (count_branch hc) (good:=fun _ => True) (Filter.Eventually.of_forall fun _ =>
        trivial)
      (fun _ _ => Integrable.of_finite.aestronglyMeasurable) (fun i _ => ih i)
  | step hc _ ih => exact .step hc ih

theorem equivalent (hx : ∀ x, (X x).PosSemidef) :
    Policy Ω T X P ↔ Archive Ω T X P := ⟨fun h => h.reduce hx,finite⟩

/-- `Measured` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
X.PosSemidef ∧ X.trace = 1 ∧ Policy Ω T (fun _ => X) P`. -/
def Measured (T : Layout E) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Policy Ω T (fun _ => X) P

theorem measured_iff : Measured T P ↔ Physical T P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,h.reduce fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,finite h⟩

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
