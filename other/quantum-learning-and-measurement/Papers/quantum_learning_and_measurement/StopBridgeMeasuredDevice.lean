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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredOptimal
public import Papers.quantum_learning_and_measurement.StopBridgeCountedDevice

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
open Phase.Certification.Integrated.Cuts.Sequential
open Phase.Certification.Integrated.Cuts.Sequential.Instruments
variable {B : Register} {S : Events} {D : S.X → Register} {M : Instrument B S D}
/-- `instrument` is given by `⟨M.rank i,inferInstance,M.factors i⟩`. -/
def instrument (M : Instrument B S D) (i : S.X) : Operation B.X (D i).X :=
  ⟨M.rank i,inferInstance,M.factors i⟩

theorem normalized (h : M.Valid) : Normalized S.mass (instrument M) := by
  have he : (fun i => (instrument M i).pull 1) =
      (fun i => Phase.Certification.Integrated.Cuts.Operation.effect (M.factors i)) := by
    funext i
    simp only [Operation.pull,instrument,Matrix.mul_one]
    rfl
  exact ⟨by rw [he]; exact h.integrable,by rw [he]; exact h.total⟩

theorem pass (M : Instrument B S D) (i : S.X) (Q : Mat B.X) :
    (instrument M i).push Q = M.part Q i := rfl

/-- `Integrates` in the companion construction. -/
def Integrates (R : Family Ω E) :=
  ∀ {α I : Type} [Fintype α] [DecidableEq α] [MeasurableSpace I]
    {μ : Measure I} [IsFiniteMeasure μ] {good : I → Prop}
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {C : ∀ i, Operation α (A i)} {X : E → Mat α} {G : I → Ω → E → ℝ},
    Normalized μ C → (∀ᵐ i ∂μ, good i) →
    (∀ y x, AEStronglyMeasurable (fun i => G i y x) μ) →
    (∀ i, good i → R ((C i).push ∘ X) (G i)) → R X (Aggregate μ G)

omit [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Integrates.raw {R : Family Ω E} (hr : Integrates R)
    {A : ι → Register} (N : Readout B A)
    {Z : E → Mat B.X} {G : N.Event → Ω → E → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → R (fun x => N.transfer (Z x) i) (G i)) :
    R Z (Aggregate N.events.mass G) := by
  let _ : ∀ i : N.events.X, Fintype (N.output i).X := fun i => (N.output i).finite
  let _ : ∀ i : N.events.X, DecidableEq (N.output i).X := fun i => (N.output i).decide
  refine hr (A:=fun i : N.events.X => (N.output i).X) (normalized N.valid) N.events.full hm fun i
      hi => ?_
  have he : (instrument N.operation i).push ∘ Z = fun x => N.transfer (Z x) i :=
    funext fun x => N.transfer_eq (Z x) i
  rw [he]
  exact hn i hi

theorem integrates (T : Layout E) : Integrates (@Policy E _ _ Ω _ T) :=
  fun hn hg hm h => .process hn hg hm h

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
