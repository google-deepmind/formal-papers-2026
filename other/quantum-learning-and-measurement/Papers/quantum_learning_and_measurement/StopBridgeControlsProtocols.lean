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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsRaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}
open Phase.Certification.Integrated.Cuts
open Phase.Certification.Integrated.Cuts.Sequential
theorem Instrument.control (N : Instrument α) (hn : N.H = 1)
    {R : N.report.events.X → Event → ℝ → ℝ}
    (hm : N.report.Measurable R)
    (h : ∀ i, N.report.events.good i → Readout flex B (N.report.output X i) (R i)) :
    Readout flex B X (N.report.expected R) :=
  .process (C:=N.report.map) ⟨N.report.integrable,N.effect.trans hn⟩ N.report.events.full hm h

variable {M : ∀ i, Instrument (Circle.entry G i)}

/-- `Compatible` is given by `∀ Z : ℕ → Mat Slot, (∀ j, proc Repeat.gate.slice (Z j)) → ∑ i, ((M
i).H * Stream.tensor (onWord (Tester.calls G i) Z)).trace = 1`. -/
def Compatible (M : ∀ i, Instrument (Circle.entry G i)) :=
  ∀ Z : ℕ → Mat Slot, (∀ j, proc Repeat.gate.slice (Z j)) →
    ∑ i, ((M i).H * Stream.tensor (onWord (Tester.calls G i) Z)).trace = 1

theorem on_grid : OnGrid G (fun i => (M i).report) ↔ Compatible M := by
  simp only [OnGrid,Compatible,Instrument.effect]

theorem query {R : ∀ i, (M i).report.events.X → Event → ℝ → ℝ}
    (hn : 0 < n) (a : ℝ) (ha : Allowed flex B G) (hp : Compatible M)
    (hm : ∀ i, (M i).report.Measurable (R i))
    (h : ∀ i j, (M i).report.events.good j →
      Readout flex (B.erase (duration G i))
        (fun x => X x ⊗ₖ (M i).report.output (slots G a i) j x) (R i j)) :
    Readout flex B X (marginal (fun i => (M i).report.expected (R i))) :=
  .step hn a ha (on_grid.mpr hp) hm h

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
