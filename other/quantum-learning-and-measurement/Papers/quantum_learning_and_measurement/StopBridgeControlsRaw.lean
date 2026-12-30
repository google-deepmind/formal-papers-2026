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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsRealization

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
theorem readout_integrates (flex : Bool) (B : Multiset ℕ) :
    MeasurablePolicy.Integrates (@Readout flex B) :=
  fun hn hg hm h => .process hn hg hm h

theorem boundary {D : Register} {A : ι → Register}
    (N : Instruments.Readout D A) {Z : ℝ → Mat D.X} {R : N.Event → Event → ℝ → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => R i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → Readout flex B (fun x => N.transfer (Z x) i) (R i)) :
    Readout flex B Z (Aggregate N.events.mass R) :=
  MeasurablePolicy.Integrates.raw (R:=@Readout flex B) (readout_integrates flex B) N hm hn

/-- A CP-map-valued measure in each sector. Output dimensions may be
unbounded, with finite dimension at each outcome. -/
structure Instrument (α : Type) [Fintype α] [DecidableEq α] where
  /-- `Instrument.I` has type `Type`. -/
  I : Type
  /-- `Instrument.countable` has type `Countable I`. -/
  countable : Countable I
  /-- `Instrument.space` has type `I → Type`. -/
  space : I → Type
  /-- `Instrument.measurable` has type `∀ i, MeasurableSpace (space i)`. -/
  measurable : ∀ i, MeasurableSpace (space i)
  /-- `Instrument.output` has type `I → Register`. -/
  output : I → Register
  /-- `Instrument.sector` has type `∀ i, Sector (space i) α (output i).X`. -/
  sector : ∀ i, Sector (space i) α (output i).X
  /-- `Instrument.H` has type `Mat α`. -/
  H : Mat α
  /-- `Instrument.weight` has type `RawReport.Weight sector H`. -/
  weight : RawReport.Weight sector H
  /-- The set of accepted outcomes in each sector. -/
  accepted : ∀ i, Set (space i)
  /-- Almost every outcome in each sector is accepted. -/
  full : ∀ i, ∀ᵐ x ∂(sector i).mass, x ∈ accepted i

attribute [instance] Instrument.countable Instrument.measurable

namespace Instrument
variable (M : Instrument α)

/-- The outcome lies in the specified set for its sector. -/
def good (i : M.I) (x : M.space i) : Prop := x ∈ M.accepted i

/-- `report` is given by `RawReport.lift M.weight M.full`. -/
def report : Report α := RawReport.lift M.weight M.full

theorem effect : M.report.effect = M.H := RawReport.effect_lift M.weight M.full

theorem recover (Z : Mat α) (i : M.I) {s : Set (M.space i)} (hs : MeasurableSet s) :
    (∫ x in s, M.report.output (fun _ : Unit => Z) ⟨i,x⟩ () ∂(M.sector i).mass) =
      QuantumLearning.Reset.Reuse.Records.forward Z ((M.sector i).op s) :=
  RawReport.recover M.weight M.full Z i hs

end Instrument

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
