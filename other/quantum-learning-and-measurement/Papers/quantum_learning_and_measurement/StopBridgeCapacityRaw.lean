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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
open Phase.Certification.Integrated.Cuts
open Phase.Certification.Integrated.Cuts.Sequential
theorem Program.control {U : Type}
    {Z : Certification.Integrated.Cuts.Sequential.Register}
    {T : U → Certification.Integrated.Cuts.Sequential.Register}
    (N : Instruments.Readout Z T) {X : Θ → Mat Z.X} {R : N.Event → Ω → Θ → ℝ}
    (hm : ∀ y x, AEStronglyMeasurable (fun i => R i y x) N.events.mass)
    (hn : ∀ i, N.events.good i → Program f Ω ks (fun x => N.transfer (X x) i) (R i)) :
    Program f Ω ks X (Aggregate N.events.mass R) :=
  MeasurablePolicy.Integrates.raw (R:=@Program D Θ _ _ f Ω _ ks) (Program.integrates f ks) N hm hn

/-- A CP instrument on the incoming memory and a single channel slot.
The separate outcome spaces may represent different register widths. -/
structure Raw (D A : Type) [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] where
  /-- `Raw.I` has type `Type`. -/
  I : Type
  /-- `Raw.countable` has type `Countable I`. -/
  countable : Countable I
  /-- `Raw.space` has type `I → Type`. -/
  space : I → Type
  /-- `Raw.measurable` has type `∀ i, MeasurableSpace (space i)`. -/
  measurable : ∀ i, MeasurableSpace (space i)
  /-- `Raw.output` has type `I → Certification.Integrated.Cuts.Sequential.Register`. -/
  output : I → Certification.Integrated.Cuts.Sequential.Register
  /-- `Raw.sector` has type `∀ i, Sector (space i) (Entry D A) (output i).X`. -/
  sector : ∀ i, Sector (space i) (Entry D A) (output i).X
  /-- `Raw.H` has type `Mat (Entry D A)`. -/
  H : Mat (Entry D A)
  /-- `Raw.weight` has type `RawReport.Weight sector H`. -/
  weight : RawReport.Weight sector H
  /-- `Raw.valid` has type `Admissible H`. -/
  valid : Admissible H
  /-- The set of accepted outcomes in each sector. -/
  accepted : ∀ i, Set (space i)
  /-- Almost every outcome in each sector is accepted. -/
  full : ∀ i, ∀ᵐ x ∂(sector i).mass, x ∈ accepted i

attribute [instance] Raw.countable Raw.measurable

namespace Raw
variable (T : Raw D A)

/-- The outcome lies in the specified set for its sector. -/
def good (i : T.I) (x : T.space i) : Prop := x ∈ T.accepted i

/-- `report` is given by `RawReport.lift T.weight T.full`. -/
def report := RawReport.lift T.weight T.full

theorem allowed : Allowed T.report := by
  rw [Allowed,report,RawReport.effect_lift]
  exact T.valid

theorem recover (K : Mat (D × D)) (Z : Mat A) (i : T.I) {s : Set (T.space i)}
    (hs : MeasurableSet s) :
    (∫ x in s, T.report.output (fun _ : Unit => K ⊗ₖ Z) ⟨i,x⟩ () ∂(T.sector i).mass) =
      forward (K ⊗ₖ Z) ((T.sector i).op s) :=
  RawReport.recover T.weight T.full _ i hs

theorem stage {Q : T.report.events.X → Ω → Θ → ℝ}
    (hk : ∀ i, Nonempty (T.output i).X ∧ Fintype.card (T.output i).X ≤ k + 1)
    (hm : T.report.Measurable Q)
    (h : ∀ i, T.report.events.good i →
      Program f Ω ks (evaluated f X (T.report.map i)) (Q i)) :
    Program f Ω (k::ks) X (T.report.expected Q) :=
  .stage T.allowed (fun i _ => hk i.1) hm h

end Raw

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
