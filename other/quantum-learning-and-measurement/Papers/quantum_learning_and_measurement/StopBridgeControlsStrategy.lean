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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsInstruments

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
/-- Both the archive instrument and the report at each endpoint may
have a general measurable space of outcomes. Later grids and known
phase corrections are chosen separately for each history. -/
inductive Strategy (flex : Bool) (Ω : Type) [Fintype Ω] :
    Multiset ℕ → {α : Type} → [Fintype α] → [DecidableEq α] →
    (ℝ → Mat α) → (Ω → ℝ → ℝ) → Prop
  | finish {α : Type} [Fintype α] [DecidableEq α] (X : ℝ → Mat α) {H : Ω → Mat α}
      (hh : POVM H) : Strategy flex Ω 0 X (fun y x => rp (H y) (X x))
  | process {α I : Type} [Fintype α] [DecidableEq α] [MeasurableSpace I]
      {μ : Measure I} [IsFiniteMeasure μ] {good : I → Prop}
      {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation α (A i)} {B : Multiset ℕ} {X : ℝ → Mat α} {Q : I → Ω → ℝ → ℝ}
      (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
      (hm : ∀ y x, AEStronglyMeasurable (fun i => Q i y x) μ)
      (next : ∀ i, good i → Strategy flex Ω B ((C i).push ∘ X) (Q i)) :
      Strategy flex Ω B X (Aggregate μ Q)
  | step {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {G : Grid n}
      {B : Multiset ℕ} {X : ℝ → Mat α} {M : ∀ i, Report (Circle.entry G i)}
      {Q : ∀ i, (M i).events.X → Ω → ℝ → ℝ}
      (hn : 0 < n) (a : ℝ) (ha : Allowed flex B G) (hp : OnGrid G M)
      (hm : ∀ i, (M i).Measurable (Q i))
      (next : ∀ i j, (M i).events.good j →
        Strategy flex Ω (B.erase (duration G i))
          (fun x => X x ⊗ₖ (M i).output (slots G a i) j x) (Q i j)) :
      Strategy flex Ω B X (marginal (fun i => (M i).expected (Q i)))

theorem reduction (h : Strategy flex Ω B X P) (hx : ∀ x, (X x).PosSemidef) :
    Lab flex Ω B X P := by
  induction h with
  | finish _ hh => exact .finish _ hh
  | @process α I _ _ _ μ _ good A _ _ C B X Q hn hg hm _ ih =>
    have hr (i) (hi : good i) := ih i hi (fun x => (C i).push_psd (hx x))
    refine MeasurablePolicy.select (R := @Lab flex Ω _ B)
      (fun hc h => .process hc h) (fun h k _ => scale h k)
      hn hg hm (rank B (coordinates_fg X)) ?_ ?_ hr
    · exact fun i hi => response (hr i hi) ((contains X).push (C i))
    · exact fun i hi => distribution (hr i hi) (fun x => (C i).push_psd (hx x))
  | @step α _ _ n G B X M Q hn a ha hp hm _ ih =>
    refine step hn a ha hp hm hx fun i j hj => ih i j hj fun x => ?_
    exact (hx x).kronecker (((M i).map j).push_psd (slots_pos a i x))

theorem integrates (flex : Bool) (B : Multiset ℕ) : MeasurablePolicy.Integrates (@Strategy flex Ω _
    B) :=
  fun hn hg hm h => .process hn hg hm h

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
