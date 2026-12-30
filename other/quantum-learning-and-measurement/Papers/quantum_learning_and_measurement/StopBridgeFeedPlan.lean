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

public import Papers.quantum_learning_and_measurement.StopBridgeFeedProcess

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
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
namespace Feed
open QuantumLearning.StopBridge.MeasurablePolicy.Packet (view on off decode instrument)
variable [Fintype J] {U : J → Mat α} {V : J → Mat β} {L : Ω → J → ℝ}
/-- Stage in the companion construction. -/
inductive Stage (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  | free
  | active (s : Segment E) (t : ℕ) {β : Type} [Fintype β] [DecidableEq β] (Y : E → Mat β)

/-- `Stage.positive` in the companion construction. -/
def Stage.positive : Stage E → Prop
  | .free => True
  | @Stage.active _ _ _ _ _ _ _ _ _ Y => ∀ x, (Y x).PosSemidef

/-- `matchesOn` in the companion construction. -/
def matchesOn (σ : I → Segment E) (ρ : J → E) (S : Set (List I))
    (X : E → Mat α) (P : Ω → E → ℝ) : Stage E → Prop
  | .free => Protocol (sampled (Flexible σ) ρ) Ω S (X ∘ ρ) (fun y => P y ∘ ρ)
  | @Stage.active _ _ _ _ s t _ _ _ Y => Inside σ ρ S s t (X ∘ ρ) (Y ∘ ρ) (fun y => P y ∘ ρ)

/-- Between ordered blocks the entire archive is available for processing.
Within an active block the old archive is untouched. Every classical
branch may control the entire remaining experiment, including its
future schedule and eventual archive measurement. -/
inductive Run (σ : I → Segment E) (Ω : Type) [Fintype Ω] :
    Set (List I) → {α : Type} → [Fintype α] → [DecidableEq α] →
      (E → Mat α) → Stage E → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] {S : Set (List I)}
      (X : E → Mat α) {H : Ω → Mat α} (hl : [] ∈ S) (hh : POVM H) :
      Run σ Ω S X .free (fun y x => rp (H y) (X x))
  | outside {α J : Type} [Fintype α] [DecidableEq α] [MeasurableSpace J]
      {μ : Measure J} [IsFiniteMeasure μ] {good : J → Prop}
      {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
      {C : ∀ j, Operation α (A j)} {S : Set (List I)} {X : E → Mat α} {G : J → Ω → E → ℝ}
      (hn : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
      (hm : ∀ y x, AEStronglyMeasurable (fun j => G j y x) μ)
      (next : ∀ j, good j → Run σ Ω S ((C j).push ∘ X) .free (G j)) :
      Run σ Ω S X .free (Aggregate μ G)
  | step {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ}
      (i : I) (hy : controls σ i β Y)
      (next : Run σ Ω (Declared.after S i) (fun x => X x ⊗ₖ Y x) .free P) :
      Run σ Ω S X .free P
  | report {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β}
      {M : Report β} {G : M.events.X → Ω → E → ℝ}
      (i : I) (hy : ∀ x, (Y x).PosSemidef)
      (ha : Schedules.Allowed (controls σ) i Y M) (hg : M.Measurable G)
      (next : ∀ j, M.events.good j → Run σ Ω (Declared.after S i)
        (fun x => X x ⊗ₖ M.output Y j x) .free (G j)) :
      Run σ Ω S X .free (M.expected G)
  | start {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Z : Mat β} {P : Ω → E → ℝ}
      (i : I) (hz : Z.PosSemidef) (ht : Z.trace = 1)
      (next : Run σ Ω (Declared.after S i) X (.active (σ i) 0 (fun _ => Z)) P) :
      Run σ Ω S X .free P
  | finish {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ}
      {s : Segment E} {t : ℕ}
      (next : Run σ Ω S (fun x => X x ⊗ₖ Y x) .free P) :
      Run σ Ω S X (.active s t Y) P
  | call {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype γ] [DecidableEq γ] {S : Set (List I)} {X : E → Mat α} {Y : E → Mat β}
      {P : Ω → E → ℝ} {s : Segment E} {r t : ℕ} {a : Gate E}
      {C : Operation (Port a × β) γ}
      (hr : r ≤ t) (ht : t < s.length) (hm : a ∈ (s.menu t).choices)
      (hc : Preserves a C)
      (next : Run σ Ω S X (.active s (t+1) (fun x => C.push (Choi a x ⊗ₖ Y x))) P) :
      Run σ Ω S X (.active s r Y) P
  | inside {α β J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [MeasurableSpace J] {μ : Measure J} [IsFiniteMeasure μ] {good : J → Prop}
      {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
      {C : ∀ j, Operation β (A j)} {S : Set (List I)} {X : E → Mat α}
      {Y : E → Mat β} {G : J → Ω → E → ℝ} {s : Segment E} {t : ℕ}
      (hn : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
      (hm : ∀ y x, AEStronglyMeasurable (fun j => G j y x) μ)
      (next : ∀ j, good j → Run σ Ω S X (.active s t ((C j).push ∘ Y)) (G j)) :
      Run σ Ω S X (.active s t Y) (Aggregate μ G)

theorem Run.of_program (h : Schedules.Program (controls σ) Ω S X P) :
    Run σ Ω S X .free P := by
  induction h with
  | measure X hl hh => exact .measure X hl hh
  | process hn hg hm _ ih => exact .outside hn hg hm ih
  | step i hy _ ih => exact .step i hy ih
  | report i hy ha hg _ ih => exact .report i hy ha hg ih

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
