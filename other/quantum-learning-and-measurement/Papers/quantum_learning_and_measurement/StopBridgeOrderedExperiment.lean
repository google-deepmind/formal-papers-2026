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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedCubature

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
/-- An ordered block may use private work registers and branch on
measurable instrument outcomes. At a gate the classical history has
already determined the setting and the gate index. The entire workspace
can pass from one gate to the next. -/
inductive Experiment (s : Segment E) (β : Type) [Fintype β] [DecidableEq β] :
    ℕ → {α : Type} → [Fintype α] → [DecidableEq α] →
      (E → Mat α) → (E → Mat β) → Prop
  | finish {α : Type} [Fintype α] [DecidableEq α] {t : ℕ} {D : Operation α β}
      (X : E → Mat α) (h : ∀ Z : Mat α, (D.push Z).trace = Z.trace) :
      Experiment s β t X (D.push ∘ X)
  | step {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
      {r t : ℕ} {X : E → Mat α} {Y : E → Mat β} {a : Gate E}
      {C : Operation (Port a × α) γ}
      (hr : r ≤ t) (ht : t < s.length) (hm : a ∈ (s.menu t).choices)
      (hc : Preserves a C)
      (next : Experiment s β (t+1) (fun x => C.push (Choi a x ⊗ₖ X x)) Y) :
      Experiment s β r X Y
  | process {α J : Type} [Fintype α] [DecidableEq α] [MeasurableSpace J]
      {μ : Measure J} [IsFiniteMeasure μ] {good : J → Prop}
      {A : J → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
      {C : ∀ j, Operation α (A j)} {t : ℕ} {X : E → Mat α} {Q : J → E → Mat β}
      (hn : MeasurablePolicy.Normalized μ C) (hg : ∀ᵐ j ∂μ, good j)
      (hm : ∀ x, AEStronglyMeasurable (fun j => Q j x) μ)
      (next : ∀ j, good j → Experiment s β t ((C j).push ∘ X) (Q j)) :
      Experiment s β t X (fun x => ∫ j, Q j x ∂μ)

theorem Experiment.fits (h : Experiment s₀ β k₀ X Y) (hx : ∀ x, (X x).PosSemidef) :
    Fits s₀ k₀ X Y := by
  induction h with
  | @finish α _ _ t D X h =>
    intro J _ ρ
    exact ⟨Packet.finish E D,Packet.finish_valid D h,fun _ => Packet.finish_run D _ _⟩
  | @step α γ _ _ _ _ r t X Y a C hr ht hm hc _ ih =>
    intro J _ ρ
    obtain ⟨P,hp,he⟩ := ih (fun x => C.push_psd
      ((StopHull.Unitary.physical (a.unitary x)).1.kronecker (hx x))) ρ
    have hv := P.first_valid C ht hm hc hp
    refine ⟨P.first C t,{hv with later := fun j => hr.trans (hv.later j)},fun j => ?_⟩
    rw [Packet.first_act]
    exact he j
  | @process α J _ _ _ μ _ good A _ _ C t X Q hn hg hm _ ih =>
    exact Fits.process hx hn hg hm fun j hj => ih j hj fun x => (C j).push_psd (hx x)

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
