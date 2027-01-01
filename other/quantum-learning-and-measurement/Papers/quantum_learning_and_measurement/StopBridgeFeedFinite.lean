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

public import Papers.quantum_learning_and_measurement.StopBridgeFeedAction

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
variable [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  {C : ∀ j, Operation β (A j)} {Q : ι → Ω → J → ℝ}

omit [Fintype J] in
omit [DecidableEq ι] in
theorem Inside.finite (hc : Complete C)
    (h : ∀ i, Inside σ ρ S s₀ k₀ U ((C i).push ∘ V) (Q i)) :
    Inside σ ρ S s₀ k₀ U V (marginal Q) := by
  classical
  choose B f d D hv hD using h
  let _ : ∀ i, Fintype (B i) := f
  let _ : ∀ i, DecidableEq (B i) := d
  let T := fun i => tag (A:=B) i (D i)
  refine ⟨Σ i, B i,inferInstance,inferInstance,Packet.split T C,
    Packet.split_valid T C hc (fun i => tag_valid i (hv i)),?_⟩
  simp only [Packet.split_act,T,tag_act]
  exact release (R:=@Declared.Protocol J I (sampled (Flexible σ) ρ) Ω _ S)
    (Z:=fun i j => (D i).act (ρ j) ((C i).push (V j)))
    (fun hc h => .process hc h) hD

omit [Fintype J] [DecidableEq β] in
theorem Inside.scale (h : Inside σ ρ S s₀ k₀ U V L) (w : ℝ) :
    Inside σ ρ S s₀ k₀ U (fun j => w • V j) (fun y j => w * L y j) := by
  obtain ⟨δ,_,_,D,hd,hp⟩ := h
  refine ⟨δ,inferInstance,inferInstance,D,hd,?_⟩
  simp only [Packet.act,Packet.run_scale,kronecker_smul]
  exact Schedules.scale hp w

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
