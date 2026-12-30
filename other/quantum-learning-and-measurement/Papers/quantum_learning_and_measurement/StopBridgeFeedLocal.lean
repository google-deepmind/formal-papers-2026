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

public import Papers.quantum_learning_and_measurement.StopBridgeFeedReduce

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
/-- `Realizable` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (Z : Mat α),
Z.PosSemidef ∧ Z.trace = 1 ∧ Run σ Ω S (fun _ => Z) .free P`. -/
def Realizable (σ : I → Segment E) (S : Set (List I)) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (Z : Mat α),
    Z.PosSemidef ∧ Z.trace = 1 ∧ Run σ Ω S (fun _ => Z) .free P

/-- `laboratory` is given by `fun _ _ Q => Realizable σ T.paths Q`. -/
def laboratory (σ : I → Segment E) (T : Declared.Schedules I) : Procedures E :=
  fun _ _ Q => Realizable σ T.paths Q

theorem Realizable.local (hs : S.Finite) (h : Realizable σ S P) :
    Local (Flexible σ) S P := by
  obtain ⟨α,f,d,Z,hz,ht,hp⟩ := h
  intro J _ ρ
  have hr : Protocol (sampled (Flexible σ) ρ) Ω S (fun _ => Z) (fun y => P y ∘ ρ) :=
    hp.reduce ρ hs (fun _ => hz) trivial
  obtain ⟨Q,hq,he⟩ := Secant.lift hr (X:=fun _ => Z) rfl
  exact ⟨Q,⟨α,f,d,Z,hz,ht,hq⟩,he⟩

theorem Realizable.lift (h : Schedules.Realizable (Flexible σ) S P) :
    Realizable σ S P := by
  obtain ⟨α,f,d,Z,hz,ht,hp⟩ := (includes σ).simulate h
  exact ⟨α,f,d,Z,hz,ht,.of_program hp⟩

variable (T : Declared.Schedules I)

theorem benchmark (h : CompactMenus σ) :
    Benchmark (T.simple σ) (laboratory σ T) (T.attainable σ) (T.value σ) := by
  refine ⟨(T.flexible σ).toSupports,(T.flexible σ).realized,?_,?_⟩
  · intro Ω _ P hp
    exact Realizable.lift ((Menu.benchmark T h.all).allows hp)
  intro Ω _ P hp
  exact local_bound T h.all (Realizable.local T.finite hp)

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
