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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedSplit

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
namespace Packet
variable [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  (D : ∀ j, Packet E (A j) β) (C : ∀ j, Operation α (A j))
omit [DecidableEq β] in
theorem split_valid (hc : Complete C) (hd : ∀ j, (D j).Valid s₀ k₀) :
    (split D C).Valid s₀ k₀ := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    exact (hd i).times.before j
  · rintro ⟨i,w⟩ a ha b hb h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hb
    exact congrArg _ ((hd i).times.unique w j hj k hk h)
  · rintro ⟨i,j⟩
    exact (hd i).later j
  · rintro ⟨i,j⟩
    exact (hd i).chosen j
  intro K hk Z
  rw [split_run,Matrix.trace_sum]
  calc
    _ = ∑ i, ((C i).push Z).trace := sum_congr rfl fun i _ =>
        (hd i).normal _ (fun j => hk ⟨i,j⟩) _
    _ = _ := by
        simp only [Operation.trace_push,← Matrix.trace_sum,
          ← Matrix.sum_mul,show ∑ i, (C i).pull 1 = 1 from hc,Matrix.one_mul]

end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
