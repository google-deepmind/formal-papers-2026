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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedReadout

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
variable [Fintype ι] [DecidableEq ι]
  {A : ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
/-- `tag` in the companion construction. -/
def tag (j : ι) (P : Packet E α (A j)) : Packet E α (Σ i, A i) where
  labels := P.labels
  records := P.records
  labelsFinite := inferInstance
  labelsDec := inferInstance
  recordsFinite := inferInstance
  slots := P.slots
  time := P.time
  gate := P.gate
  transform w := (Operation.single (view A j)ᴴ).after (P.transform w)

omit [FiniteDimensional ℝ E] [DecidableEq α] [Fintype ι] in
theorem tag_run (j : ι) (P : Packet E α (A j)) (K : P.Inputs) (Z : Mat α) :
    (tag j P).run K Z = (view A j)ᴴ * P.run K Z * view A j := by
  unfold Packet.run
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  change ((Operation.single (view A j)ᴴ).after (P.transform w)).push _ = _
  erw [Operation.after_action,Operation.single_action,Matrix.conjTranspose_conjTranspose]
  rfl

omit [DecidableEq α] in
theorem tag_valid (j : ι) {P : Packet E α (A j)} (h : P.Valid s₀ k₀) :
    (tag j P).Valid s₀ k₀ := by
  refine ⟨h.times,h.later,h.chosen,?_⟩
  intro K hk Z
  erw [tag_run,Matrix.trace_mul_cycle, on,Matrix.one_mul,h.normal K hk]

omit [FiniteDimensional ℝ E] [DecidableEq α] [Fintype ι] in
theorem tag_act (j : ι) (P : Packet E α (A j)) (x : E) (Z : Mat α) :
    (tag j P).act x Z = (view A j)ᴴ * P.act x Z * view A j := tag_run _ _ _ _

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
