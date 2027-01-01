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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedPort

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
/-- Packet in the companion construction. -/
structure Packet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (α β : Type) where
  /-- `Packet.labels` has type `Type`. -/
  labels : Type
  /-- `Packet.records` has type `Type`. -/
  records : Type
  /-- `Packet.labelsFinite` has type `Fintype labels`. -/
  labelsFinite : Fintype labels
  /-- `Packet.labelsDec` has type `DecidableEq labels`. -/
  labelsDec : DecidableEq labels
  /-- `Packet.recordsFinite` has type `Fintype records`. -/
  recordsFinite : Fintype records
  /-- `Packet.slots` has type `records → Finset labels`. -/
  slots : records → Finset labels
  /-- `Packet.time` has type `labels → ℕ`. -/
  time : labels → ℕ
  /-- `Packet.gate` has type `labels → Gate E`. -/
  gate : labels → Gate E
  /-- `Packet.transform` has type `∀ w, Operation (Row (Sites gate) (slots w) × α) β`. -/
  transform : ∀ w, Operation (Row (Sites gate) (slots w) × α) β

attribute [instance] Packet.labelsFinite Packet.labelsDec Packet.recordsFinite

namespace Packet
variable (P : Packet E α β)

/-- Abbreviation for `Row (Sites P.gate) (P.slots w)`. -/
abbrev entry (w : P.records) := Row (Sites P.gate) (P.slots w)

/-- Abbreviation for `∀ j, Mat (Sites P.gate j)`. -/
abbrev Inputs := ∀ j, Mat (Sites P.gate j)

/-- `run` is given by `∑ w, (P.transform w).push (Stream.tensor (onWord (P.slots w) K) ⊗ₖ Z)`. -/
def run (K : P.Inputs) (Z : Mat α) : Mat β :=
  ∑ w, (P.transform w).push (Stream.tensor (onWord (P.slots w) K) ⊗ₖ Z)

/-- `act` is given by `P.run (installed P.gate x) Z`. -/
def act (x : E) (Z : Mat α) := P.run (installed P.gate x) Z

/-- Fields of `Valid` for the companion construction: `times`, `later`, `chosen`, `normal`. -/
structure Valid (s : Segment E) (r : ℕ) : Prop where
  /-- `Valid.times` has type `ClassicalTimes P.slots P.time s.length`. -/
  times : ClassicalTimes P.slots P.time s.length
  /-- `Valid.later` has type `∀ j, r ≤ P.time j`. -/
  later : ∀ j, r ≤ P.time j
  /-- `Valid.chosen` has type `∀ j, P.gate j ∈ (s.menu (P.time j)).choices`. -/
  chosen : ∀ j, P.gate j ∈ (s.menu (P.time j)).choices
  /-- `Valid.normal` in the companion construction. -/
  normal : ∀ K : P.Inputs, (∀ j, proc (P.gate j).slice (K j)) →
    ∀ Z : Mat α, (P.run K Z).trace = Z.trace

omit [FiniteDimensional ℝ E] [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem run_scale (K : P.Inputs) (Z : Mat α) (w : ℝ) :
    P.run K (w • Z) = w • P.run K Z := by
  rw [run,run,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [kronecker_smul]
  exact map_smul (P.transform j).map w _

end Packet

/-- Abbreviation for `a.space × a.space`. -/
abbrev Port (a : Gate E) := a.space × a.space

/-- `Preserves` is given by `∀ K, proc a.slice K → ∀ Z : Mat α, (C.push (K ⊗ₖ Z)).trace =
Z.trace`. -/
def Preserves (a : Gate E) (C : Operation (Port a × α) γ) :=
  ∀ K, proc a.slice K → ∀ Z : Mat α, (C.push (K ⊗ₖ Z)).trace = Z.trace

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
