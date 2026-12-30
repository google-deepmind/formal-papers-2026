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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedBranch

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
/-- `emptyGate` is given by `Empty.elim`. -/
def emptyGate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Empty → Gate E :=
  Empty.elim

/-- `emptyWire` in the companion construction. -/
def emptyWire (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Type) :
    (Row (Sites (emptyGate E)) ∅ × A) ≃ A where
  toFun := Prod.snd
  invFun z := (fun i => i.val.elim,z)
  left_inv z := by
    refine Prod.ext ?_ rfl
    funext i
    exact i.val.elim
  right_inv _ := rfl

/-- `finish` in the companion construction. -/
def finish (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Operation α β) :
    Packet E α β where
  labels := Empty
  records := Unit
  labelsFinite := inferInstance
  labelsDec := inferInstance
  recordsFinite := inferInstance
  slots _ := ∅
  time := Empty.elim
  gate := emptyGate E
  transform _ := C.reindex (emptyWire E α)

variable (C : Operation α β)
omit [FiniteDimensional ℝ E] [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem finish_run (K : (finish E C).Inputs) (Z : Mat α) :
    (finish E C).run K Z = C.push Z := by
  rw [run]
  change (∑ _ : Unit, (C.reindex (emptyWire E α)).push
    (Stream.tensor (onWord (∅ : Finset Empty) K) ⊗ₖ Z)) = _
  erw [Fintype.sum_unique,Operation.reindex_action]
  apply congrArg C.push
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  erw [Stream.tensor_apply,Fintype.prod_empty,one_mul]
  rfl

omit [DecidableEq β] [DecidableEq α] in
theorem finish_valid (h : ∀ Z : Mat α, (C.push Z).trace = Z.trace) :
    (finish E C).Valid s₀ k₀ := by
  refine ⟨⟨fun j => Empty.elim j,fun _ j => Empty.elim j⟩,
    fun j => Empty.elim j,fun j => Empty.elim j,?_⟩
  intro K _ Z
  rw [finish_run,h]

end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
