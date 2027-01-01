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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedPacket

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
variable (P : Packet E γ β) (C : Operation (Port a × α) γ)
/-- `withFirst` is given by `j.elim a b`. -/
def withFirst (a : Gate E) (b : ι → Gate E) (j : Option ι) := j.elim a b

/-- `first` in the companion construction. -/
def first (t : ℕ) : Packet E α β where
  labels := Option P.labels
  records := P.records
  labelsFinite := inferInstance
  labelsDec := inferInstance
  recordsFinite := inferInstance
  slots w := insertNone (P.slots w)
  time j := j.elim t P.time
  gate := withFirst a P.gate
  transform w :=
    ((P.transform w).after (accompany (P.entry w) C)).reindex
      (prefixRows (Sites (withFirst a P.gate)) (P.slots w) α).symm

omit [FiniteDimensional ℝ E] [Fintype β] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] in
theorem first_run (t : ℕ) (K : (P.first C t).Inputs) (Z : Mat α) :
    (P.first C t).run K Z = P.run (fun i => K (some i)) (C.push (K none ⊗ₖ Z)) := by
  refine sum_congr rfl fun j _ => ?_
  change (((P.transform j).after (accompany (P.entry j) C)).reindex
    (prefixRows (Sites (withFirst a P.gate)) (P.slots j) α).symm).push
    (Stream.tensor (onWord (insertNone (P.slots j)) K) ⊗ₖ Z) = _
  erw [Operation.reindex_action,Equiv.symm_symm,prefix_apply,Operation.after_action,
    accompany_apply]
  rfl

omit [FiniteDimensional ℝ E] [Fintype β] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] in
theorem first_act (t : ℕ) (x : E) (Z : Mat α) :
    (P.first C t).act x Z = P.act x (C.push (Choi a x ⊗ₖ Z)) :=
  P.first_run C t _ Z

end Packet
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
