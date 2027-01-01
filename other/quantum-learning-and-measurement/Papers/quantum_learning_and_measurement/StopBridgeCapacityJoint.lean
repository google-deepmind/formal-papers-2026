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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityPreparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {m : ℕ} {f : Θ → Mat D} {X : Θ → Mat A} {P : Ω → Θ → ℝ}
  {C : ι → Operation (Entry D A) B}
theorem Plan.witness (h : Plan f Ω ks X P) : Witness f (ks.length+1) X P := by
  induction h with
  | last hc => exact witness_last hc _ _
  | step hc _ ih => exact witness_step hc ih

theorem Physical.tester (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (h : Physical f ks P) :
    ∃ J : Ω → Mat (Slots (ks.length+1) D), JointTester J ∧
      ∀ y θ, P y θ = rp (J y) (copies (ks.length+1) (choiOp (f θ))) := by
  obtain ⟨A,hA,dA,ρ,hρ,ht,hp⟩ := (physical_iff hu).mp h
  obtain ⟨H,hh,hn,he⟩ := hp.witness
  obtain ⟨J,hj,hg⟩ := specialize hρ H hh
  refine ⟨J,⟨hj,?_⟩,?_⟩
  · intro K hK
    simp only [Matrix.sum_mul,Matrix.trace_sum,hg,hn K hK,ht]
  intro y θ
  rw [he,rp,rp,hg]

theorem Physical.joint {f : Params p → Mat D} {A : Option (Fin p) → Mat D}
    {P : Ω → Params p → ℝ} (hu : Sensor f A) (h : Physical f ks P) :
    ∃ J : Ω → Mat (Slots (ks.length+1) D), JointTester J ∧
      outputLaw J f = fun θ y => P y θ := by
  obtain ⟨J,hj,he⟩ := h.tester hu.unitary
  exact ⟨J,hj,funext fun θ => funext fun y => (he y θ).symm⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
