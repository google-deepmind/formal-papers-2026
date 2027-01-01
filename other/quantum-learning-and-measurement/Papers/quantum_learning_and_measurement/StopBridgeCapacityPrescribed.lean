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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityEstimates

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
variable {m r h : ℕ} {f : Params r → Mat D} {A : Option (Fin r) → Mat D}
  {q μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
/-- `Attainable` is given by `∃ P : Params r → Fin h → ℝ, Physical f ks (fun a θ => P θ a) ∧
Matches q G P`. -/
def Attainable (f : Params r → Mat D) (ks : List ℕ)
    (q : Fin h → ℝ) (G : Matrix (Fin h) (Fin r) ℝ) : Prop :=
  ∃ P : Params r → Fin h → ℝ, Physical f ks (fun a θ => P θ a) ∧ Matches q G P

theorem attainable_iff (hu : Sensor f A) (hk : ∀ k ∈ ks, G.rank ≤ k) :
    Attainable f ks q G ↔
      ∃ J : Fin h → Mat (Slots (ks.length+1) D), JointTester J ∧ Matches q G (outputLaw J f) := by
  constructor
  · rintro ⟨P,hp,he⟩
    obtain ⟨J,hj,hl⟩ := hp.joint hu
    change outputLaw J f = P at hl
    exact ⟨J,hj,hl.symm ▸ he⟩
  rintro ⟨J,hj,he⟩
  have hr : (recordFisher (outputLaw J f 0) (gradients (outputLaw J f))).rank = G.rank := by
    rw [he.gradient,he.nominal,he.fisher_rank]
  obtain ⟨T,_,ht,hl⟩ := reproduce_labels hu hj (Nat.succ_pos _) hr
  rw [he.nominal,he.gradient] at hl
  exact ⟨_,ht.physical hk,hl⟩

theorem record_program (hu : Sensor f A) (hk : ∀ k ∈ ks, G.rank ≤ k) :
    Attainable f ks q G ↔
    (∀ w, 0 ≤ q w) ∧ (∑ w, q w = 1) ∧ (∀ i, ∑ w, G w i = 0) ∧
      ∃ ρ L, UnitaryMemory.Feasible (ks.length+1) A G (indicatorCov q) ρ L :=
  (attainable_iff hu hk).trans (joint_record_iff hu (Nat.succ_pos _))

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
