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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityGraft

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
/-- `Witness` has type `Prop` in the companion construction. -/
def Witness (f : Θ → Mat D) (m : ℕ) (X : Θ → Mat A) (P : Ω → Θ → ℝ) : Prop :=
  ∃ H : Ω → Mat (Slots m D × A), (∀ y, (H y).PosSemidef) ∧
    (∀ (K : Fin m → Mat (D × D)), (∀ i, Channel (K i)) → ∀ Z : Mat A,
      ∑ y, (H y * (tensor K ⊗ₖ Z)).trace = Z.trace) ∧
    ∀ y θ, P y θ = rp (H y) (copies m (choiOp (f θ)) ⊗ₖ X θ)

omit [DecidableEq A] in
theorem witness_last {C : Ω → Operation (Entry D A) Unit} (hc : Normalized C)
    (f : Θ → Mat D) (X : Θ → Mat A) :
    Witness f 1 X (finalLaw f X C) := by
  refine ⟨fun y => graft (C y) (1 : Mat (Slots 0 D × Unit)),
    fun y => graft_pos _ .one,?_,?_⟩
  · intro K hK Z
    have ht : (tensor (Fin.tail K)).trace = 1 := by simp [tensor,Matrix.trace]
    simp only [graft_pair,Matrix.trace_kronecker,ht,one_mul]
    exact (normalized_iff.mp hc) _ (hK 0) Z
  intro y θ
  have ht : (copies 0 (choiOp (f θ))).trace = 1 := by simp [copies,tensor,Matrix.trace]
  rw [graft_read,rp,Matrix.one_mul,Matrix.trace_kronecker,ht,one_mul]
  rfl

omit [DecidableEq A] in
theorem witness_step {Q : ι → Ω → Θ → ℝ} (hc : Normalized C)
    (h : ∀ i, Witness f m (evaluated f X (C i)) (Q i)) :
    Witness f (m+1) X (marginal Q) := by
  choose H hp hn he using h
  refine ⟨fun y => ∑ i, graft (C i) (H i y),
    fun y => Matrix.posSemidef_sum _ fun i _ => graft_pos _ (hp i y),?_,?_⟩
  · intro K hK Z
    simp only [Matrix.sum_mul,Matrix.trace_sum,graft_pair]
    rw [sum_comm]
    exact (sum_congr rfl fun i _ => hn i (Fin.tail K) (fun j => hK _) _).trans
      (normalized_iff.mp hc _ (hK 0) Z)
  intro y θ
  rw [rp,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,marginal]
  exact sum_congr rfl fun i _ => (he i y θ).trans (graft_read _ _ _ _).symm

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
