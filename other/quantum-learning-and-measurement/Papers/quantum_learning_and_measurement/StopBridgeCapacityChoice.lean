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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityHistory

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
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
variable {H : Type} [Fintype H] {u : List ℕ} {Z : H → Θ → Mat A}
variable {N : Option R × ι → Operation (Entry D A) B}
  {Q : ι → Ω → Θ → ℝ}

omit [DecidableEq R] in
theorem Suffix.accept [Nonempty D] (b : Ω) (hc : Normalized N)
    (hk : Fintype.card B ≤ k + 1) (hn : Nonempty B)
    (h : ∀ i, Suffix f Ω ks (evaluated f X (N (none, i))) (Q i)) :
    ∃ P, Suffix f Ω (k::ks) X P ∧
      ∀ y, y ≠ b → ∀ θ, P y θ = marginal Q y θ := by
  choose U hu he using fun (r : R) (i : ι) =>
    Suffix.constant f (evaluated f X (N (some r,i))) ks b
  let F (z : Option R × ι) := z.1.elim (Q z.2) (fun r => U r z.2)
  have hf (z : Option R × ι) : Suffix f Ω ks (evaluated f X (N z)) (F z) := by
    rcases z with ⟨_ | r,i⟩
    · exact h i
    exact hu r i
  refine ⟨_,Suffix.advance hc hk hn hf,fun y hy θ => ?_⟩
  rw [marginal,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [F,Option.elim,he _ _ y hy θ,sum_const_zero,add_zero]
  rfl

omit [DecidableEq R] in
theorem History.step [Nonempty D] (h : History f u Z)
    {N : H → Option R × ι → Operation (Entry D A) B}
    (hc : ∀ j, Normalized (N j)) (hk : Fintype.card B ≤ k + 1) (hn : Nonempty B) :
    History f (u ++ [k]) (fun w : Branch H ι =>
      evaluated f (Z w.1) (N w.1 (none,w.2))) := by
  intro Ω _ b ks Q hq
  choose P hp he using fun j : H =>
    Suffix.accept (k:=k) (f:=f) (ks:=ks) (N:=N j) (X:=Z j) b (hc j) hk hn
    (Q:=fun i => Q ⟨j,i⟩) (fun i => hq ⟨j,i⟩)
  obtain ⟨T,ht,hr⟩ := h b (k::ks) P hp
  refine ⟨T,?_,fun y hy θ => ?_⟩
  · simpa only [List.append_assoc,List.singleton_append] using ht
  rw [hr y hy θ,marginal]
  rw [marginal]
  exact (sum_congr rfl (fun j _ => he j y hy θ)).trans
    (Fintype.sum_sigma (fun w : Branch H ι => Q w y θ)).symm

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
