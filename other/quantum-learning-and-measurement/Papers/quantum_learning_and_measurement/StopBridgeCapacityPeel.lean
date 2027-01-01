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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityResponse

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
theorem Plan.terminal (h : Plan f Ω [] X P) :
    ∃ C : Ω → Operation (Entry D A) Unit, Normalized C ∧ P = finalLaw f X C := by
  cases h with
  | last hc => exact ⟨_,hc,rfl⟩

theorem Plan.peel (h : Plan f Ω (k::ks) X P) :
    ∃ (I : Type) (_ : Fintype I) (C : I → Operation (Entry D A) (Direction k))
      (Q : I → Ω → Θ → ℝ), Normalized C ∧
      (∀ i, Plan f Ω ks (evaluated f X (C i)) (Q i)) ∧ P = marginal Q := by
  cases h with
  | step hc hn => exact ⟨_,_,_,_,hc,hn,rfl⟩

omit [Fintype Ω] in
theorem flatten {I : ι → Type} [∀ i, Fintype (I i)] (Q : ∀ i, I i → Ω → Θ → ℝ) :
    marginal (fun i => marginal (Q i)) =
      marginal (fun j : Σ i, I i => Q j.1 j.2) := by
  funext y θ
  exact (Fintype.sum_sigma (fun j : Σ i, I i => Q j.1 j.2 y θ)).symm

omit [DecidableEq A] in
theorem Plan.refinement {x : Θ → Ket A} (T : Operation (Entry D A) B)
    (h : Plan f Ω ks (evaluated f (state ∘ x) T) P) :
    ∃ Q : T.aux → Ω → Θ → ℝ, (∀ i, Plan f Ω ks (state ∘ amplitude f x T i) (Q i)) ∧
      P = marginal Q :=
  h.split (branch f x T) (refine_state f x T)

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
