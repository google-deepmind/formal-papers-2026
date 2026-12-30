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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityPadding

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
variable {F : ι → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {N : ∀ i, Operation A (F i)} {J : ι → Type} [∀ i, Fintype (J i)]
variable {T : ∀ i, Operation (Entry D A) (F i)} {Q : ι → Ω → Θ → ℝ}
theorem Plan.pad (a : A) {L : Matrix B A ℂ} (hl : Lᴴ * L = 1)
    (h : Plan f Ω ks X P) :
    Plan f Ω ks ((one L).push ∘ X) P := by
  apply Plan.preset (unpad a L) (unpad_complete a hl)
  rwa [show (unpad a L).push ∘ ((one L).push ∘ X) = X from
    funext fun _ => unpad_exact a hl _]

/-- `Valid` is given by `Admissible (∑ i, (T i).pull 1)`. -/
def Valid (T : ∀ i, Operation (Entry D A) (F i)) :=
  Admissible (∑ i, (T i).pull 1)

omit [DecidableEq A] in
theorem Valid.total (h : Valid T) (K : Mat (D × D)) (hk : Channel K) (Z : Mat A) :
    ∑ i, ((T i).push (K ⊗ₖ Z)).trace = Z.trace := by
  simp only [Operation.trace_push,← Matrix.trace_sum,← Matrix.sum_mul]
  exact h K hk Z

omit [DecidableEq B] in
theorem pad_trace {L : Matrix B A ℂ} (hl : Lᴴ * L = 1) (X : Mat A) :
    ((one L).push X).trace = X.trace := by
  rw [direct,Matrix.trace_mul_cycle,hl,Matrix.one_mul]

theorem Plan.step_width (ht : Valid T)
    (hk : ∀ i, Fintype.card (F i) ≤ k + 1) (hn : ∀ i, Nonempty (F i))
    (h : ∀ i, Plan f Ω ks (evaluated f X (T i)) (Q i)) :
    Plan f Ω (k::ks) X (marginal Q) := by
  have he : ∀ i, Fintype.card (F i) ≤ Fintype.card (Direction k) := by
    simpa only [Direction,Fintype.card_option,Fintype.card_fin] using hk
  choose L hl using fun i => emb_exists (he i)
  have hv : Normalized (fun i => compose (T i) (one (L i))) := by
    apply normalized_iff.mpr
    intro K hK Z
    simp only [compose_apply,pad_trace (hl _)]
    exact ht.total K hK Z
  refine .step hv fun i => ?_
  have hz : evaluated f X (compose (T i) (one (L i))) =
      (one (L i)).push ∘ evaluated f X (T i) := funext fun θ => compose_apply _ _ _
  rw [hz]
  exact Plan.pad (Classical.choice (hn i)) (hl i) (h i)

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
