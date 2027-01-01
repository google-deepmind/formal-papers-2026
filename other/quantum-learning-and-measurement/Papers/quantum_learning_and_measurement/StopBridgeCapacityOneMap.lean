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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityLoop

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
/-- `unlabelled` is given by `⟨ι,inferInstance,L⟩`. -/
def unlabelled (L : ι → Matrix B A ℂ) : Operation A B := ⟨ι,inferInstance,L⟩

omit [Fintype A] [DecidableEq A] in
theorem unlabelled_effect (L : ι → Matrix B A ℂ) :
    (unlabelled L).pull 1 = ∑ i, (one (L i)).pull 1 := by
  change (∑ i, (L i)ᴴ * 1 * L i) = _
  refine sum_congr rfl fun i _ => ?_
  change _ = ∑ _ : Unit, (L i)ᴴ * 1 * L i
  rw [Fintype.sum_unique]

omit [DecidableEq A] in
theorem unlabelled_normal {L : ι → Matrix B (Entry D A) ℂ}
    (hl : Normalized (fun i => one (L i))) :
    Normalized (fun _ : Unit => unlabelled L) := by
  intro K hk Z
  rw [effect,Fintype.sum_unique,unlabelled_effect]
  exact hl K hk Z

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
theorem source_sum (U : Mat D) (X : ι → Mat A) :
    source U (∑ i, X i) = ∑ i, source U (X i) := by
  ext i j
  simp only [source,kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype B] in
theorem evaluated_decompose (C : Operation (Entry D A) B) (U : Mat D)
    (X : ι → Mat A) :
    C.push (source U (∑ i, X i)) = ∑ i, C.push (source U (X i)) := by
  rw [source_sum]
  exact map_sum C.map (fun i => source U (X i)) _

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
