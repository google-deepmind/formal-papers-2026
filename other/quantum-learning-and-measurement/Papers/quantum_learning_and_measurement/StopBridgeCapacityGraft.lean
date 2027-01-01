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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityInsert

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
/-- `graft` is given by `((accompany (Slots m D) C).pull H).submatrix insert.symm insert.symm`. -/
def graft (C : Operation (Entry D A) B) (H : Mat (Slots m D × B)) :
    Mat (Slots (m+1) D × A) :=
  ((accompany (Slots m D) C).pull H).submatrix insert.symm insert.symm

omit [DecidableEq A] [Fintype A] [DecidableEq B] in
theorem graft_pos (C : Operation (Entry D A) B) {H : Mat (Slots m D × B)}
    (h : H.PosSemidef) : (graft C H).PosSemidef :=
  ((accompany _ C).pull_psd h).submatrix _

omit [DecidableEq A] [DecidableEq B] in
theorem graft_pair (C : Operation (Entry D A) B) (H : Mat (Slots m D × B))
    (K : Fin (m + 1) → Mat (D × D)) (Z : Mat A) :
    (graft C H * (tensor K ⊗ₖ Z)).trace =
    (H * (tensor (Fin.tail K) ⊗ₖ C.push (K 0 ⊗ₖ Z))).trace := by
  rw [graft,submatrix_pair,inserted,Operation.pairing,accompany_apply]

omit [DecidableEq A] [DecidableEq B] in
theorem graft_read (C : Operation (Entry D A) B) (H : Mat (Slots m D × B))
    (U : Mat D) (Z : Mat A) :
    rp (graft C H) (copies (m+1) (choiOp U) ⊗ₖ Z) =
    rp H (copies m (choiOp U) ⊗ₖ C.push (source U Z)) := by
  rw [rp,copies,graft_pair]
  rfl

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
