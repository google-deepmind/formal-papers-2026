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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityThreshold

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
/-- `insert` in the companion construction. -/
def insert : Slots m D × Entry D A ≃ Slots (m+1) D × A where
  toFun z := (consSlot z.2.1 z.1,z.2.2)
  invFun y := (Fin.tail y.1,y.1 0,y.2)
  left_inv z := by simp [consSlot]
  right_inv y := by simp [consSlot]

omit [DecidableEq B] [DecidableEq A] in
theorem submatrix_pair (e : A ≃ B) (H : Mat A) (Y : Mat B) :
    (H.submatrix e.symm e.symm * Y).trace = (H * Y.submatrix e e).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem inserted (K : Fin (m + 1) → Mat (D × D)) (Z : Mat A) :
    (tensor K ⊗ₖ Z).submatrix insert insert =
      tensor (Fin.tail K) ⊗ₖ (K 0 ⊗ₖ Z) := by
  ext i j
  simp only [Matrix.submatrix_apply,insert,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    tensor_consSlot]
  ring

/-- `accompany` is given by `⟨C.aux,C.finite,fun i => (1 : Mat R) ⊗ₖ C.op i⟩`. -/
def accompany (R : Type) [DecidableEq R] (C : Operation A B) :
    Operation (R × A) (R × B) :=
  ⟨C.aux,C.finite,fun i => (1 : Mat R) ⊗ₖ C.op i⟩

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem accompany_apply (C : Operation A B) (T : Mat R) (Z : Mat A) :
    (accompany R C).push (T ⊗ₖ Z) = T ⊗ₖ C.push Z := by
  simp only [Operation.push,accompany,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
  rfl

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
