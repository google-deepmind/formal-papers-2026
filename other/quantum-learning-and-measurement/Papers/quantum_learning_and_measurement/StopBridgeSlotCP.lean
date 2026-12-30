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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotKraus

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

/-- `beside` is given by `Matrix.of fun i j => F (X.submatrix (fun a => (i.1,a)) (fun a =>
(j.1,a))) i.2 j.2`. -/
def beside (F : Operation A B) (X : Mat (R × A)) : Mat (R × B) :=
  Matrix.of fun i j => F (X.submatrix (fun a => (i.1,a)) (fun a => (j.1,a))) i.2 j.2

/-- `Complete` is given by `∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (R × A)),
X.PosSemidef → (beside F X).PosSemidef`. -/
def Complete (F : Operation A B) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (R × A)),
    X.PosSemidef → (beside F X).PosSemidef

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq ι] in
theorem beside_kraus (P : ι → Matrix B A ℂ) (X : Mat (R × A)) :
    beside (applyK P) X = applyK (fun i => (1:Mat R) ⊗ₖ P i) X := by
  ext i j
  simp [beside,applyK_eval,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem beside_bell (F : Operation A B) :
    beside F (choiOp (1:Mat A)) = choi F := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [beside,Matrix.of_apply,choi,Matrix.of_apply]
  apply congrArg (fun X => F X x y)
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [ha,hb,choiOp,Matrix.vecMulVec,choiKet,Matrix.one_apply]

omit [Fintype B] [DecidableEq B] in
omit [Fintype A] in
theorem Complete.positive [Finite A] {F : Operation A B} (h : Complete F) : (choi F).PosSemidef :=
    by
  let _ := Fintype.ofFinite A
  rw [← beside_bell]
  exact h _ _ (Matrix.posSemidef_vecMulVec_self_star _)

omit [Fintype B] [DecidableEq B] [DecidableEq A] [DecidableEq ι] in
theorem applyK_complete (P : ι → Matrix B A ℂ) : Complete (applyK P) := by
  intro R _ _ X hx
  rw [beside_kraus,applyK_eval]
  exact Matrix.posSemidef_sum _ (fun i _ => hx.mul_mul_conjTranspose_same _)

omit [DecidableEq B] [Fintype A] [Fintype B] in
theorem complete_iff [Finite A] [Finite B] (F : Operation A B) :
    Complete F ↔ (choi F).PosSemidef := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  refine ⟨Complete.positive,fun hf => ?_⟩
  obtain ⟨P,rfl⟩ := kraus hf
  exact applyK_complete P

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
