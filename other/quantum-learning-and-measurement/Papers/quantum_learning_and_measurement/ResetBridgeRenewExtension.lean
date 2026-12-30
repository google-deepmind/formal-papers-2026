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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewRates

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Dyadic
variable {β κ ι : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι]
  {U : Mat A → Mat α}

/-- `alongside` is given by `⟨C.aux,C.finite,fun i => C.op i ⊗ₖ (1 : Mat κ)⟩`. -/
def alongside (C : Operation α β) (κ : Type) [DecidableEq κ] :
    Operation (α × κ) (β × κ) :=
  ⟨C.aux,C.finite,fun i => C.op i ⊗ₖ (1 : Mat κ)⟩

/-- `afterward` is given by `⟨C.aux,C.finite,fun i => (1:Mat α) ⊗ₖ C.op i⟩`. -/
def afterward (α : Type) [DecidableEq α] (C : Operation β κ) :
    Operation (α × β) (α × κ) :=
  ⟨C.aux,C.finite,fun i => (1:Mat α) ⊗ₖ C.op i⟩

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
lemma alongside_push (C : Operation α β) (X : Mat α) (Y : Mat κ) :
    (alongside C κ).push (X ⊗ₖ Y) = C.push X ⊗ₖ Y := by
  simp only [Operation.push,alongside,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  rfl

omit [DecidableEq β] [DecidableEq κ] [Fintype κ] in
lemma afterward_push (C : Operation β κ) (X : Mat α) (Y : Mat β) :
    (afterward α C).push (X ⊗ₖ Y) = X ⊗ₖ C.push Y := by
  simp only [Operation.push,afterward,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rfl

/-- `scroll` is given by `(Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
(Dyadic.split A n k))`. -/
def scroll (α A : Type) (n k : ℕ) :
    (α × (Fin n → A)) × (Fin k → A) ≃ α × (Fin (n+k) → A) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Dyadic.split A n k))

omit [Fintype A] [DecidableEq A] [Fintype α] [DecidableEq α] in
lemma scroll_tape (Z : Mat α) (S : ℕ → Mat A) (n k : ℕ) :
    (Z ⊗ₖ tape (n+k) S).submatrix (scroll α A n k) (scroll α A n k) =
      (Z ⊗ₖ tape n S) ⊗ₖ tape k (fun i => S (n+i)) := by
  ext ⟨⟨x,y⟩,z⟩ ⟨⟨a,b⟩,c⟩
  have he := congrArg (fun M => M (y,z) (b,c)) (split_tensor (fun i : Fin (n+k) => S i))
  change Z x a * (tape (n+k) S) (Dyadic.split A n k (y,z)) (Dyadic.split A n k (b,c)) =
    Z x a * (tape n S) y b * (tape k (fun i => S (n+i))) z c
  rw [_root_.mul_assoc]
  exact congrArg (Z x a * ·) he

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
