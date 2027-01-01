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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantBroad
public import Papers.quantum_learning_and_measurement.StopBridgeCapacityInsert
public import Papers.quantum_learning_and_measurement.StopBridgeCapacityCircuit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
/-- `onIndices` is given by `(Equiv.piCongrLeft n e).prodCongr (Equiv.refl A)`. -/
def onIndices {I J : Type} (n : J → Type) (e : I ≃ J) (A : Type) :
    ((∀ i, n (e i)) × A) ≃ ((∀ j, n j) × A) :=
  (Equiv.piCongrLeft n e).prodCongr (Equiv.refl A)

theorem indices_apply {I J A : Type} [Fintype I] [Fintype J] {n : J → Type}
    (e : I ≃ J) (K : ∀ j, Mat (n j)) (Z : Mat A) :
    (Stream.tensor K ⊗ₖ Z).submatrix (onIndices n e A) (onIndices n e A) =
      Stream.tensor (fun i => K (e i)) ⊗ₖ Z := by
  ext x y
  simp only [onIndices,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Equiv.prodCongr_apply,Stream.tensor_apply]
  congr 1
  symm
  apply Fintype.prod_equiv e
  intro i
  change K (e i) (x.1 i) (y.1 i) =
    K (e i) ((Equiv.piCongrLeft n e x.1) (e i)) ((Equiv.piCongrLeft n e y.1) (e i))
  rw [Equiv.piCongrLeft_apply_apply,Equiv.piCongrLeft_apply_apply]

/-- `prefixIndices` in the companion construction. -/
def prefixIndices (S : Finset ι) : Option (↥S) ≃ ↥(insertNone S) where
  toFun
    | none => ⟨none,none_mem_insertNone⟩
    | some j => ⟨some j.val,some_mem_insertNone.mpr j.property⟩
  invFun
    | ⟨none,_⟩ => none
    | ⟨some j,hj⟩ => some ⟨j,some_mem_insertNone.mp hj⟩
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with ⟨_|j,hj⟩ <;> rfl

/-- `enter` in the companion construction. -/
def enter {I : Type} (n : Option I → Type) (A : Type) :
    ((∀ i, n (some i)) × (n none × A)) ≃ ((∀ j, n j) × A) where
  toFun z := (Equiv.piOptionEquivProd.symm (z.2.1,z.1),z.2.2)
  invFun z := ((fun i => z.1 (some i)),z.1 none,z.2)
  left_inv _ := rfl
  right_inv z := by
    refine Prod.ext ?_ rfl
    funext j
    cases j <;> rfl

theorem enter_apply {I A : Type} [Fintype I] {n : Option I → Type}
    (K : ∀ j, Mat (n j)) (Z : Mat A) :
    (Stream.tensor K ⊗ₖ Z).submatrix (enter n A) (enter n A) =
      Stream.tensor (fun i => K (some i)) ⊗ₖ (K none ⊗ₖ Z) := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Stream.tensor_apply,Fintype.prod_option]
  rw [mul_comm (K none _ _),mul_assoc]
  rfl

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
