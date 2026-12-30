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

public import Papers.quantum_learning_and_measurement.StopBridgeProductPush

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}


/-- `plug` is given by `Matrix.of fun i j => if i.1 = j.1.1 then W (j.1.2,i.2) j.2 else 0`. -/
def plug (W : Matrix (D × E) B ℂ) : Matrix (D × E) ((D × D) × B) ℂ :=
  Matrix.of fun i j => if i.1 = j.1.1 then W (j.1.2,i.2) j.2 else 0

omit [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem plug_eq (W : Matrix (D × E) B ℂ) (J : Mat (D × D)) (P : Mat B) :
    push (plug W) (J ⊗ₖ P) = send J (push W P) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [push, plug, Matrix.mul_apply, of_apply, kroneckerMap_apply, ite_mul, zero_mul,
    Fintype.sum_prod_type, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte,
    conjTranspose_apply, star_ite, RCLike.star_def, star_zero, mul_ite, sum_mul, mul_zero,
    send, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `product` is given by `tensor (fun i : Fin n => R i)`. -/
def product (n : ℕ) (R : ℕ → Mat (D × D)) : Mat (Slots n D) :=
  tensor (fun i : Fin n => R i)

/-- `skip` is given by `fun i => R (n+i)`. -/
def skip (n : ℕ) (R : ℕ → Mat (D × D)) : ℕ → Mat (D × D) := fun i => R (n+i)

omit [Fintype D] [DecidableEq D] in
theorem product_psd (h : ∀ j, (R j).PosSemidef) (n : ℕ) : (product n R).PosSemidef :=
  tensor_psd _ (fun _ => h _)

/-- `regroup` is given by `(Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr ((Equiv.prodComm _
_).trans (Fin.consEquiv (fun _ : Fin (n+1) => D × D))) (Equiv.refl B))`. -/
def regroup (n : ℕ) (D B : Type) :
    (Slots n D × (D × D) × B) ≃ Slots (n+1) D × B :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (n+1) => D × D)))
      (Equiv.refl B))

omit [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] in
theorem regroup_eq (R : ℕ → Mat (D × D)) (P : Mat B) (n : ℕ) :
    (product (n+1) R ⊗ₖ P).submatrix (regroup n D B) (regroup n D B) =
      product n (skip 1 R) ⊗ₖ (R 0 ⊗ₖ P) := by
  ext ⟨s,k,u⟩ ⟨t,l,v⟩ : 1
  simp only [submatrix_apply,regroup,Equiv.trans_apply,Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Fin.consEquiv_apply,
        Equiv.refl_apply,
    kronecker_apply,product,tensor,Matrix.of_apply,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Fin.val_zero,Fin.val_succ,skip,add_comm 1]
  ring

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
