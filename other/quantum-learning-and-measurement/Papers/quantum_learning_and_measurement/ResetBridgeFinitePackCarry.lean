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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePacking

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
open QuantumLearning.CombFactor
variable {p q' : List Port} {pre : Earlier T}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {e : history p ≃ B × T × A}

/-- `carryMap` in the companion construction. -/
def carryMap (V : Type) [Fintype V] [DecidableEq V] :
    Mat U →ₚ[ℂ] Mat (V × U) where
  toFun := carry V
  map_add' X Y := Matrix.kronecker_add _ X Y
  map_smul' c X := carry_smul V c X
  monotone' := by
    intro X Y h
    rw [← sub_nonneg]
    have he : carry V Y - carry V X = carry V (Y-X) := by
      ext ⟨i,k⟩ ⟨j,l⟩
      exact (mul_sub ((1:Mat V) i j) (Y k l) (X k l)).symm
    rw [he]
    exact Matrix.nonneg_iff_posSemidef.mpr
      (liftPSD (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)))

/-- `spread` is given by `Equiv.arrowProdEquivProdArrow _ (fun _ => V) (fun _ => U)`. -/
def spread (n : ℕ) (V U : Type) :
    (Fin n → V × U) ≃ (Fin n → V) × (Fin n → U) :=
  Equiv.arrowProdEquivProdArrow _ (fun _ => V) (fun _ => U)

omit [Fintype U] [DecidableEq U] [Fintype V] in
lemma carry_tensor (n : ℕ) (X : Fin n → Mat U) :
    arrange (spread n V U) (carry (Fin n →
        V) (_root_.Papers.quantum_learning_and_measurement.Phase.tensor X)) =
      _root_.Papers.quantum_learning_and_measurement.Phase.tensor (fun i => carry V (X i)) := by
  ext i j
  change (1 : Mat (Fin n → V)) (fun k => (i k).1) (fun k => (j k).1) *
    (∏ k, X k (i k).2 (j k).2) =
    ∏ k, ((1 : Mat V) (i k).1 (j k).1) * X k (i k).2 (j k).2
  rw [Finset.prod_mul_distrib]
  simp only [Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, forall_const, funext_iff]

/-- `packCarry` in the companion construction. -/
def packCarry (n : ℕ) (V U : Type) [Fintype V] [DecidableEq V]
    [Fintype U] : Packing n (carry V : Mat U → Mat (V × U)) where
  apply := (indexMap (spread n V U)).comp (carryMap _)
  tensor := carry_tensor n

/-- `packPad` has type `Packing n (pad (p := p) a)` in the companion construction. -/
def packPad (n : ℕ) (a : Port) (p : List Port) : Packing n (pad (p := p) a) :=
  (packCarry n a.input (history p)).chain (packCarry n a.output _)

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
