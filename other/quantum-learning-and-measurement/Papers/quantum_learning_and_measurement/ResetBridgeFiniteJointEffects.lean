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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePackCarry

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

theorem packed_trim (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    ∃ h : Trimming p (core p), Literal h ∧ ∀ n, Nonempty (Packing n h.extend) := by
  induction p with
  | nil => exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩,
      fun _ => ⟨⟨PositiveLinearMap.id _ _,fun _ => rfl⟩⟩⟩
  | cons a p ih =>
    by_cases ha : Fintype.card a.output = 1
    · rw [core,ite_eq_left ha]
      have hi' : Fintype.card a.input * inputDim p ≠ 0 := hi
      have ho' : Fintype.card a.output * outputDim p ≠ 0 := ho
      obtain ⟨h,hl,hp⟩ := ih (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp
        (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
      obtain ⟨o,_⟩ := Fintype.card_eq_one_iff.mp ha
      refine ⟨_,hl.adjoin o i ha hi ho,?_⟩
      intro n
      obtain ⟨h'⟩ := hp n
      exact ⟨h'.chain (packPad n a p)⟩
    · rw [core,ite_eq_right ha]
      exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩,
      fun _ => ⟨⟨PositiveLinearMap.id _ _,fun _ => rfl⟩⟩⟩



/-- `Joint` is given by `(∀ y, (F y).PosSemidef) ∧
_root_.Papers.quantum_learning_and_measurement.Phase.normalized (portSpace p) (∑ y, F y)`. -/
def Joint (p : List Port) (F : Ω → Mat (Fin n → history p)) : Prop :=
  (∀ y, (F y).PosSemidef) ∧ _root_.Papers.quantum_learning_and_measurement.Phase.normalized
      (portSpace p) (∑ y, F y)

/-- `productLaw` is given by `_root_.Papers.quantum_learning_and_measurement.Phase.rp (F y)
(_root_.Papers.quantum_learning_and_measurement.Phase.copies n X)`. -/
def productLaw (F : Ω → Mat (Fin n → V)) (X : Mat V) (y : Ω) :=
  _root_.Papers.quantum_learning_and_measurement.Phase.rp (F y)
      (_root_.Papers.quantum_learning_and_measurement.Phase.copies n X)

/-- `measurePacked` in the companion construction. -/
def measurePacked {S : Mat U → Mat V} (g : Packing n S)
    {F : Ω → Mat (Fin n → V)} (hf : ∀ y, (F y).PosSemidef) :
    Block.Tester Ω (Fin n) (Mat (Fin n → U)) where
  effect y := (evaluate _ (hf y)).comp g.apply
  order _ := ⟨Fin.val, Fin.val_injective⟩

omit [Fintype Ω] in
lemma measurePacked_eq {S : Mat U → Mat V} (g : Packing n S)
    {F : Ω → Mat (Fin n → V)} (hf : ∀ y, (F y).PosSemidef)
    (y : Ω) (X : Fin n → Mat U) :
    (measurePacked g hf).effect y ((Registers.wires (Fin n) U).pack univ X) =
      (F y * _root_.Papers.quantum_learning_and_measurement.Phase.tensor (fun i =>
          S (X i))).trace := by
  rw [Registers.packed]
  change (F y * g.apply (_root_.Papers.quantum_learning_and_measurement.Phase.tensor X)).trace = _
  rw [g.tensor]

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
