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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorFloor

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}
variable {H : Mat (Half B × P)} {x : κ → ℝ}
omit [Nonempty B] [Nonempty P]

theorem unital_trim (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    ∃ h : Trimming p (core p), Literal h ∧ h.extend 1 = 1 ∧ ∀ n, Nonempty (Packing n h.extend) := by
  induction p with
  | nil => exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩,
      rfl,fun _ => ⟨⟨PositiveLinearMap.id _ _,fun _ => rfl⟩⟩⟩
  | cons a p ih =>
    by_cases ha : Fintype.card a.output = 1
    · rw [core,ite_eq_left ha]
      have hi' : Fintype.card a.input * inputDim p ≠ 0 := hi
      have ho' : Fintype.card a.output * outputDim p ≠ 0 := ho
      obtain ⟨h,hl,hu,hp⟩ := ih (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp
        (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
      obtain ⟨o,_⟩ := Fintype.card_eq_one_iff.mp ha
      refine ⟨_,hl.adjoin o i ha hi ho,?_,?_⟩
      · change pad a (h.extend 1) = (1 : Sq (a :: p) ℂ)
        rw [hu,pad,carry_one,carry_one]
      intro n
      obtain ⟨h'⟩ := hp n
      exact ⟨h'.chain (packPad n a p)⟩
    · rw [core,ite_eq_right ha]
      exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩,
      rfl,fun _ => ⟨⟨PositiveLinearMap.id _ _,fun _ => rfl⟩⟩⟩

theorem packed_hard (h : Trimming p' (core p')) (hu : h.extend 1 = 1)
    (hg : ∀ n, Nonempty (Packing n h.extend)) (B P : Type) [DecidableEq B]
    [DecidableEq P] (e : history (core p') ≃ B × P) :
    (h.extend ∘ arrange e) 1 = 1 ∧ ∀ n, Nonempty (Packing n (h.extend ∘ arrange e)) := by
  refine ⟨by rw [Function.comp_apply,arrange_one,hu],fun n => ?_⟩
  obtain ⟨g⟩ := hg n
  exact ⟨(packIndex n e).chain g⟩

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
