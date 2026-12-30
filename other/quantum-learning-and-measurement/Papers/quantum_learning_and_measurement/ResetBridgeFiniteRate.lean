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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}

/-- `rate` is given by `Block.Learn.target (inputDim p * outputDim p) R ε`. -/
def rate (p : List Port) (R : ℕ) (ε : ℝ) :=
  Block.Learn.target (inputDim p * outputDim p) R ε

/-- `Achieved` is given by `sInf S ∈ S ∧ rate p R ε ≤ Block.Learn.lowerConstant * sInf S ∧ ((sInf
S : ℕ) : ℝ) ≤ Block.Learn.constant η * rate p R ε`. -/
def Achieved (S : Set ℕ) (p : List Port) (R : ℕ) (ε η : ℝ) : Prop :=
  sInf S ∈ S ∧ rate p R ε ≤ Block.Learn.lowerConstant * sInf S ∧
    ((sInf S : ℕ) : ℝ) ≤ Block.Learn.constant η * rate p R ε

theorem Corresponds.minimax (h : Corresponds pre e)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hb : 2 ≤ Fintype.card B) (hr : 0 < R)
    (he : 0 < ε) (he' : Block.Lower.scale * (2 * ε) < 1 / 2)
    (hη : 0 < η) (hη' : η ≤ 1 / 2)
    {S : Set ℕ} (hu : fixed p R ε η ⊆ S) (hl : S ⊆ permitted pre e R ε η) :
    Achieved S p R ε η := by
  have h₁ : ε ≤ 1 := by unfold Block.Lower.scale at he'; linarith
  obtain ⟨N,hN,hc⟩ := h.upper hi ho hr he h₁ hη
  have hm := Nat.sInf_mem (show S.Nonempty from ⟨_, hu hN⟩)
  rw [Achieved,rate,← Ports.size p]
  exact ⟨hm, h.lower hb hr he he' hη' (hl hm),
    (Nat.cast_le.mpr (Nat.sInf_le (hu hN))).trans hc⟩

theorem learning (a : Port) (p : List Port)
    (hi : inputDim (a :: p) ≠ 0) (ho : outputDim (a :: p) ≠ 0)
    (hb : 2 ≤ Fintype.card a.output) (hr : 0 < R)
    (he : 0 < ε) (he' : Block.Lower.scale * (2 * ε) < 1 / 2)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Nonempty T)
      (pre : Earlier T) (e : history p ≃ T) (_ : Nonempty a.input),
      Prefix pre e ∧ Corresponds pre (last a e) ∧
      fixed (a :: p) R ε η ⊆ permitted pre (last a e) R ε η ∧
      ∀ S : Set ℕ, fixed (a :: p) R ε η ⊆ S →
        S ⊆ permitted pre (last a e) R ε η → Achieved S (a :: p) R ε η := by
  have hi' : Fintype.card a.input * inputDim p ≠ 0 := hi
  have ho' : Fintype.card a.output * outputDim p ≠ 0 := ho
  have : Nonempty a.input :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
  have : Nonempty a.output := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,_,_,_,pre,e,h⟩ := earlier p
    (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
  have hc := h.last_corresponds hi ho
  exact ⟨T,inferInstance,inferInstance,inferInstance,pre,e,inferInstance,h,hc,hc.allowed hi ho,
    fun _ => hc.minimax hi ho hb hr he he' hη hη'⟩

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
