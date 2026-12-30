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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteTrim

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
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}

/-- `Trimming.refl` in the companion construction. -/
def Trimming.refl (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) : Trimming p p where
  fullIn := hi
  fullOut := ho
  coreIn := hi
  coreOut := ho
  extend := id
  restrict := id
  extend_cont := continuous_id
  restrict_cont := continuous_id
  extend_valid _ := id
  restrict_valid _ := id
  left _ := rfl
  right _ _ := rfl
  exact_dist _ _ _ _ := rfl

/-- `Trimming.adjoin` in the companion construction. -/
def Trimming.adjoin (h : Trimming p q) (o : a.output) (i : a.input)
    (ha : Fintype.card a.output = 1)
    (hi : inputDim (a :: p) ≠ 0) (ho : outputDim (a :: p) ≠ 0) :
    Trimming (a :: p) q where
  fullIn := hi
  fullOut := ho
  coreIn := h.coreIn
  coreOut := h.coreOut
  extend := pad a ∘ h.extend
  restrict := h.restrict ∘ trimOne o i
  extend_cont := (continuous_pad a).comp h.extend_cont
  restrict_cont := h.restrict_cont.comp (continuous_trim o i)
  extend_valid X hx := (physical_iff hi ho).mpr (pad_valid a (h.extend_valid _ hx).proc)
  restrict_valid X hx := h.restrict_valid _
    ((physical_iff h.fullIn h.fullOut).mpr (terminal_trim o i ha hx.proc).1)
  left X := by simp only [Function.comp_apply,trim_pad,h.left]
  right X hx := by
    obtain ⟨hp,he⟩ := terminal_trim o i ha hx.proc
    simp only [Function.comp_apply,h.right _ ((physical_iff h.fullIn h.fullOut).mpr hp),he]
  exact_dist X Y hx hy := by
    have h₁ := populated h.fullIn h.fullOut
    have h₂ := populated hi ho
    have h₃ : Fintype.card a.input * inputDim p ≠ 0 := hi
    exact (pad_isometry (mul_ne_zero_iff.mp h₃).1 ha
      (h.extend_valid _ hx).proc (h.extend_valid _ hy).proc).trans (h.exact_dist _ _ hx hy)

theorem trimming (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    Nonempty (Trimming p (core p)) := by
  induction p with
  | nil => exact ⟨.refl hi ho⟩
  | cons a p ih =>
    rw [core]
    split
    · rename_i ha
      have hi' : Fintype.card a.input * inputDim p ≠ 0 := hi
      have ho' : Fintype.card a.output * outputDim p ≠ 0 := ho
      obtain ⟨h⟩ := ih (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp
        (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
      obtain ⟨o,_⟩ := Fintype.card_eq_one_iff.mp ha
      exact ⟨h.adjoin o i ha hi ho⟩
    · exact ⟨.refl hi ho⟩

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
