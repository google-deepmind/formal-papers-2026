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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteWires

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

theorem literal_trim (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    ∃ h : Trimming p (core p), Literal h := by
  induction p with
  | nil => exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩⟩
  | cons a p ih =>
    by_cases ha : Fintype.card a.output = 1
    · rw [core,ite_eq_left ha]
      have hi' : Fintype.card a.input * inputDim p ≠ 0 := hi
      have ho' : Fintype.card a.output * outputDim p ≠ 0 := ho
      obtain ⟨h,hl⟩ := ih (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp
        (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
      obtain ⟨o,_⟩ := Fintype.card_eq_one_iff.mp ha
      exact ⟨_,hl.adjoin o i ha hi ho⟩
    · rw [core,ite_eq_right ha]
      exact ⟨.refl hi ho,fun c => ⟨c,.same,fun z hz => ⟨hz,rfl⟩⟩⟩


theorem Literal.probe {h : Trimming p q} (hl : Literal h)
    (L : Readout (history q) t Ω) (c : CombFactor.Circuit p) :
    ∃ d : CombFactor.Circuit q, Before d c ∧
      ∀ z, c.ValidAt z → d.ValidAt z ∧ ∀ w : Fin n → Ω, results L (h.restrict (c.scaled z)) w =
        ∏ i, rp (L.effect (w i)) (Block.Learn.copies t
          ((Ports.probe q h.coreIn).run d z * ((Ports.probe q h.coreIn).run d z)ᴴ)) := by
  obtain ⟨d,hd,hc⟩ := hl c
  refine ⟨d,hd,fun z hz => ⟨(hc z hz).1,fun w => ?_⟩⟩
  rw [(hc z hz).2]
  exact fixed_input h.coreIn h.coreOut L d z w

theorem no_output (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hc : core p = []) : Physical p Z ↔ Z = 1 := by
  have hu := trimming p hi ho
  rw [hc] at hu
  obtain ⟨h⟩ := hu
  have h₁ : Physical p 1 := (physical_iff hi ho).mpr (proc_one _)
  have hh (X : Sq p ℂ) (hx : Physical p X) : h.restrict X = 1 := by
    have ht := (h.restrict_valid _ hx).proc.2
    rwa [portSpace,Submodule.mem_bot,sub_eq_zero] at ht
  refine ⟨?_,by rintro rfl; exact h₁⟩
  intro hz
  have he := h.right Z hz
  rw [hh _ hz] at he
  have he' := h.right 1 h₁
  rw [hh _ h₁] at he'
  exact he.symm.trans he'

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
