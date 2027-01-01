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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteTrimNetwork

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

theorem finite_ports (p : List Port) (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hr : 0 < R) (he : 0 < ε) (he' : Block.Lower.scale * (2 * ε) < 1 / 2)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    (core p = [] ∧ ∀ Z, Physical p Z ↔ Z = 1) ∨
    ∃ (a : Port) (q : List Port) (h : Trimming p (a :: q))
      (T : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Nonempty T)
      (pre : Earlier T) (e : history q ≃ T) (_ : Nonempty a.input),
      core p = a :: q ∧ Literal h ∧ 2 ≤ Fintype.card a.output ∧
      Prefix pre e ∧ Corresponds pre (last a e) ∧
      h.design R ε η ⊆ h.network pre (last a e) R ε η ∧
      ∀ S : Set ℕ, h.design R ε η ⊆ S → S ⊆ h.network pre (last a e) R ε η →
        Achieved S (core p) R ε η := by
  rcases core_head ho with hc | ⟨a,q,hc,hb⟩
  · exact Or.inl ⟨hc, fun _ => no_output hi ho hc⟩
  right
  have ht := literal_trim p hi ho
  rw [hc] at ht
  obtain ⟨h,hl⟩ := ht
  obtain ⟨T,_,_,_,pre,e,ha,hp,hc',hu,_⟩ :=
    learning a q h.coreIn h.coreOut hb hr he he' hη hη'
  have ho' : Nonempty a.output := Fintype.card_pos_iff.mp (by omega)
  refine ⟨a,q,h,T,inferInstance,inferInstance,inferInstance,pre,e,ha,hc,hl,hb,hp,hc',?_,?_⟩
  · rwa [h.design_eq,h.network_eq hc']
  · intro S h₁ h₂
    rw [hc]
    exact h.minimax hc' hb hr he he' hη hη' h₁ h₂

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
