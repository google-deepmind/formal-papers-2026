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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRemove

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

/-- Before in the companion construction. -/
inductive Before {q : List Port} (d : CombFactor.Circuit q) :
    {p : List Port} → CombFactor.Circuit p → Prop
  | same : Before d d
  | next {p : List Port} {c : CombFactor.Circuit p} (a : Port) (U : Gate a p)
      (ha : Fintype.card a.output = 1) (h : Before d c) :
      Before d (.add a c U)

/-- `Literal` is given by `∀ c : CombFactor.Circuit p, ∃ d : CombFactor.Circuit q, Before d c ∧ ∀
z, c.ValidAt z → d.ValidAt z ∧ h.restrict (c.scaled z) = d.scaled z`. -/
def Literal (h : Trimming p q) : Prop :=
  ∀ c : CombFactor.Circuit p, ∃ d : CombFactor.Circuit q, Before d c ∧
    ∀ z, c.ValidAt z → d.ValidAt z ∧ h.restrict (c.scaled z) = d.scaled z

lemma scaled_tail (c : CombFactor.Circuit p) (U : Gate a p)
    (ha : Fintype.card a.output = 1) (z : ℂ) (hc : (CombFactor.Circuit.add a c U).ValidAt z) :
    (CombFactor.Circuit.add a c U).scaled z = pad a (c.scaled z) := by
  rw [← singleton_output ha (T := a.input × history p)
    ((CombFactor.Circuit.add a c U).scaled z)]
  change carry a.output (CombFactor.traceOut (((Fintype.card a.output * outputDim p : ℕ) : ℂ) •
    (assemble (c.amplitude z) (U z) * (assemble (c.amplitude z) (U z))ᴴ))) = _
  rw [traceOut_smul,assemble_causal _ _ hc.2,ha,one_mul,pad,CombFactor.Circuit.scaled,
    carry_smul,carry_smul,carry_smul]

lemma Literal.adjoin {h : Trimming p q} (hl : Literal h) (o : a.output) (i : a.input)
    (ha : Fintype.card a.output = 1)
    (hi : inputDim (a :: p) ≠ 0) (ho : outputDim (a :: p) ≠ 0) :
    Literal (h.adjoin o i ha hi ho) := by
  intro c
  cases c with
  | add a c U =>
    obtain ⟨d,hd,hc⟩ := hl c
    refine ⟨d,.next _ _ ha hd,?_⟩
    intro z hz
    refine ⟨(hc z hz.1).1,?_⟩
    change h.restrict (trimOne o i ((CombFactor.Circuit.add _ c U).scaled z)) = _
    rw [scaled_tail c U ha z hz,trim_pad]
    exact (hc z hz.1).2

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
