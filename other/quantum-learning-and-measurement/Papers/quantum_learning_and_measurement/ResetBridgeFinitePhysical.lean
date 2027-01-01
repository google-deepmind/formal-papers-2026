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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteInteractive
public import Papers.quantum_learning_and_measurement.ResetBridgeCombBell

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

/-- `Physical` is given by `∃ c : CombFactor.Circuit p, ∀ z, c.ValidAt z ∧ c.scaled z = Z`. -/
def Physical (p : List Port) (Z : Sq p ℂ) : Prop :=
  ∃ c : CombFactor.Circuit p, ∀ z, c.ValidAt z ∧ c.scaled z = Z

lemma Physical.proc (h : Physical p Z) : Phase.proc (portSpace p) Z := by
  obtain ⟨c,hc⟩ := h
  rw [← (hc 1).2]
  exact c.physical _ (hc 1).1

lemma physical_iff (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    Physical p Z ↔ Phase.proc (portSpace p) Z :=
  ⟨Physical.proc,portProcess_realized hi ho⟩

/-- `Forecast` is given by `Certified (CalibrationDecisions.single (portSpace p)) Z W ε`. -/
def Forecast (p : List Port) (Z W : Sq p ℂ) (ε : ℝ) : Prop :=
  Certified (CalibrationDecisions.single (portSpace p)) Z W ε

lemma forecast_iff [Nonempty (history p)] (hz : Physical p Z) (hw : Physical p W) :
    Forecast p Z W ε ↔ tAll (portSpace p) 1 Z W ≤ ε :=
  ⟨fun h => (single_iff (zero_trace p) hz.proc hw.proc).mp h.accurate,
    single_certified (zero_trace p) hz.proc hw.proc⟩

omit [DecidableEq B] in
lemma Corresponds.forecast (h : Corresponds pre e) (hx : pre.Deterministic X)
    (hw : Physical p W) :
    Forecast p (arrange e X) W ε ↔ pre.dist X (arrange e.symm W) ≤ 2*ε := by
  classical
  have : Nonempty (history p) := e.nonempty
  have he := h.distance hx (h.pull hw.proc)
  rw [show arrange e (arrange e.symm W) = W from reverse e.symm W] at he
  have hs : Forecast p (arrange e X) W ε ↔ tAll (portSpace p) 1 (arrange e X) W ≤ ε :=
    ⟨fun ha => (single_iff (zero_trace p) ((h X).mp hx) hw.proc).mp ha.accurate,
      single_certified (zero_trace p) ((h X).mp hx) hw.proc⟩
  rw [hs,← he,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]

omit [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U] [Nonempty T] [Nonempty U] in
lemma arrange_continuous (e : U ≃ T) : Continuous (arrange e) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply (e j)).comp (continuous_apply (e i))

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
