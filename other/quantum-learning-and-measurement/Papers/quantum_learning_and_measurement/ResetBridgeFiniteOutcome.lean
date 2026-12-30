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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteStability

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

open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

open scoped Classical in
/-- Fields of `JointMeasure` for the companion construction: `op`, `positive`, `total`. -/
structure JointMeasure (p : List Port) (n : ℕ) (I : Type) [MeasurableSpace I] where
  /-- `JointMeasure.op` has type `VectorMeasure I (Mat (Fin n → history p))`. -/
  op : VectorMeasure I (Mat (Fin n → history p))
  /-- `JointMeasure.positive` has type `∀ s, MeasurableSet s → (op s).PosSemidef`. -/
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  /-- `JointMeasure.total` has type
  `_root_.Papers.quantum_learning_and_measurement.Phase.normalized (portSpace p) (op Set.univ)`.
  -/
  total : _root_.Papers.quantum_learning_and_measurement.Phase.normalized (portSpace p) (op
      Set.univ)

namespace JointMeasure

variable (J : JointMeasure p n I)

open scoped Classical in
/-- `law` has type `Measure I` in the companion construction. -/
def law (Z : Sq p ℂ) (hz : Physical p Z) : Measure I :=
  let X := _root_.Papers.quantum_learning_and_measurement.Phase.copies n Z
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (rp X (J.op s)))
    (by simp [J.op.empty,rp])
    (by
      intro f hm hd
      have h := (J.op.m_iUnion hm hd).mapL (pairMap X).toContinuousLinearMap
      have he : HasSum (fun i => rp X (J.op (f i))) (rp X (J.op (⋃ i, f i))) := h
      rw [← he.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
        (fun i => rp_nonneg (copies_psd n hz.proc.1) (J.positive _ (hm i))) he.summable])

open scoped Classical in
theorem value (hz : Physical p Z) (hs : MeasurableSet s) :
    J.law Z hz s = ENNReal.ofReal (rp (_root_.Papers.quantum_learning_and_measurement.Phase.copies
        n Z) (J.op s)) :=
  by rw [law]; exact Measure.ofMeasurable_apply _ hs

open scoped Classical in
instance probability (hz : Physical p Z) : IsProbabilityMeasure (J.law Z hz) where
  measure_univ := by
    rw [J.value hz MeasurableSet.univ,rp_comm,rp,
        _root_.Papers.quantum_learning_and_measurement.Phase.copies,
      J.total _ (fun _ => hz.proc),Complex.one_re, ENNReal.ofReal_one]

open scoped Classical in
theorem result (hz : Physical p Z) (hs : MeasurableSet s) :
    (J.law Z hz).real s = rp (J.op s) (_root_.Papers.quantum_learning_and_measurement.Phase.copies
        n Z) := by
  rw [measureReal_def, J.value hz hs, ENNReal.toReal_ofReal
    (rp_nonneg (copies_psd n hz.proc.1) (J.positive _ hs)),rp_comm]

end JointMeasure

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
