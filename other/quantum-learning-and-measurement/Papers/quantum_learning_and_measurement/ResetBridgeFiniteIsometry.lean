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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteContract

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

lemma populated (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) :
    Nonempty (history p) :=
  Fintype.card_pos_iff.mp (by rw [Ports.size]; exact Nat.pos_of_ne_zero (mul_ne_zero hi ho))

/-- `peel` is given by `CombFactor.traceOut (CombFactor.traceOut F)`. -/
def peel (F : Sq (a :: p) ℂ) : Sq p ℂ :=
  CombFactor.traceOut (CombFactor.traceOut F)

/-- `restore` is given by `Reuse.Compete.dilute a.output (Reuse.Compete.dilute a.input E)`. -/
def restore (a : Port) (E : Sq p ℂ) : Sq (a :: p) ℂ :=
  Reuse.Compete.dilute a.output (Reuse.Compete.dilute a.input E)

lemma peel_restore (hi : Fintype.card a.input ≠ 0) (ho : Fintype.card a.output ≠ 0)
    (E : Sq p ℂ) : peel (restore a E) = E := by
  rw [peel,restore,Reuse.Compete.fold_dilute ho,Reuse.Compete.fold_dilute hi]

lemma pad_peel (Z : Sq p ℂ) (F : Sq (a :: p) ℂ) : rp Z (peel F) = rp (pad a Z) F := by
  rw [rp,rp,pad,trace_carry_mul,trace_carry_mul]
  rfl

lemma trim_restore (o : a.output) (i : a.input) (ho : Fintype.card a.output = 1)
    (hh : Phase.proc (portSpace (a :: p)) H') (E : Sq p ℂ) :
    rp H' (restore a E) = rp (trimOne o i H') E := by
  have : Nonempty a.input := ⟨i⟩
  have he := (pad_peel (trimOne o i H') (restore a E)).symm
  rw [(terminal_trim o i ho hh).2,peel_restore Fintype.card_pos.ne' (by omega)] at he
  exact he

theorem pad_isometry [Nonempty (history p)] [Nonempty (history (a :: p))]
    (hi : Fintype.card a.input ≠ 0) (ho : Fintype.card a.output = 1)
    (hz : Phase.proc (portSpace p) Z) (hw : Phase.proc (portSpace p) W) :
    tAll (portSpace (a :: p)) 1 (pad a Z) (pad a W) = tAll (portSpace p) 1 Z W := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hi)
  obtain ⟨o,_⟩ := Fintype.card_eq_one_iff.mp ho
  apply le_antisymm
  · exact map_contraction (pad a) peel (fun _ => pad_valid a)
      (fun _ h => foldPSD (foldPSD h)) (fun X _ => pad_peel X) hz hw
  · have h := map_contraction (trimOne o i) (restore a)
      (fun _ h => (terminal_trim o i ho h).1)
      (fun _ h => Reuse.Compete.dilute_psd _ (Reuse.Compete.dilute_psd _ h))
      (fun _ => trim_restore o i ho) (pad_valid a hz) (pad_valid a hw)
    rwa [trim_pad,trim_pad] at h

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
