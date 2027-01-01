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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePhysical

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

omit [Nonempty T] [Nonempty U]

/-- `reroute` in the companion construction. -/
def reroute (e : U ≃ T) (L : Readout T t Ω) : Readout U t Ω where
  effect y := arrange ((Equiv.refl (Fin t)).arrowCongr e) (L.effect y)
  report y := arrange e (L.report y)
  positive y := Matrix.nonneg_iff_posSemidef.mpr
    ((arrange_pos _ _).mpr (Matrix.nonneg_iff_posSemidef.mp (L.positive y)))
  total := by rw [← arrange_sum,L.total,arrange_one]
  hermitian y := Matrix.isHermitian_iff_isSelfAdjoint.mp
    ((Matrix.isHermitian_iff_isSelfAdjoint.mpr (L.hermitian y)).submatrix e)

omit [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U] in
lemma arrange_copies (e : U ≃ T) (t : ℕ) (Z : Mat T) :
    arrange ((Equiv.refl (Fin t)).arrowCongr e) (Block.Learn.copies t Z) =
      Block.Learn.copies t (arrange e Z) := rfl

omit [DecidableEq T] [DecidableEq U] in
lemma arrange_state (e : U ≃ T) (Z : Mat T) :
    arrange e (Block.Last.normalized Z) = Block.Last.normalized (arrange e Z) := by
  rw [Block.Last.normalized, Block.Last.normalized, Block.Last.invCard,
    Block.Last.invCard,Fintype.card_congr e]
  rfl

lemma reroute_prob (e : U ≃ T) (L : Readout T t Ω) (Z : Mat T) (y : Ω) :
    (reroute e L).prob (arrange e Z) y = L.prob Z y := by
  rw [Readout.prob, Readout.prob, ← arrange_copies]
  exact arrange_rp _ _ _

/-- `results` is given by `Block.Learn.iid (L.prob (Block.Last.normalized Z)) w`. -/
def results (L : Readout T t Ω) (Z : Mat T) (w : Fin n → Ω) :=
  Block.Learn.iid (L.prob (Block.Last.normalized Z)) w

lemma reroute_law (e : U ≃ T) (L : Readout T t Ω) (Z : Mat T) :
    (results (reroute e L) (arrange e Z) : (Fin n → Ω) → ℝ) = results L Z := by
  funext w
  simp only [results,Block.Learn.iid,← arrange_state,reroute_prob]

lemma fixed_input (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (L : Readout (history p) t Ω) (c : CombFactor.Circuit p) (z : ℂ)
    (w : Fin n → Ω) :
    results L (c.scaled z) w =
      ∏ i, rp (L.effect (w i)) (Block.Learn.copies t
        ((Ports.probe p hi).run c z * ((Ports.probe p hi).run c z)ᴴ)) := by
  rw [Ports.probe_state hi ho]
  rfl

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
