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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePlateau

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

/-- `designSize` is given by `Block.Learn.count d R ε η * min R (d^2)`. -/
def designSize (d R : ℕ) (ε η : ℝ) :=
  Block.Learn.count d R ε η * min R (d^2)

theorem explicit_readout (pre : Earlier T) (A B : Type)
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) (hη : 0 < η) :
    let d := Fintype.card (B × T × A)
    let t := min R (d ^ 2)
    let n := Block.Learn.count d R ε η
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (B × T × A) t Ω),
      (∀ w : Fin n → Ω, pre.Deterministic (L.fit pre w)) ∧
      ∀ X, pre.Deterministic X → 1 - η ≤ Block.Learn.chance (L.law X)
        (fun w : Fin n → Ω => pre.dist X (L.fit pre w) / 2 ≤ ε) := by
  intro d t n
  have hd : 0 < d := Fintype.card_pos
  have ht : 0 < t := Block.Learn.length_pos hd hr
  have hn : 0 < n := Block.Learn.count_pos hd hr he hη
  obtain ⟨Ω, hΩ, L, hl⟩ := accurate_readout (B × T × A) ht (min_le_right _ _)
    (show 0 < ε/16 by positivity) (by linarith)
  refine ⟨Ω, hΩ, L, fun _ => nearest_physical _ _, ?_⟩
  intro X hx
  apply L.success hx
  have hc : 0 ≤ Block.Learn.confidence η := by unfold Block.Learn.confidence; positivity
  exact (hl _ hn _ hc (length_budget d R ε η) _ hx.state).trans (confidence_tail hη)

lemma design_cost {d : ℕ} (hd : 0 < d) (hr : 0 < R)
    (he : 0 < ε) (he' : ε ≤ 1) (hη : 0 < η) :
    (designSize d R ε η : ℝ) ≤ Block.Learn.constant η * Block.Learn.target d R ε := by
  rw [designSize,Nat.cast_mul]
  exact count_bound hd hr he he' hη

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
