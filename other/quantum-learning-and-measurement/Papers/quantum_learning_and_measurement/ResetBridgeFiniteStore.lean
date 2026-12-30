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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteDistance
public import Papers.quantum_learning_and_measurement.BlockTradeoffLaw
public import Papers.quantum_learning_and_measurement.BlockMeasuredBell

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
open MeasureTheory Block.Learn
variable {I M D T' P G : Type} [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype T'] [DecidableEq T'] [Nonempty T']
  [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] [Nonempty G]
  [MeasurableSpace I] {root : Stage P PUnit} {pending : Pending P M}
  {ρ : Mat (B × P) → Mat (M × D)}
  {q : Source B P → Set I → ℝ} {t : ℕ}

omit [Nonempty B] [Nonempty T] in
theorem storeStep (Y : Mat (B × P) → Mat D) {rest : Stage P ((T × A) × G)}
    (next : Interaction root R (.push rest .empty) k n (fun X => stocked ((T × A) × G) (Y X)) q) :
    Interaction root R (.push (.more A G rest) .empty) k n (fun X => stocked T (Y X)) q := by
  apply Interaction.supply (A := A)
  apply Interaction.earlier
  apply Interaction.local_route (rotateTurn T A G D)
  simpa only [stocked_turn] using next

omit [Nonempty B] in
theorem storeSequence (Y : Mat (B × P) → Mat D) (pre : Earlier T) (rest : Stage P T)
    (next : Interaction root R (.push rest .empty) k n (fun X => stocked T (Y X)) q) :
    Interaction root R (.push (pre.prepend rest) .empty) k n (fun X => stocked PUnit (Y X)) q := by
  induction pre with
  | nil => exact next
  | turn prev A G ih =>
    rw [Earlier.prepend]
    exact ih _ (storeStep Y next)

omit [Nonempty B] in
theorem storeOne (Y : Mat (B × T × A) → Mat D) (pre : Earlier T)
    {q : Source B (T × A) → Set I → ℝ} (hk : k < R)
    (next : Interaction (pre.start A) R .empty (k + 1) n
      (fun X => onRight PUnit (normalized X ⊗ₖ Y X)) q) :
    Interaction (pre.start A) R .empty k (n + 1) (fun X => onRight PUnit (Y X)) q := by
  apply Interaction.fresh (by simpa only [Pending.count, add_zero] using hk)
  apply Interaction.local_route (Equiv.punitProd.{0,0} D).symm
  simp_rw [stocked_begin]
  apply storeSequence Y pre (.last A (Equiv.refl _))
  apply Interaction.supply (A := A)
  apply Interaction.last
  apply Interaction.local_route (rotateLast T A B D)
  simpa only [stocked_last] using next

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
