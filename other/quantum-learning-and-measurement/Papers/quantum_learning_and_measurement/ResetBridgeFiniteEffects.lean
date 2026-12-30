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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePrefix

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

omit [Fintype A] [DecidableEq B] [Nonempty A] [Nonempty B] in
lemma Corresponds.pull (h : Corresponds pre e) {Z : Sq p ℂ} (hz : proc (portSpace p) Z) :
    pre.Deterministic (arrange e.symm Z) := by
  apply (h _).mpr
  rwa [show arrange e (arrange e.symm Z) = Z from reverse e.symm Z]

omit [DecidableEq B] [Nonempty A] [Nonempty B] [DecidableEq T] [Nonempty T] [DecidableEq A] in
lemma pairing (e : history p ≃ B × T × A) (X H : Mat (B × T × A)) :
    rp (arrange e X) (arrange e H) = Block.Lower.pair H X := by
  rw [arrange_rp,rp,Matrix.trace_mul_comm]
  rfl

omit [DecidableEq B] [Nonempty A] [Nonempty B] in
lemma Corresponds.budget (h : Corresponds pre e) (hh : 0 ≤ H) :
    Budget pre H ↔ tester (portSpace p) (arrange e H) := by
  rw [tester_iff ((arrange_pos e H).mpr (Matrix.nonneg_iff_posSemidef.mp hh))]
  constructor
  · intro hb Z hz
    have he := hb _ (h.pull hz)
    rw [← pairing e,show arrange e (arrange e.symm Z) = Z from reverse e.symm Z] at he
    exact he
  · intro hb X hx
    rw [← pairing e]
    exact hb _ ((h X).mp hx)

omit [DecidableEq B] [Nonempty A] [Nonempty B] in
theorem Corresponds.effects (h : Corresponds pre e) (F : Ω → Mat (B × T × A)) :
    Effects pre F ↔ (∀ y, (arrange e (F y)).PosSemidef) ∧
      tester (portSpace p) (∑ y, arrange e (F y)) := by
  rw [Effects,← arrange_sum]
  have he : (∀ y, (arrange e (F y)).PosSemidef) ↔ ∀ y, 0 ≤ F y := by
    simp only [arrange_pos,Matrix.nonneg_iff_posSemidef]
  rw [he]
  exact and_congr_right fun h' => h.budget (Finset.sum_nonneg (fun i _ => h' i))

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
