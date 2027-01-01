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

public import Papers.quantum_learning_and_measurement.LearnBridgeSessionCalibration
public import Papers.quantum_learning_and_measurement.LearnBridgeCqDefinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Identical joint outputs and finite transcripts for operationally equivalent devices
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

open Feedback (Instrument outgoing)
open Cq (Post)
open Readout (Detector)
open ProbabilityTheory
universe u
variable {Z : Type*} {M : Z → Device.{u} a} {d n : ℕ}
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I : Type} [Fintype I] [DecidableEq I]
    {P : Z → Cq.State Ω I} {μ : Z → Measure Ω}
    [FiniteDimensional ℂ H] {v : ∀ x, Joint (M x).E (Q H)}
variable (x y z : Z)

variable (ha : 0 < a) (hT : 0 < T)
    {x y : Z} (he : distance T id (M x) (M y) = 0)

include ha hT in
theorem distance_self (U : Device.{u} a) : distance T id U U = 0 := by
  rw [zero ha hT]
  exact le_antisymm (oneBit_le le_rfl fun B => by simp) (oneBit_nonneg _ _ _)

include ha hT he in
theorem distance_invariant : distance T M x y = 0 :=
  le_antisymm ((upper x y ha hT.le M).trans_eq
    (((Policy.metric_operational ha hT.le).zero ha hT).mpr ((zero ha hT _ _).mp he)))
    (nonnegative x y ha hT.le M)

include ha hT he in
theorem Physical.invariant (h : Physical T M P) : P x = P y := by
  have ht := (h.enlarge.total x).trans (h.enlarge.total y).symm
  exact (Cq.half_zero_iff _ _ ht).mp (le_antisymm
    ((h.le x y ha hT.le).trans_eq (distance_invariant ha hT he)) (Cq.nonneg _ _ ht))

include ha hT he in
theorem Observed.invariant (h : Observed T M μ) : μ x = μ y := by
  have hx := h.enlarge.probability x
  have hy := h.enlarge.probability y
  refine Measure.ext fun s hs => ?_
  have hh := (h.bound x y hs ha hT.le).trans_eq (distance_invariant ha hT he)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp (abs_nonpos_iff.mp hh))

include ha hT he in
theorem Session.invariant (h : Session T M μ) : μ x = μ y := by
  induction h with
  | start ν => rfl
  | observe h => exact h.invariant ha hT he
  | randomize old K ih => simp only [ih]
  | adaptive old K h ih =>
    have hk : K x = K y := Kernel.ext fun ω => (h ω).invariant ha hT he
    simp only [ih,hk]


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
