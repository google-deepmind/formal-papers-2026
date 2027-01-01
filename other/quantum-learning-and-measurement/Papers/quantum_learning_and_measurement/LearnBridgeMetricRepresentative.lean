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

public import Papers.quantum_learning_and_measurement.LearnBridgeSessionInvariant
public import Papers.quantum_learning_and_measurement.LearnBridgeMetricTranscript

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical representatives of operational equivalence classes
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

open Calibration
variable (ha : 0 < a) (hT : 0 < T) (M : Z → Device.{u} a)

/-- `geometry` in physical representatives of operational equivalence classes. -/
def geometry : Geometry Z where
  d x y := distance T id (M x) (M y)
  nonneg x y := nonnegative (M x) (M y) ha hT.le id
  self x := distance_self ha hT (M x)
  symm x y := (operational ha hT.le).symm (M x) (M y)
  triangle x y z := (operational ha hT.le).triangle (M x) (M y) (M z)

theorem transcripts : (geometry ha hT M).descends (experiments T M) :=
  fun {_} [_] {_} h _ _ he => Session.invariant ha hT he h

/-- `Represents` is given by `∀ x, distance T id (D ((geometry ha hT M).model x)) (M x) = 0`. -/
def Represents (D : (geometry ha hT M).Point → Device.{u} a) :=
  ∀ x, distance T id (D ((geometry ha hT M).model x)) (M x) = 0

theorem canonical : Represents ha hT M (fun q => M ((geometry ha hT M).select q)) :=
  (geometry ha hT M).select_model

variable {ha hT M} {D : (geometry ha hT M).Point → Device.{u} a}

theorem Represents.realizes (h : Represents ha hT M D) (q r : (geometry ha hT M).Point) :
    distance T id (D q) (D r) = dist q r := by
  let g := geometry ha hT M
  have hr (s : g.Point) : distance T id (D s) (M (g.select s)) = 0 := by
    have ht := h (g.select s)
    rw [(geometry ha hT M).model_select] at ht
    exact ht
  let G := geometry ha hT (id (α := Device.{u} a))
  change G.d (D q) (D r) = G.d (M (g.select q)) (M (g.select r))
  have hq : G.model (D q) = G.model (M (g.select q)) := G.model_eq.mpr (hr q)
  have hr' : G.model (D r) = G.model (M (g.select r)) := G.model_eq.mpr (hr r)
  rw [← G.dist_model,← G.dist_model (M _),hq,hr']

theorem Represents.moment (h : Represents ha hT M D) (x : Z)
    {q p : ℕ} (K : Letters q) (J : Letters p) :
    momentPoint ha T K J (D ((geometry ha hT M).model x)) = momentPoint ha T K J (M x) := by
  apply dist_eq_zero.mp
  refine (discrepancy_dist ha T id K J (D ((geometry ha hT M).model x)) (M x)).symm.trans ?_
  exact finite_moment_zero ha hT ((zero ha hT _ _).mp (h x)) K J

theorem Represents.probability (h : Represents ha hT M D) (B : Bit T) (x : Z) :
    binary T D B ((geometry ha hT M).model x) = binary T M B x := by
  refine Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp ?_))
  exact (B.advantage _ _).trans_eq ((zero ha hT _ _).mp (h x))


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
