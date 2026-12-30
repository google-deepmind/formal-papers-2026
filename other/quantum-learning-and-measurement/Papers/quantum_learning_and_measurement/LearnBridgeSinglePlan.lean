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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact gate-plan probabilities without a coherent memory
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

namespace Single
open Register (place select)
open Volterra (evolve evolve_intertwine)
open Joint (interaction interaction_generator)
open Setting (send_atom)
open Probe (coin coin_bounds)
open Readout (effect reduced)
variable (isY nextY pos imag : Bool) (C : Clock)

theorem realize (M : Z → Device.{u} a) (L : Plan l r)
    (V : ∀ x, (M x).E) {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ μ : Z → Measure Bool, Measured M r 2 (depth L) l (input M (basis L) V) μ ∧
      ∀ x, (μ x).real {true} = L.mass (M x).bath imag c (V x) := by
  induction L generalizing V c with
  | finish hl =>
    exact ⟨_,.finish dimension.le hl _ Drive.bare (report imag hc),
      fun x => report_value imag hc _ hl _⟩
  | @step l b r hl C isY f hf tail ih =>
    choose μ hμ h using fun p : Bool =>
      ih (next M l b isY C V p) (update_unit isY p hc hf)
    refine ⟨_,step isY (basis tail) C hl tail.ordered V hμ,fun x => ?_⟩
    rw [evaluateKernel fair _ (fun p => (hμ p).enlarge.finite x) (measurableSet_singleton true)]
    simp only [Lottery.average,Fintype.sum_bool,smul_eq_mul,h,next,homogeneous,root_sq,
      fair,Plan.mass]
    ring

theorem start (M : Z → Device.{u} a) (L : Plan 0 T) :
    ∃ μ : Z → Measure Bool,
      Measured M T 2 (depth L) 0 (input M (basis L) (fun x => (M x).bath.e)) μ ∧
      ∀ x, (μ x).real {true} = L.mass (M x).bath imag 1 (M x).bath.e :=
  realize imag M L _ norm_one


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
