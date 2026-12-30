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

public import Papers.quantum_learning_and_measurement.LearnBridgeSessionMap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive experiments built from actual Pauli drives, instruments and fresh exposures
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

/-- Session in adaptive experiments built from actual Pauli drives, instruments and fresh
exposures. -/
inductive Session (T : ℝ) (M : Z → Device.{u} a) :
    {Y : Type} → [MeasurableSpace Y] → (Z → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Session T M (fun _ => ν)
  | observe {Y : Type} [MeasurableSpace Y] {ν : Z → Measure Y} (h : Observed T M ν) :
      Session T M ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : Z → Measure H} (old : Session T M ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Session T M (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : Z → Measure H} (old : Session T M ν)
      (K : Z → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Observed T M (fun x => K x t)) :
      Session T M (fun x => K x ∘ₘ ν x)

/-- `experiments` is given by `fun {_} [_] ν => Session T M ν`. -/
def experiments (T : ℝ) (M : Z → Device.{u} a) : Rule.{_,0} Z :=
  fun {_} [_] ν => Session T M ν

theorem Session.enlarge (h : Session T M μ) : Feedback.Interactive T M μ := by
  induction h with
  | start ν => exact .start ν
  | observe h => exact .observe h.enlarge
  | randomize old K ih => exact .randomize ih K
  | adaptive old K h ih => exact .adaptive ih K (fun t => (h t).enlarge)

theorem Session.probability (h : Session T M μ) (x : Z) : IsProbabilityMeasure (μ x) := by
  induction h with
  | start ν => infer_instance
  | observe h => exact h.enlarge.probability x
  | randomize old K ih => infer_instance
  | adaptive old K h ih => infer_instance

theorem Session.relabel (h : Session T M μ) {f : Ω → Y} (hf : Measurable f) :
    Session T M (fun x => (μ x).map f) := by
  simp_rw [← Measure.bind_dirac_eq_map _ hf]
  exact .randomize h (Kernel.deterministic f hf)

theorem refines (T : ℝ) (M : Z → Device.{u} a) : Refines (experiments T M) T M :=
  fun {_} [_] {_} h => Session.enlarge h


end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
