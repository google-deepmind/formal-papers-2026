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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabSetup
public import Papers.quantum_learning_and_measurement.LearnBridgeSessionCons
public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackEscape

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurable relabelling and feedback across fresh exposures
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Calibration
open Control.Spin.Actual (rename_local map_mix)
variable {f : Ω → Y}

theorem Measured.relabel (h : Measured D A r d n l v μ) (hf : Measurable f) :
    Measured D A r d n l v (fun x => (μ x).map f) := by
  induction h with
  | endAt hd h v S B =>
    simp_rw [← rename_local B hf]
    exact .endAt hd h v S _
  | branch hd hl hr v S B K tail ih =>
    simp_rw [map_mix _ _ hf]
    refine .branch hd hl hr v S B (fun x => (K x).map f) ?_
    intro y
    simp_rw [Kernel.map_apply _ hf]
    exact ih y

theorem Observed.relabel (h : Observed G D μ) (hf : Measurable f) :
    Observed G D (fun x => (μ x).map f) := by
  obtain ⟨H,hH,hI,hC,hF,A,d,n,u,hu,h⟩ := h
  exact ⟨H,hH,hI,hC,hF,A,d,n,u,hu,h.relabel hf⟩



/-- Session in measurable relabelling and feedback across fresh exposures. -/
inductive Session (G : ℝ) (D : X → Spectrum ι M) :
    {Y : Type} → [MeasurableSpace Y] → (X → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Session G D (fun _ => ν)
  | observe {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y} (h : Observed G D ν) :
      Session G D ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Session G D ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Session G D (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Session G D ν)
      (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Observed G D (fun x => K x t)) :
      Session G D (fun x => K x ∘ₘ ν x)

/-- `experiments` is given by `fun {_} [_] ν => Session G D ν`. -/
def experiments (G : ℝ) (D : X → Spectrum ι M) : Rule.{_,0} X :=
  fun {_} [_] ν => Session G D ν

theorem Session.enlarge (h : Session G D μ) (T : Tuning M G) : Wick.During.Protocol T D μ := by
  induction h with
  | start ν => exact .start ν
  | observe h => exact .observe h.enlarge
  | randomize old K ih => exact .randomize ih K
  | adaptive old K h ih => exact .adaptive ih K (fun t => (h t).enlarge)

theorem Session.probability (h : Session G D μ) (x : X) : IsProbabilityMeasure (μ x) := by
  induction h with
  | start ν => infer_instance
  | observe h => exact h.probability x
  | randomize old K ih => infer_instance
  | adaptive old K h ih => infer_instance

theorem Session.relabel (h : Session G D μ) {f : Ω → Y} (hf : Measurable f) :
    Session G D (fun x => (μ x).map f) := by
  simp_rw [← Measure.bind_dirac_eq_map _ hf]
  exact .randomize h (Kernel.deterministic f hf)



end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
