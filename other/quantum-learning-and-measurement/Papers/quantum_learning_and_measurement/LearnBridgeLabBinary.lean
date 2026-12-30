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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabEscape
public import Papers.quantum_learning_and_measurement.LearnBridgeIdealMinimax
public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One classical bit through the prescribed binary channel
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

open Calibration ProductTest Info
open Operational (Target clean real_record recover)
open Bands (Model)

variable {U V : Type} [Fintype U]
    {S R : Rule.{0, 0} X} {p s ε : ℝ} {B : BinaryDevice} {N k j : ℕ}

open scoped Classical in
/-- `small` is given by `fun {_} [_] μ => Short G D μ`. -/
def small (G : ℝ) (D : X → Spectrum ι M) : Rule.{0,0} X :=
  fun {_} [_] μ => Short G D μ

open scoped Classical in
/-- `receiver` is given by `fun {_} [_] μ => Observed G D μ`. -/
def receiver (G : ℝ) (D : X → Spectrum ι M) : Rule.{0,0} X :=
  fun {_} [_] μ => Observed G D μ

open scoped Classical in
/-- Bit Trial in one classical bit through the prescribed binary channel. -/
inductive BitTrial (S : Rule.{0, 0} X) (B : BinaryDevice) :
    ∀ (U : Type) [Fintype U], (X → Law U) → Prop
  | draw {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (R : Y → X → Law Bool)
      (physical : ∀ y, S (fun x => record (R y x)))
      (L : X → Law Bool)
      (hi : ∀ x a, Integrable (fun y => (B.noisy (R y x)).p a) ν)
      (he : ∀ x a, (L x).p a = ∫ y, (B.noisy (R y x)).p a ∂ν) : BitTrial S B Bool L

open scoped Classical in
theorem BitTrial.privateChoice (w : Law U) (R : U → X → Law Bool)
    (h : ∀ u, S (fun x => record (R u x))) (L : X → Law Bool)
    (he : ∀ x f, (L x).avg f = w.avg fun u => (B.noisy (R u x)).avg f) :
    BitTrial S B Bool L := by
  let e := (Fintype.equivFin U).symm
  let W : Law (Fin (Fintype.card U)) := ⟨fun u => w.p (e u),fun u => w.pos _,
    (e.sum_comp w.p).trans w.total⟩
  refine .draw (drawn W) (fun v => R (e v)) (fun v => h _) L
    (fun _ _ => integrable_finsetSum_measure.mpr fun i _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) (fun x a => ?_)
  rw [drawn_int,← recover (L x) a,he]
  simp_rw [recover]
  exact (e.sum_comp (fun u => w.p u * (B.noisy (R u x)).p a)).symm


open scoped Classical in
theorem BitTrial.hardware (D : X → Spectrum ι M) {L : Spectrum ι M → Law U}
    (h : Dark.Hardware ι M G B U L) : BitTrial (small G D) B U (fun x => L (D x)) := by
  cases h with
  | mixed hd Q test _ L he =>
    exact privateChoice Q (fun i x => coin ⟨(test i).probability (D x),
      (test i).nonneg_probability (D x),(test i).probability_le (D x)⟩)
      (fun i => Short.setup D (test i) hd) _ (fun x => he (D x))

open scoped Classical in
theorem BitTrial.larger {L : X → Law U}
    (h : BitTrial (small G D) B U L) : BitTrial (receiver G D) B U L := by
  cases h with
  | draw ν R h L hi he => exact .draw ν R (fun y => Short.observed (h y)) L hi he

open scoped Classical in
theorem BitTrial.enlarge {L : X → Law U}
    (h : BitTrial (receiver G D) B U L) : Operational.Noisy G D B U L := by
  cases h with
  | draw ν R h L hi he => exact .draw ν R (fun y => Observed.enlarge (h y)) L hi he


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
