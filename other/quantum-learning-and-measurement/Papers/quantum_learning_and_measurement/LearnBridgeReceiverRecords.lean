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

public import Papers.quantum_learning_and_measurement.LearnBridgeReceiverEffects

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurable records with Born laws on the final accessible space
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Control.Readout (Detector effect)
open QuantumLearning.Control (majorant majorant_sum)
open Calibration

variable {G : ℝ} {X : Type} {D : X → Spectrum ι M} {P Q : Spectrum ι M} {r : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

/-- `Observed` in measurable records with Born laws on the final accessible space. -/
def Observed (G : ℝ) (D : X → Spectrum ι M) (μ : X → Measure Ω) :=
  (∀ x, IsProbabilityMeasure (μ x)) ∧
  ∃ (H F : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
    (R : Receiver ι H G) (L : Detector Ω H F),
    ‖R.input‖ = 1 ∧ ∀ x s (hs : MeasurableSet s),
      (μ x).real s = ((R.observeEvent (L.branch s) (L.small hs)).response (D x)).re

theorem Observed.bound (h : Observed G D μ) (x y : X) {s : Set Ω} (hs : MeasurableSet s) :
    |(μ x).real s - (μ y).real s| ≤ eventDistance G (D x) (D y) := by
  obtain ⟨-,H,F,nH,iH,cH,fH,nF,iF,cF,R,L,hi,hr⟩ := h
  rw [hr _ _ hs,hr _ _ hs]
  exact (R.observeEvent _ _).le_eventDistance hi (R.observe_positive _ _) _ _

theorem Observed.dominated (h : Observed G D μ) : Calibration.Dominated μ := by
  obtain ⟨hp,H,F,nH,iH,cH,fH,nF,iF,cF,R,L,-,hr⟩ := h
  let C := Real.exp (Receiver.growth M G)
  refine ⟨ENNReal.ofReal C • L.traceMeasure,⟨?_⟩,fun x => Measure.le_iff.mpr ?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  intro s hs
  rw [smul_apply,smul_eq_mul,L.trace_apply hs,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_comm C,← ENNReal.ofReal_toReal (measure_ne_top (μ x) s)]
  refine ENNReal.ofReal_le_ofReal ?_
  change (μ x).real s ≤ _
  rw [hr _ _ hs]
  exact R.event_bound _ _ hs

open Readout ProbabilityTheory

/-- Protocol in measurable records with Born laws on the final accessible space. -/
inductive Protocol (T : Tuning M G) (D : X → Spectrum ι M) :
    {Y : Type} → [MeasurableSpace Y] → (X → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Protocol T D (fun _ => ν)
  | parity (m n : ℕ) (tests : Fin m → Tuning.Question ι) :
      Protocol T D (fun x => record (sample (vector (T.settings D) tests x) n))
  | observe {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y} (h : Observed G D ν) :
      Protocol T D ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Protocol T D ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Protocol T D (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Protocol T D ν)
      (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Observed G D (fun x => K x t)) :
      Protocol T D (fun x => K x ∘ₘ ν x)

/-- `experiments` is given by `fun {_} [_] ν => Protocol T D ν`. -/
def experiments (T : Tuning M G) (D : X → Spectrum ι M) : Rule.{_,0} X :=
  fun {_} [_] ν => Protocol T D ν

theorem experiments_regular (T : Tuning M G) (D : X → Spectrum ι M) :
    Calibration.Regular (experiments T D) := by
  intro H _ ν h
  change Protocol T D ν at h
  induction h with
  | start ν => exact Adaptive.single (Calibration.Dominated.common _)
  | parity m n tests => exact Adaptive.single Calibration.Dominated.finite
  | observe h => exact Adaptive.single (h.dominated)
  | randomize old K ih => exact ih.next (fun _ => K) (fun t => Calibration.Dominated.common _)
  | adaptive old K hc ih => exact ih.next K (fun t => (hc t).dominated)

theorem experiments_include (T : Tuning M G) (D : X → Spectrum ι M) :
    Includes (experiments T D) (T.settings D) :=
  fun m n tests => Protocol.parity m n tests



end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
