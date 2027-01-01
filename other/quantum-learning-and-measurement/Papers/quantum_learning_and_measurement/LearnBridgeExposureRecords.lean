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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform learning with feedback within and between Gaussian preparations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex
    small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}

open Readout

open scoped Classical in
/-- Protocol in uniform learning with feedback within and between Gaussian preparations. -/
inductive Protocol (T : Tuning M G) (D : X → Spectrum ι M) :
    {Y : Type} → [MeasurableSpace Y] → (X → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Protocol T D (fun _ => ν)
  | parity (m n : ℕ) (tests : Fin m → Tuning.Question ι) :
      Protocol T D (fun x => record (sample (Calibration.vector (T.settings D) tests x) n))
  | observe {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y} (h : Recorded G D ν) :
      Protocol T D ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Protocol T D ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Protocol T D (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Protocol T D ν)
      (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Recorded G D (fun x => K x t)) :
      Protocol T D (fun x => K x ∘ₘ ν x)

open scoped Classical in
/-- `experiments` is given by `fun {_} [_] ν => Protocol T D ν`. -/
def experiments (T : Tuning M G) (D : X → Spectrum ι M) : Rule.{_,0} X :=
  fun {_} [_] ν => Protocol T D ν

variable {T : Tuning M G}

open scoped Classical in
theorem vanishing (h : experiments T D μ) : Vanishing μ := by
  change Protocol T D μ at h
  induction h with
  | start ν => exact (Calibration.Dominated.common _).vanishing
  | parity m n tests => exact Calibration.Dominated.finite.vanishing
  | observe h => exact h.vanishing
  | randomize old K ih =>
    exact ih.next (fun _ => K) (fun t => (Calibration.Dominated.common _).vanishing)
  | adaptive old K hc ih => exact ih.next K (fun t => (hc t).vanishing)

open scoped Classical in
theorem includes (T : Tuning M G) (D : X → Spectrum ι M) :
    Includes (experiments T D) (T.settings D) :=
  fun m n tests => Protocol.parity m n tests

open scoped Classical in
theorem necessary {d : X → X → ℝ} (h : UniformCalibration (experiments T D) d)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Covered d := by
  by_contra hf
  obtain ⟨ε,he,z,hz⟩ := separated hf
  obtain ⟨Y,mY,ν,out,_,hp,hu⟩ := h _ (half_pos he)
  let E (i : ℕ) := {t | d (z i) (out t) ≤ ε/2}
  have hd : ∀ i j, i < j → ∀ t ∈ E i, t ∉ E j := by
    intro i j hij t hi hj
    apply (hz i j hij).not_ge
    refine (ht _ (out t) _).trans ?_
    rw [hs (out t)]
    exact (add_le_add hj hi).trans_eq (add_halves ε)
  have hl := (vanishing hp).events z E (fun i => (hu _).1) hd
  obtain ⟨i,hi⟩ := (hl.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (2/3)))).exists
  exact (not_lt_of_ge (hu (z i)).2) hi


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
