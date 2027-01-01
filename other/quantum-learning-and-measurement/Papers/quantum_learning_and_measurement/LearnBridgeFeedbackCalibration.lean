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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform calibration with feedback both during and between exposures
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

namespace Feedback
open Policy

variable {P : Set Trial}

open ProbabilityTheory ProductTest Readout
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

/-- Interactive in uniform calibration with feedback both during and between exposures. -/
inductive Interactive (T : ℝ) (M : X → Device.{u} a) :
    {Y : Type} → [MeasurableSpace Y] → (X → Measure Y) → Prop
  | start {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
      Interactive T M (fun _ => ν)
  | spins (m n : ℕ) (tests : Fin m → Bit T) :
      Interactive T M (fun x => record (sample (vector (binary T M) tests x) n))
  | observe {Y : Type} [MeasurableSpace Y] {ν : X → Measure Y} (h : Observed T M ν) :
      Interactive T M ν
  | randomize {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Interactive T M ν)
      (K : Kernel H Y) [IsMarkovKernel K] :
      Interactive T M (fun x => K ∘ₘ ν x)
  | adaptive {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
      {ν : X → Measure H} (old : Interactive T M ν)
      (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (h : ∀ t, Observed T M (fun x => K x t)) :
      Interactive T M (fun x => K x ∘ₘ ν x)

/-- `experiments` is given by `fun {_} [_] ν => Interactive T M ν`. -/
def experiments (T : ℝ) (M : X → Device.{u} a) : Rule.{_,0} X :=
  fun {_} [_] ν => Interactive T M ν

theorem vanishing (h : experiments T M μ) : Vanishing μ := by
  change Interactive T M μ at h
  induction h with
  | start ν => exact (Calibration.Dominated.common _).vanishing
  | spins m n tests => exact Calibration.Dominated.finite.vanishing
  | observe h => exact h.vanishing
  | randomize old K ih =>
    exact ih.next (fun _ => K) (fun t => (Calibration.Dominated.common _).vanishing)
  | adaptive old K hc ih => exact ih.next K (fun t => (hc t).vanishing)

theorem includes (T : ℝ) (M : X → Device.{u} a) :
    Includes (experiments T M) (binary T M) :=
  fun m n tests => Interactive.spins m n tests

theorem necessary {d : X → X → ℝ} (h : UniformCalibration (experiments T M) d)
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

theorem continuous [Nonempty X] (ha : 0 < a) (hT : 0 < T) (M : X → Device.{u} a) :
    EquivalentConditions ha hT M (metric T) (experiments T M) := by
  have h := metric_operational.{u} ha hT.le
  obtain ⟨_,h₁,h₂,h₃⟩ := Policy.continuous ha hT M
  refine ⟨⟨fun hc => necessary hc (fun x y => h.symm _ _)
    (fun x y z => h.triangle _ _ _),?_⟩,h₁,h₂,h₃⟩
  exact fun hc => (includes T M).sufficient (h₃.mp (h₂.mp (h₁.mp hc)))


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
