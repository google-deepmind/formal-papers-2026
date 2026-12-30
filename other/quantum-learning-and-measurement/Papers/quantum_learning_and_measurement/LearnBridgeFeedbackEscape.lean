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

public import Papers.quantum_learning_and_measurement.LearnBridgeExposureRecords

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local spectral mass for arbitrary internal instruments and adaptive preparations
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

variable [Nonempty X] [Nonempty ι] {T : Tuning M G} {r : ℝ}

open scoped Classical in
theorem criterion {R : Rule.{0, 0} X} {δ : X → X → ℝ}
    (hr : 0 < r) (hc : Contractive (T.settings D) δ)
    (hu : ∀ x y, δ x y ≤ metric G (D x) (D y))
    (hs : ∀ x y, δ x y = δ y x)
    (ht : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hi : Includes R (T.settings D))
    (hp : ∀ {Y : Type} [MeasurableSpace Y] {μ : X → Measure Y}, R μ → Protocol T D μ) :
    UniformCalibration R δ ↔ Escape D r := by
  refine ⟨fun h => T.escape_of_bounded hr (necessary (T := T) (D := D) ?_ hs ht) hc,
    fun h => hi.sufficient ((T.binary_iff hr hc hu).mpr h)⟩
  intro ε he
  obtain ⟨Y,mY,μ,f,hμ,hR,hf⟩ := h ε he
  exact ⟨Y,mY,μ,f,hμ,hp hR,hf⟩

open scoped Classical in
theorem escape (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (operational G D) ↔ Escape D r :=
  criterion hr (questions T D)
    (fun x y => (operational_le G D x y).trans (eventDistance_le _ _ _))
    (operational_symm G D) (operational_triangle G D)
    (includes T D) (fun h => h)

open scoped Classical in
theorem escape_class (D : X → Spectrum ι M) (hg : 0 < G) (hr : 0 < r) :
    UniformCalibration (experiments (Tuning.fixed M hg) D) (operational G D) ↔
      Escape D r :=
  escape _ D hr

open scoped Classical in
theorem escape_global (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (fun x y => distance G (D x) (D y)) ↔
      Escape D r :=
  criterion hr (fun q x y => setup_le (T.test q.1 q.2) id (D x) (D y))
    (fun x y => (operational_le G id (D x) (D y)).trans (eventDistance_le _ _ _))
    (fun x y => operational_symm G id (D x) (D y))
    (fun x y z => operational_triangle G id (D x) (D y) (D z))
    (includes T D) (fun h => h)

open scoped Classical in
theorem escape_upper (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (fun x y => eventDistance G (D x) (D y)) ↔
      Escape D r :=
  criterion hr (T.test_le D) (fun _ _ => eventDistance_le _ _ _)
    (fun _ _ => eventDistance_symm _ _ _) (fun _ _ _ => eventDistance_triangle _ _ _ _)
    (includes T D) (fun h => h)


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
