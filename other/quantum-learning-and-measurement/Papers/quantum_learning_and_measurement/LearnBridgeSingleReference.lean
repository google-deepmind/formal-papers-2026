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

public import Papers.quantum_learning_and_measurement.LearnBridgeSingleClock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite reference rules for the instrument densities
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

open QuantumLearning.ProductTest (Law)
variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- `law` is given by `⟨p.weight,p.nonneg,p.total⟩`. -/
def law (p : Lottery J) : Law J := ⟨p.weight,p.nonneg,p.total⟩

/-- `reference` is given by `Calibration.record (law p)`. -/
def reference (p : Lottery J) := Calibration.record (law p)

instance probability (p : Lottery J) : IsProbabilityMeasure (reference p) :=
  inferInstanceAs (IsProbabilityMeasure (Calibration.record (law p)))

theorem reference_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : Lottery J) (f : J → V) :
    (∫ j, f j ∂reference p) = p.average f := by
  unfold reference Calibration.record
  rw [integral_sum_measure (show Integrable f (reference p) from Integrable.of_finite),tsum_fintype]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ((law p).pos j)]
  rfl

/-- `fair` has type `Lottery Bool` in finite reference rules for the instrument densities. -/
def fair : Lottery Bool :=
  ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩

theorem fair_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : Bool → V) :
    (∫ j, f j ∂reference fair) = ((1:ℝ)/2) • (f true + f false) := by
  rw [reference_integral,Lottery.average,Fintype.sum_bool,smul_add]
  rfl

/-- `discreteKernel` is given by `⟨μ,measurable_of_countable μ⟩`. -/
def discreteKernel (μ : J → Measure Ω) : Kernel J Ω :=
  ⟨μ,measurable_of_countable μ⟩

theorem evaluateKernel (p : Lottery J) (μ : J → Measure Ω) (hm : ∀ j, IsFiniteMeasure (μ j))
    {s : Set Ω} (hs : MeasurableSet s) :
    (discreteKernel μ ∘ₘ reference p).real s = p.average (fun j => (μ j).real s) :=
  (Feedback.real_integral _ _ hs hm).symm.trans (reference_integral p _)


end Single
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
