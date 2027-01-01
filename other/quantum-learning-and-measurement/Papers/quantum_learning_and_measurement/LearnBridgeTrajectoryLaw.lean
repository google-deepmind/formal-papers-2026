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

public import Papers.quantum_learning_and_measurement.LearnBridgeKrausHistory
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From purified trajectory probabilities to a common finite reference
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w s
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}

/-- `TrajectoryLaw` in from purified trajectory probabilities to a common finite reference. -/
def TrajectoryLaw (μ : X → Measure H) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (b l : ℕ)
      (f : X → Y → ℝ≥0∞) (report : Y → H),
    IsProbabilityMeasure ν ∧ Measurable report ∧
    ∀ x, (∀ᵐ y ∂ν, Kraus.Weight.{w} b l (f x y)) ∧ μ x = (ν.withDensity (f x)).map report

theorem trajectory_bound {ν : Measure Y} [IsFiniteMeasure ν] {b l : ℕ}
    {f : X → Y → ℝ≥0∞} {report : Y → H} (hr : Measurable report)
    (hf : ∀ x, ∀ᵐ y ∂ν, Kraus.Weight.{s} b l (f x y)) :
    Dominated (fun x => (ν.withDensity (f x)).map report) := by
  let c := ENNReal.ofReal ((b:ℝ)^l)
  have : IsFiniteMeasure (c • ν) := by
    refine ⟨?_⟩
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  refine ⟨(c • ν).map report,inferInstance,fun x => Measure.map_mono ?_ hr⟩
  rw [← withDensity_const]
  exact withDensity_mono ((hf x).mono fun _ h => h.bound)

theorem TrajectoryLaw.dominated (h : TrajectoryLaw.{u, v, w} μ) : Dominated μ := by
  obtain ⟨Y,m,ν,b,l,f,report,hν,hr,h⟩ := h
  have he : μ = fun x => (ν.withDensity (f x)).map report := funext fun x => (h x).2
  rw [he]
  exact trajectory_bound hr (fun x => (h x).1)


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
