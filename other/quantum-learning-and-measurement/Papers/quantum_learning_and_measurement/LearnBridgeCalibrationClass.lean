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

public import Papers.quantum_learning_and_measurement.LearnBridgeRecordMeasure
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Calibration for any observation class between binary tests and adaptive histories
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}
open ProductTest

variable {d : X → X → ℝ} {ε γ : ℝ} {S : Type*} {p : S → X → Set.Icc (0 : ℝ) 1}
  {m n : ℕ} {P : Rule.{u, 0} X}

/-- `history` is given by `fun {_} [_] μ => Adaptive X μ`. -/
def history (X : Type u) : Rule.{u,0} X := fun {_} [_] μ => Adaptive X μ

theorem history_regular (X : Type u) : Regular (history X) :=
  fun {_} [_] {_} h => h

theorem Dominated.finite [Finite H] [MeasurableSingletonClass H]
    [∀ x, IsProbabilityMeasure (μ x)] : Dominated μ := by
  refine ⟨Measure.count,inferInstance,fun x => Measure.le_iff.mpr ?_⟩
  intro A _
  rcases A.eq_empty_or_nonempty with h | ⟨t,ht⟩
  · simp [h]
  exact (prob_le_one).trans ((Measure.count_singleton t).symm.le.trans
    (measure_mono (Set.singleton_subset_iff.mpr ht)))

theorem history_includes (p : S → X → Set.Icc (0 : ℝ) 1) : Includes (history X) p := by
  intro m n tests
  exact Adaptive.single Dominated.finite

theorem uniform_iff [Nonempty X] [Nonempty S] (hp : Includes P p)
    (hr : Regular P) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (hc : Contractive p d) (hr' : Resolves p d) :
    UniformCalibration P d ↔ Covered d :=
  ⟨fun h => uniform_necessary h hr hs ht, fun h =>
    hp.sufficient (calibrates_of_covered hc hr' h)⟩


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
