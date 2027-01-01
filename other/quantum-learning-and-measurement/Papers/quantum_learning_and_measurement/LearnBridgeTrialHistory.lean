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

public import Papers.quantum_learning_and_measurement.LearnBridgeAdaptiveLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite adaptive trials with unbounded policy sizes across histories
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}

/-- Adaptive in finite adaptive trials with unbounded policy sizes across histories. -/
inductive Adaptive (X : Type u) : {Y : Type v} → [MeasurableSpace Y] → (X → Measure Y) → Prop
  | single {Y : Type v} [MeasurableSpace Y] {ν : X → Measure Y} (h : Dominated ν) :
      Adaptive X ν
  | next {H Y : Type v} [MeasurableSpace H] [MeasurableSpace Y] {ν : X → Measure H}
      (old : Adaptive X ν) (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
      (conditional : ∀ t, Dominated (fun x => K x t)) :
      Adaptive X (fun x => K x ∘ₘ ν x)

theorem Adaptive.vanishing (h : Adaptive X μ) : Vanishing μ := by
  induction h with
  | single h => exact h.vanishing
  | next old K conditional ih => exact ih.next K (fun t => (conditional t).vanishing)

theorem Dominated.common (ν : Measure H) [IsFiniteMeasure ν] :
    Dominated (fun _ : X => ν) :=
  ⟨ν,inferInstance,fun _ => le_rfl⟩

theorem Vanishing.events (h : Vanishing μ) (z : ℕ → X) (E : ℕ → Set H)
    (hm : ∀ n, MeasurableSet (E n))
    (hd : ∀ i j, i < j → ∀ t ∈ E i, t ∉ E j) :
    Tendsto (fun n => μ (z n) (E n)) atTop (𝓝 0) := by
  let f : ℕ → H → ℝ≥0∞ := fun n => (E n).indicator 1
  have hf (n) : Measurable (f n) := measurable_const.indicator (hm n)
  have hb (n t) : f n t ≤ 1 := by
    by_cases ht : t ∈ E n <;> simp [f,ht]
  have hl (t) : Tendsto (fun n => f n t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases he : ∃ i, t ∈ E i
    · obtain ⟨i,hi⟩ := he
      filter_upwards [eventually_gt_atTop i] with j hj
      exact (Set.indicator_of_notMem (hd i j hj t hi) _).symm
    push Not at he
    exact Eventually.of_forall fun n => (Set.indicator_of_notMem (he n) _).symm
  have hh := h z f hf hb hl
  simpa only [f, lintegral_indicator_one (hm _)] using hh


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
