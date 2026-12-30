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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqAdditive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Existence of the limiting measure in total variation
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

namespace Variation

variable [∀ x, IsFiniteMeasure (μ x)] (h : Variation z μ)

open scoped Classical in
/-- `law` has type `Measure Ω` in existence of the limiting measure in total variation. -/
def law (h : Variation z μ) : Measure Ω :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (value z μ s))
    (by
      have h0 : value z μ ∅ = 0 :=
        tendsto_nhds_unique (h.tends MeasurableSet.empty) (by simp)
      rw [h0,ENNReal.ofReal_zero])
    (by
      intro f hf hd
      have hs := h.additive hf hd
      rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => h.nonneg (hf i)) hs.summable])

open scoped Classical in
theorem apply {s : Set Ω} (hs : MeasurableSet s) :
    h.law s = ENNReal.ofReal (value z μ s) := Measure.ofMeasurable_apply _ hs

open scoped Classical in
theorem finite : IsFiniteMeasure h.law where
  measure_univ_lt_top := by rw [h.apply MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

open scoped Classical in
theorem converges : Converges z μ h.law := by
  intro ε he
  obtain ⟨N,hN⟩ := h.uniform ε he
  refine ⟨N,fun n hn s hs => ?_⟩
  rw [Measure.real,Measure.real,h.apply hs,ENNReal.toReal_ofReal (h.nonneg hs)]
  exact hN n hn s hs

end Variation

open scoped Classical in
theorem Variation.probability [∀ x, IsProbabilityMeasure (μ x)] (h : Variation z μ) :
    IsProbabilityMeasure h.law where
  measure_univ := by
    have h1 : Variation.value z μ Set.univ = 1 :=
      tendsto_nhds_unique (h.tends MeasurableSet.univ) (by simp)
    rw [h.apply MeasurableSet.univ,h1,ENNReal.ofReal_one]


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
