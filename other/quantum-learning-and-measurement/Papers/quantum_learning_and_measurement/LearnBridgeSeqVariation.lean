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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Total variation Cauchy characterized by every moving sequence of events
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open scoped Classical in
/-- `Variation` is given by `∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ s : Set Ω,
MeasurableSet s → |(μ (z n)).real s - (μ (z m)).real s| < ε`. -/
def Variation (z : ℕ → X) (μ : X → Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ s : Set Ω, MeasurableSet s →
    |(μ (z n)).real s - (μ (z m)).real s| < ε

namespace Variation

open scoped Classical in
theorem varying (h : Variation z μ) {i j : ℕ → ℕ} (hi : ∀ n, n ≤ i n) (hj : ∀ n, n ≤ j n)
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n)) :
    Tendsto (fun n => (μ (z (i n))).real (s n) - (μ (z (j n))).real (s n))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h ε he
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hN _ (hn.trans (hi n)) _ (hn.trans (hj n)) _ (hs n)

open scoped Classical in
theorem of_varying (h : ∀ i j : ℕ → ℕ, (∀ n, n ≤ i n) → (∀ n, n ≤ j n) →
    ∀ s : ℕ → Set Ω, (∀ n, MeasurableSet (s n)) →
      Tendsto (fun n => (μ (z (i n))).real (s n) - (μ (z (j n))).real (s n))
        atTop (𝓝 0)) :
    Variation z μ := by
  by_contra hh
  unfold Variation at hh
  push Not at hh
  obtain ⟨ε,he,hN⟩ := hh
  choose i hi j hj s hs hf using hN
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (h i j hi hj s hs) ε he).exists
  rw [Real.dist_eq,sub_zero] at hn
  exact (not_lt.mpr (hf n)) hn


end Variation

end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
