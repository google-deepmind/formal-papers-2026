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

public import Papers.quantum_learning_and_measurement.LearnBridgeRecordReduction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equicontinuity on a totally bounded family turns pointwise Cauchy into uniform Cauchy
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open scoped Classical in
theorem compactTests {E : Type*} [PseudoMetricSpace E] {s : Set E} (hs : TotallyBounded s)
    (f : ℕ → E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ n x y, |f n x - f n y| ≤ c * dist x y)
    (hf : ∀ y ∈ s, CauchySeq (fun n => f n y)) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ s, |f n x - f m x| < ε := by
  obtain ⟨t,ht,ht',hcov⟩ := Metric.finite_approx_of_totallyBounded hs
    (ε/3 / (c+1)) (by positivity)
  choose! k hk using fun y hy => Metric.cauchySeq_iff.mp (hf y (ht hy)) (ε/3) (by positivity)
  refine ⟨ht'.toFinset.sup k,fun n hn m hm x hx => ?_⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcov hx)
  obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
  have hle : k y ≤ ht'.toFinset.sup k := le_sup (f := k) (ht'.mem_toFinset.mpr hyt)
  have hmid := hk y hyt n (hle.trans hn) m (hle.trans hm)
  rw [Real.dist_eq] at hmid
  have hdist := (lt_div_iff₀ (by positivity : 0 < c+1)).mp (Metric.mem_ball.mp hxy)
  have hn' := hl n x y
  have hm' := hl m x y
  rw [abs_lt] at hmid ⊢
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn'
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm'
  constructor <;> linarith [dist_nonneg (x := x) (y := y)]


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
