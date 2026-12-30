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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqLaw
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Changing the history law uniformly over all bounded continuation tests
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open scoped Classical in
theorem layer_integrable (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → ℝ) :
    IntegrableOn (fun t : ℝ => ν.real {y | t ≤ f y}) (Set.Ioc 0 1) volume := by
  have h : Antitone (fun t : ℝ => ν.real {y | t ≤ f y}) :=
    fun _ _ h => measureReal_mono (fun _ hy => le_trans h hy)
  refine (integrableOn_const (C := ν.real Set.univ) (by simp)).mono'
    h.measurable.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

open scoped Classical in
theorem change_bound (ν ρ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {ε : ℝ} (h : ∀ s : Set Ω, MeasurableSet s → |ν.real s - ρ.real s| ≤ ε)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    |(∫ y, f y ∂ν) - (∫ y, f y ∂ρ)| ≤ ε := by
  have hi (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hb y).1]; exact (hb y).2)
  have he (μ : Measure Ω) [IsFiniteMeasure μ] : (∫ y, f y ∂μ) =
      ∫ t in Set.Ioc (0:ℝ) 1, μ.real {y | t ≤ f y} :=
    (hi μ).integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun y => (hb y).1)
      (Eventually.of_forall fun y => (hb y).2)
  rw [he ν,he ρ,← integral_sub (layer_integrable ν f) (layer_integrable ρ f),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε) (by simp) fun t _ => ?_).trans_eq
    (by simp [Real.volume_real_Ioc])
  rw [Real.norm_eq_abs]
  exact h _ (measurableSet_le measurable_const hf)


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
