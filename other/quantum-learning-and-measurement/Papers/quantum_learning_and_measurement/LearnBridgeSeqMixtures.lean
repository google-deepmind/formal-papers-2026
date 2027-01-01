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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqVariation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cauchy output laws under a common record density
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

open QuantumLearning.Control.Feedback (real_integrable real_integral)

open scoped Classical in
theorem Variation.mixture {ν : Measure Y} (K : X → Kernel Y Ω)
    (hf : ∀ x, IsFiniteMeasure (K x ∘ₘ ν)) (hfin : ∀ x y, IsFiniteMeasure (K x y))
    (h : ∀ y, Variation z (fun x => K x y))
    {w : Y → ℝ} (hw : Integrable w ν)
    (hb : ∀ x y, (K x y).real Set.univ ≤ w y) :
    Variation z (fun x => K x ∘ₘ ν) := by
  refine Variation.of_varying fun i j hi hj s hs => ?_
  let f : ℕ → Y → ℝ := fun n y => (K (z (i n)) y).real (s n) - (K (z (j n)) y).real (s n)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) ν :=
    ((real_integrable _ (hs n) (hf (z (i n)))).sub
      (real_integrable _ (hs n) (hf (z (j n))))).aestronglyMeasurable
  have he (n : ℕ) (y : Y) : ‖f n y‖ ≤ w y := by
    have hle (x) := (measureReal_mono (μ := K x y) (Set.subset_univ (s n))).trans (hb x y)
    rw [Real.norm_eq_abs]
    have hn : 0 ≤ (K (z (i n)) y).real (s n) := measureReal_nonneg
    refine abs_le.mpr ⟨?_, (sub_le_self _ measureReal_nonneg).trans (hle (z (i n)))⟩
    unfold f
    linarith [hle (z (j n))]
  have hd := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => 0) w hm hw
    (fun n => Eventually.of_forall (he n))
    (Eventually.of_forall fun y => (h y).varying hi hj hs)
  have he' (n) : (∫ y, f n y ∂ν) =
      (K (z (i n)) ∘ₘ ν).real (s n) - (K (z (j n)) ∘ₘ ν).real (s n) := by
    rw [← real_integral _ _ (hs n) (hfin _),← real_integral _ _ (hs n) (hfin _),
      ← integral_sub (real_integrable _ (hs n) (hf _)) (real_integrable _ (hs n) (hf _))]
  simpa only [he',integral_zero] using hd


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
