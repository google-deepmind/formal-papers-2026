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

public import Papers.quantum_learning_and_measurement.LearnBridgePairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stability of scalar tests and moments under bounded pointwise limits
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

variable {G : ℕ → (∀ i, X i) → ℝ} {F : (∀ i, X i) → ℝ}

theorem oneNorm_limit (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k, Measurable (G k)) (hb : ∀ k x, |G k x| ≤ 1)
    (ht : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => oneNorm μ (G k)) atTop (𝓝 (oneNorm μ F)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (continuous_abs.measurable.comp (hm k)).aestronglyMeasurable) (integrable_const _)
  · intro k
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Function.comp_apply, abs_abs] using hb k x
  · exact Eventually.of_forall fun x => (ht x).abs

theorem squareMean_limit (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k, Measurable (G k)) (hb : ∀ k x, |G k x| ≤ 1)
    (ht : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => squareMean μ (G k)) atTop (𝓝 (squareMean μ F)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => ((hm k).pow_const 2).aestronglyMeasurable) (integrable_const _)
  · intro k
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb k x)
  · exact Eventually.of_forall fun x => (ht x).pow 2

theorem difference_limit (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ k, Measurable (G k)) (hb : ∀ k x, |G k x| ≤ 1)
    (hf : Measurable F) (hu : ∀ x, |F x| ≤ 1)
    (ht : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => oneNorm μ (fun x => G k x - F x)) atTop (𝓝 0) := by
  have hh : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂Measure.pi μ := by simp
  rw [hh]
  apply tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun k => (continuous_abs.measurable.comp ((hm k).sub hf)).aestronglyMeasurable)
        (integrable_const _)
  · intro k
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Function.comp_apply, abs_abs]
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith only [hb k x, hu x])
  · refine Eventually.of_forall fun x => ?_
    simpa only [sub_self, abs_zero, Function.comp_apply, Pi.sub_apply] using
      ((ht x).sub (tendsto_const_nhds (x := F x))).abs


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
