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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakDiagonal
public import Papers.quantum_learning_and_measurement.LearnBridgeWickAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Weak convergence integrated over sections of a product test
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {u : ℕ → Ω → ℂ} {v : ℕ → Y → ℂ} {f : Ω × Y → ℂ} {B C : ℝ}

open scoped Classical in
/-- `sectionValue` is given by `∫ x, u n x * f (x,y) ∂μ`. -/
def sectionValue (μ : Measure Ω) (u : ℕ → Ω → ℂ) (f : Ω × Y → ℂ) (n : ℕ) (y : Y) :=
  ∫ x, u n x * f (x,y) ∂μ

omit [SFinite μ] [SFinite ν] in
open scoped Classical in
theorem mixed (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ B)
    (hf : Integrable f (μ.prod ν)) (n : ℕ) :
    Integrable (fun p => u n p.1 * f p) (μ.prod ν) :=
  hf.bdd_mul ((hu _).comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => hb n p.1)

omit [SFinite μ] [MeasurableSpace Y] in
open scoped Classical in
theorem section_bound (hb : ∀ n x, ‖u n x‖ ≤ B) {y : Y} (hy : Integrable (fun x => f (x, y)) μ)
    (n : ℕ) : ‖sectionValue μ u f n y‖ ≤ B * ∫ x, ‖f (x,y)‖ ∂μ := by
  refine (norm_integral_le_of_norm_le (hy.norm.const_mul B)
    (Eventually.of_forall fun x => ?_)).trans_eq (integral_const_mul _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)

omit [SFinite μ] [MeasurableSpace Y] in
open scoped Classical in
theorem Stable.section_limit (h : Stable μ u) {y : Y} (hy : Integrable (fun x => f (x, y)) μ)
    (hc : ∀ n y, ‖v n y‖ ≤ C) {i j : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop) :
    Tendsto (fun n => v n y * (sectionValue μ u f (i n) y - sectionValue μ u f (j n) y))
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (h _ hy)
  have hd : Tendsto (fun n => sectionValue μ u f (i n) y - sectionValue μ u f (j n) y)
      atTop (𝓝 0) := sub_self L ▸ ((hL.comp hi).sub (hL.comp hj))
  refine squeeze_zero_norm (fun n => ?_)
    (show Tendsto (fun n => C * ‖sectionValue μ u f (i n) y - sectionValue μ u f (j n) y‖)
      atTop (𝓝 0) by simpa only [norm_zero,mul_zero] using hd.norm.const_mul C)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ _) (norm_nonneg _)


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
