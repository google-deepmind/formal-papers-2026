/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TrueOverlapMeanTransfer
import Mathlib.Tactic

/-! # Mean-square convergence of the product of two squared overlaps -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

private theorem scaled_product_sq_le (x t : ℝ × ℝ) (r : ℝ)
    (hx : x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1) (ht : t.1 ∈ Icc 0 1 ∧ t.2 ∈ Icc 0 1) :
    (r * x.1 * x.2 - r * t.1 * t.2) ^ 2 ≤ (4 * r ^ 2) * dist x t ^ 2 := by
  have hdiff : |x.1 * x.2 - t.1 * t.2| ≤ 2 * dist x t := calc
    _ = |x.1 * (x.2 - t.2) + (x.1 - t.1) * t.2| := by ring_nf
    _ ≤ |x.1 * (x.2 - t.2)| + |(x.1 - t.1) * t.2| := abs_add_le _ _
    _ ≤ |x.2 - t.2| + |x.1 - t.1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1.1, abs_of_nonneg ht.2.1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hx.1.2)
        (mul_le_of_le_one_right (abs_nonneg _) ht.2.2)
    _ ≤ _ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, two_mul]
      exact add_le_add (le_max_right _ _) (le_max_left _ _)
  calc
    _ = r ^ 2 * |x.1 * x.2 - t.1 * t.2| ^ 2 := by rw [sq_abs]; ring
    _ ≤ r ^ 2 * (2 * dist x t) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg r)
    _ = _ := by ring

/-- On the unit square, convergence in mean square of the overlap pair implies convergence
in mean square of its product multiplied by any fixed scalar. -/
theorem overlapPair_scaled_product_mean_square {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (A : ∀ n, Ω n → ℝ × ℝ) (t : ℝ × ℝ) (r : ℝ) (hA : ∀ n, Measurable (A n))
    (hunit : ∀ n z, (A n z).1 ∈ Icc 0 1 ∧ (A n z).2 ∈ Icc 0 1)
    (ht : t.1 ∈ Icc 0 1 ∧ t.2 ∈ Icc 0 1)
    (hlim : Tendsto (fun n ↦ ∫ z, dist (A n z) t ^ 2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, (r * (A n z).1 * (A n z).2 - r * t.1 * t.2) ^ 2 ∂P n)
      atTop (𝓝 0) := by
  have hupper := hlim.const_mul (4 * r ^ 2)
  rw [mul_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ integral_nonneg fun z ↦ sq_nonneg _)
  intro n
  have hi : Integrable (fun z ↦ dist (A n z) t ^ 2) (P n) := by
    apply Integrable.of_bound (((hA n).dist measurable_const).pow_const 2).aestronglyMeasurable 1
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using
      pow_le_pow_left₀ dist_nonneg (overlapPair_dist_le_one (hunit n z) ht) 2
  calc
    _ ≤ ∫ z, (4 * r ^ 2) * dist (A n z) t ^ 2 ∂P n :=
      integral_mono_of_nonneg (.of_forall fun z ↦ sq_nonneg _) (hi.const_mul _)
        (.of_forall fun z ↦ scaled_product_sq_le (A n z) t r (hunit n z) ht)
    _ = _ := integral_const_mul _ _

end Papers.arxiv_2612_50207
