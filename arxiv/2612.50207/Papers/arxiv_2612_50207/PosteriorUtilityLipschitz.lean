/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorUtilityBounds
import Mathlib.Tactic

/-! # Dependence of the posterior utility on the two unit directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory
open scoped RealInnerProductSpace

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
variable (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)

/-- Reversing the first direction preserves its squared alignment. -/
theorem posteriorUtility_neg_left (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    posteriorUtility μ U V (-a) b = posteriorUtility μ U V a b := by
  simp [posteriorUtility, inner_neg_left]

/-- Reversing the second direction preserves its squared alignment. -/
theorem posteriorUtility_neg_right (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    posteriorUtility μ U V a (-b) = posteriorUtility μ U V a b := by
  simp [posteriorUtility, inner_neg_left]

/-- A simultaneous sign change of both fitted directions preserves posterior utility. -/
theorem posteriorUtility_neg_neg (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    posteriorUtility μ U V (-a) (-b) = posteriorUtility μ U V a b := by
  rw [posteriorUtility_neg_left, posteriorUtility_neg_right]

private theorem unit_inner_abs_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a u : E} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) : |⟪a, u⟫| ≤ 1 := by
  simpa only [ha, hu, one_mul] using abs_real_inner_le_norm a u

private theorem sq_inner_abs_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a a' u : E} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hu : ‖u‖ = 1) :
    |⟪a, u⟫ ^ 2 - ⟪a', u⟫ ^ 2| ≤ 2 * ‖a - a'‖ := by
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) zero_le_two
  · exact ((abs_add_le _ _).trans (add_le_add (unit_inner_abs_le_one ha hu)
      (unit_inner_abs_le_one ha' hu))).trans_eq (by norm_num)
  · simpa only [inner_sub_left, hu, mul_one] using abs_real_inner_le_norm (a - a') u

private theorem unit_product_abs_sub_le {a a' u : EuclideanSpace ℝ ι}
    {b b' v : EuclideanSpace ℝ κ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hu : ‖u‖ = 1)
    (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hv : ‖v‖ = 1) :
    |⟪a, u⟫ ^ 2 * ⟪b, v⟫ ^ 2 - ⟪a', u⟫ ^ 2 * ⟪b', v⟫ ^ 2| ≤
      2 * (‖a - a'‖ + ‖b - b'‖) := by
  let A := ⟪a, u⟫ ^ 2
  let A' := ⟪a', u⟫ ^ 2
  let B := ⟪b, v⟫ ^ 2
  let B' := ⟪b', v⟫ ^ 2
  have hA' : A' ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (unit_inner_abs_le_one ha' hu)
  have hB : B ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (unit_inner_abs_le_one hb hv)
  calc
    |A * B - A' * B'| = |(A - A') * B + A' * (B - B')| := by congr 1; ring
    _ ≤ |(A - A') * B| + |A' * (B - B')| := abs_add_le _ _
    _ ≤ |A - A'| + |B - B'| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _ : 0 ≤ B),
        abs_of_nonneg (sq_nonneg _ : 0 ≤ A')]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hB)
        (mul_le_of_le_one_left (abs_nonneg _) hA')
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (sq_inner_abs_sub_le ha ha' hu) (sq_inner_abs_sub_le hb hb' hv)

variable [IsProbabilityMeasure μ]
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)

include hU hV hu hv

/-- On unit directions, the posterior utility is 2-Lipschitz in the sum of the two distances. -/
theorem posteriorUtility_abs_sub_le (a a' : EuclideanSpace ℝ ι) (b b' : EuclideanSpace ℝ κ)
    (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) :
    |posteriorUtility μ U V a b - posteriorUtility μ U V a' b'| ≤
      2 * (‖a - a'‖ + ‖b - b'‖) := by
  let F (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (ω : Ω) :=
    ⟪x, U ω⟫ ^ 2 * ⟪y, V ω⟫ ^ 2
  have hint (x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Integrable (F x y) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [F]
      fun_prop
    · filter_upwards [hu, hv] with ω hωu hωv
      change ‖⟪x, U ω⟫ ^ 2 * ⟪y, V ω⟫ ^ 2‖ ≤ 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul ((sq_le_one_iff_abs_le_one _).2 (unit_inner_abs_le_one hx hωu))
        ((sq_le_one_iff_abs_le_one _).2 (unit_inner_abs_le_one hy hωv)) (sq_nonneg _) zero_le_one)
        |>.trans_eq (one_mul 1)
  have hbound : ∀ᵐ ω ∂μ, ‖F a b ω - F a' b' ω‖ ≤ 2 * (‖a - a'‖ + ‖b - b'‖) := by
    filter_upwards [hu, hv] with ω hωu hωv
    exact unit_product_abs_sub_le ha ha' hωu hb hb' hωv
  change |(∫ ω, F a b ω ∂μ) - ∫ ω, F a' b' ω ∂μ| ≤ _
  rw [← integral_sub (hint a b ha hb) (hint a' b' ha' hb')]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hbound

/-- The utility bound permits either sign for each direction, independently in the two views. -/
theorem posteriorUtility_abs_sub_le_sign (a a' : EuclideanSpace ℝ ι) (b b' : EuclideanSpace ℝ κ)
    (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) :
    |posteriorUtility μ U V a b - posteriorUtility μ U V a' b'| ≤
      2 * (min ‖a - a'‖ ‖a + a'‖ + min ‖b - b'‖ ‖b + b'‖) := by
  have h := posteriorUtility_abs_sub_le μ U V hU hV hu hv
  by_cases hx : ‖a - a'‖ ≤ ‖a + a'‖
  · rw [min_eq_left hx]
    by_cases hy : ‖b - b'‖ ≤ ‖b + b'‖
    · rw [min_eq_left hy]
      exact h a a' b b' ha ha' hb hb'
    · rw [min_eq_right (le_of_not_ge hy)]
      simpa only [posteriorUtility_neg_right, sub_neg_eq_add] using
        h a a' b (-b') ha ha' hb (by simpa using hb')
  · rw [min_eq_right (le_of_not_ge hx)]
    by_cases hy : ‖b - b'‖ ≤ ‖b + b'‖
    · rw [min_eq_left hy]
      simpa only [posteriorUtility_neg_left, sub_neg_eq_add] using
        h a (-a') b b' ha (by simpa using ha') hb hb'
    · rw [min_eq_right (le_of_not_ge hy)]
      simpa only [posteriorUtility_neg_neg, sub_neg_eq_add] using
        h a (-a') b (-b') ha (by simpa using ha') hb (by simpa using hb')

end Papers.arxiv_2612_50207
