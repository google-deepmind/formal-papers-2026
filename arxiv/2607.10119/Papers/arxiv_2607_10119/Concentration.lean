module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_10119.Entropy
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishing statistics for total variation

We give the second-moment bound behind Lemma 5.1 of arXiv:2607.10119v1,
and the finite-space Chebyshev and event estimates used in Section 5.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

variable {Ω : Type*} [Fintype Ω]

/-- Variance of a real statistic under a finite probability distribution. -/
@[expose] noncomputable def variance (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expectation μ (fun x ↦ f x ^ 2) - expectation μ f ^ 2

/-- Total variation distance between finite probability distributions. -/
noncomputable abbrev totalVariation (μ ν : PMF Ω) : ℝ :=
  dist μ ν

theorem totalVariation_eq_sum (μ ν : PMF Ω) :
    totalVariation μ ν = (∑ x, |(μ x).toReal - (ν x).toReal|) / 2 :=
  Cslib.Probability.PMF.dist_eq μ ν

/-- The probability of a finite event. -/
noncomputable def eventProbability (μ : PMF Ω) (s : Finset Ω) : ℝ :=
  ∑ x ∈ s, (μ x).toReal

omit [Fintype Ω] in
private theorem abs_pmf_sub_le_add (μ ν : PMF Ω) (x : Ω) :
    |(μ x).toReal - (ν x).toReal| ≤ (μ x).toReal + (ν x).toReal := by
  have hμ := ENNReal.toReal_nonneg (a := μ x)
  have hν := ENNReal.toReal_nonneg (a := ν x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem totalVariation_nonneg (μ ν : PMF Ω) : 0 ≤ totalVariation μ ν :=
  dist_nonneg

theorem totalVariation_le_one (μ ν : PMF Ω) : totalVariation μ ν ≤ 1 :=
  Cslib.Probability.PMF.dist_le_one μ ν

private theorem centered_second_moment (μ : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    (∑ x, (μ x).toReal * (f x - c) ^ 2) = variance μ f + (expectation μ f - c) ^ 2 := by
  calc
    _ = ∑ x, ((μ x).toReal * f x ^ 2 - (2 * c) * ((μ x).toReal * f x) +
        c ^ 2 * (μ x).toReal) := Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_pmf_toReal, mul_one, variance, expectation]
      ring

private theorem variance_eq_centered (μ : PMF Ω) (f : Ω → ℝ) :
    variance μ f = ∑ x, (μ x).toReal * (f x - expectation μ f) ^ 2 := by
  have h := centered_second_moment μ f (expectation μ f)
  simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using h.symm

theorem variance_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ variance μ f := by
  rw [variance_eq_centered]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- The law of total variance for an observed statistic on a finite probability space. -/
theorem law_total_variance {A : Type*} (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) :
    variance μ f =
      expectation μ (fun x ↦ conditionalExpectation μ observe (fun y ↦ f y ^ 2) x -
        conditionalExpectation μ observe f x ^ 2) +
      variance μ (conditionalExpectation μ observe f) := by
  rw [variance, variance, expectation_sub, expectation_conditionalExpectation,
    expectation_conditionalExpectation]
  ring

/-- The variance of the average of two statistics is at most the larger of their variances. -/
theorem variance_average_le_max (μ : PMF Ω) (f g : Ω → ℝ) :
    variance μ (fun x ↦ (f x + g x) / 2) ≤ max (variance μ f) (variance μ g) := by
  have hmean : expectation μ (fun x ↦ (f x + g x) / 2) =
      (expectation μ f + expectation μ g) / 2 := by
    simp only [expectation, ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
  calc
    _ ≤ (variance μ f + variance μ g) / 2 := by
      simp only [variance_eq_centered, hmean, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_add, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      nlinarith [sq_nonneg (f x - expectation μ f - (g x - expectation μ g))]
    _ ≤ _ := by linarith [le_max_left (variance μ f) (variance μ g),
      le_max_right (variance μ f) (variance μ g)]

private theorem centered_expectation_difference (μ ν : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    (∑ x, ((μ x).toReal - (ν x).toReal) * (f x - c)) =
      expectation μ f - expectation ν f := by
  calc
    _ = ∑ x, ((μ x).toReal * f x - (ν x).toReal * f x -
        c * ((μ x).toReal - (ν x).toReal)) := Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pmf_toReal, sub_self,
        mul_zero, sub_zero, expectation]

/-- The squared mean gap is controlled by the sum of the variances and total variation. -/
theorem sq_expectation_diff_le_totalVariation (μ ν : PMF Ω) (f : Ω → ℝ) :
    (expectation μ f - expectation ν f) ^ 2 ≤ totalVariation μ ν *
      (2 * (variance μ f + variance ν f) + (expectation μ f - expectation ν f) ^ 2) := by
  let c := (expectation μ f + expectation ν f) / 2
  let d : Ω → ℝ := fun x ↦ (μ x).toReal - (ν x).toReal
  let w : Ω → ℝ := fun x ↦ (μ x).toReal + (ν x).toReal
  have hpoint (x : Ω) : (d x * (f x - c)) ^ 2 ≤ w x * (f x - c) ^ 2 * |d x| := by
    have h := mul_le_mul_of_nonneg_right (abs_pmf_sub_le_add μ ν x) (abs_nonneg (d x))
    change |d x| * |d x| ≤ w x * |d x| at h
    have h' : d x ^ 2 ≤ w x * |d x| := by simpa only [← pow_two, sq_abs] using h
    calc
      _ = d x ^ 2 * (f x - c) ^ 2 := mul_pow _ _ _
      _ ≤ (w x * |d x|) * (f x - c) ^ 2 :=
        mul_le_mul_of_nonneg_right h' (sq_nonneg _)
      _ = _ := by ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun x ↦ w x * (f x - c) ^ 2) (g := fun x ↦ |d x|)
    (r := fun x ↦ d x * (f x - c))
    (fun x _ ↦ mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (sq_nonneg (f x - c))) (fun x _ ↦ abs_nonneg (d x)) (fun x _ ↦ hpoint x)
  change (∑ x, ((μ x).toReal - (ν x).toReal) * (f x - c)) ^ 2 ≤
    (∑ x, ((μ x).toReal + (ν x).toReal) * (f x - c) ^ 2) *
      (∑ x, |(μ x).toReal - (ν x).toReal|) at hcs
  rw [centered_expectation_difference] at hcs
  simp only [add_mul, Finset.sum_add_distrib, centered_second_moment] at hcs
  calc
    _ ≤ _ := hcs
    _ = _ := by rw [totalVariation_eq_sum]; dsimp [c]; ring

/-- Lemma 5.1 for a nonnegative threshold, with the zero-moment degeneracy excluded when
the threshold is positive. The hypothesis also allows zero variance with distinct means. -/
theorem totalVariation_lower_bound (μ ν : PMF Ω) (f : Ω → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hnondegenerate : r = 0 ∨
      0 < variance μ f + variance ν f + (expectation μ f - expectation ν f) ^ 2)
    (hgap : r * Real.sqrt ((variance μ f + variance ν f) / 2) ≤
      |expectation μ f - expectation ν f|) :
    1 - 4 / (4 + r ^ 2) ≤ totalVariation μ ν := by
  obtain rfl | hnd := hnondegenerate
  · simp
  let d := expectation μ f - expectation ν f
  let s := (variance μ f + variance ν f) / 2
  let t := totalVariation μ ν
  have hs : 0 ≤ s := div_nonneg (add_nonneg (variance_nonneg μ f) (variance_nonneg ν f))
    (by norm_num)
  have ht : t ≤ 1 := totalVariation_le_one μ ν
  have hcs : d ^ 2 ≤ t * (4 * s + d ^ 2) := by
    convert sq_expectation_diff_le_totalVariation μ ν f using 1
    dsimp [s, t, d]
    ring
  change 0 < variance μ f + variance ν f + d ^ 2 at hnd
  have hgap_sq : r ^ 2 * s ≤ d ^ 2 := by
    change r * Real.sqrt s ≤ |d| at hgap
    have h := pow_le_pow_left₀ (mul_nonneg hr (Real.sqrt_nonneg s)) hgap 2
    simpa only [mul_pow, Real.sq_sqrt hs, sq_abs] using h
  rcases hs.eq_or_lt with hz | hp
  · have hd : 0 < d ^ 2 := by dsimp [s] at hz; linarith
    rw [← hz, mul_zero, zero_add] at hcs
    have he : 1 ≤ t := by
      apply le_of_mul_le_mul_right _ hd
      simpa only [one_mul] using hcs
    exact le_trans (sub_le_self _ (div_nonneg (by norm_num) (by positivity))) he
  · have hmul : (r ^ 2 * s) * (1 - t) ≤ d ^ 2 * (1 - t) :=
      mul_le_mul_of_nonneg_right hgap_sq (sub_nonneg.mpr ht)
    have hineq : (r ^ 2 * (1 - t)) * s ≤ (4 * t) * s := by linarith
    have hcancel : r ^ 2 * (1 - t) ≤ 4 * t := le_of_mul_le_mul_right hineq hp
    have hdiv : 1 - t ≤ 4 / (4 + r ^ 2) :=
      (le_div_iff₀ (by positivity : 0 < 4 + r ^ 2)).mpr (by linarith)
    linarith

/-- The unguarded statement of Lemma 5.1 fails even for a nonempty sample space and
a positive threshold. Two identical point masses give a zero mean gap and zero variance. -/
theorem totalVariation_lower_bound_degenerate_counterexample :
    ∃ (μ ν : PMF Bool) (f : Bool → ℝ) (r : ℝ), 0 < r ∧
      r * Real.sqrt ((variance μ f + variance ν f) / 2) ≤
        |expectation μ f - expectation ν f| ∧
      totalVariation μ ν < 1 - 4 / (4 + r ^ 2) := by
  refine ⟨PMF.pure false, PMF.pure false, fun x ↦ if x then 1 else 0, 1, ?_⟩
  norm_num [variance, expectation, totalVariation_eq_sum, PMF.pure_apply, apply_ite ENNReal.toReal,
    ite_mul]

/-- Lemma 5.1 also needs a nonnegative threshold. Two identical fair Bernoulli laws
have positive variance for the Boolean indicator but fail the bound at `r = -1`. -/
theorem totalVariation_lower_bound_negative_counterexample :
    ∃ (μ ν : PMF Bool) (f : Bool → ℝ) (r : ℝ), r < 0 ∧
      0 < variance μ f + variance ν f ∧
      r * Real.sqrt ((variance μ f + variance ν f) / 2) ≤
        |expectation μ f - expectation ν f| ∧
      totalVariation μ ν < 1 - 4 / (4 + r ^ 2) := by
  let μ := Cslib.Probability.PMF.uniformOfFintype Bool
  let f : Bool → ℝ := fun x ↦ if x then 1 else 0
  have hv : variance μ f = 1 / 4 := by
    norm_num [variance, μ, f, expectation, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.univ_bool]
  refine ⟨μ, μ, f, -1, by norm_num, by norm_num [hv], ?_, ?_⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans (abs_nonneg _)
  · norm_num [totalVariation]

-- A point mass and a fair Bernoulli law give a positive variance, mean gap, and distance.
example : ∃ (μ ν : PMF Bool) (f : Bool → ℝ),
    0 < variance μ f + variance ν f ∧
      Real.sqrt ((variance μ f + variance ν f) / 2) ≤ |expectation μ f - expectation ν f| ∧
      0 < totalVariation μ ν := by
  let μ := PMF.pure false
  let ν := PMF.ofFintype (fun _ : Bool ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    exact_mod_cast (show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by norm_num))
  let f : Bool → ℝ := fun x ↦ if x then 1 else 0
  have hμ : expectation μ f = 0 := by
    norm_num [μ, f, expectation, PMF.pure_apply, Fintype.univ_bool]
  have hν : expectation ν f = 1 / 2 := by
    norm_num [ν, f, expectation, PMF.ofFintype_apply, Fintype.univ_bool]
  have hvμ : variance μ f = 0 := by
    norm_num [variance, hμ, μ, f, expectation, PMF.pure_apply, Fintype.univ_bool]
  have hvν : variance ν f = 1 / 4 := by
    norm_num [variance, hν, ν, f, expectation, PMF.ofFintype_apply, Fintype.univ_bool]
  have htv : 0 < totalVariation μ ν := by
    norm_num [totalVariation_eq_sum, μ, ν, PMF.pure_apply, PMF.ofFintype_apply, Fintype.univ_bool]
  refine ⟨μ, ν, f, ?_, ?_, htv⟩
  · norm_num [hvμ, hvν]
  · rw [hμ, hν, hvμ, hvν, zero_sub, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_iff.mpr (by norm_num)

/-- The probability gap on a single event is at most the total variation distance. -/
theorem abs_eventProbability_sub_le_totalVariation (μ ν : PMF Ω) (s : Finset Ω) :
    |eventProbability μ s - eventProbability ν s| ≤ totalVariation μ ν := by
  have hm (π : PMF Ω) : (π.toOuterMeasure (s : Set Ω)).toReal = eventProbability π s := by
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun x _ ↦ π.apply_ne_top x)]
    rfl
  simpa only [hm] using Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist μ ν s

/-- Chebyshev's inequality for a statistic on a finite probability space. -/
theorem eventProbability_abs_sub_expectation_ge_le_variance_div
    (μ : PMF Ω) (f : Ω → ℝ) (a : ℝ) (ha : 0 < a) :
    eventProbability μ (Finset.univ.filter fun x ↦ a ≤ |f x - expectation μ f|) ≤
      variance μ f / a ^ 2 := by
  classical
  let c := expectation μ f
  let s := Finset.univ.filter fun x ↦ a ≤ |f x - c|
  have hs : (∑ x ∈ s, (μ x).toReal * a ^ 2) ≤
      ∑ x ∈ s, (μ x).toReal * (f x - c) ^ 2 := by
    apply Finset.sum_le_sum
    intro x hx
    have hle := (Finset.mem_filter.mp hx).2
    have hsq : a ^ 2 ≤ (f x - c) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ ha.le hle 2
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  have hu : (∑ x ∈ s, (μ x).toReal * (f x - c) ^ 2) ≤
      ∑ x, (μ x).toReal * (f x - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hv := centered_second_moment μ f c
  rw [show expectation μ f - c = 0 from sub_self _, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero] at hv
  rw [← Finset.sum_mul] at hs
  exact (le_div_iff₀ (pow_pos ha _)).mpr (hs.trans (hu.trans_eq hv))

/-- If the mean is separated from a reference point, Chebyshev's inequality lower bounds
the probability of observing half that separation. -/
theorem eventProbability_abs_sub_center_ge_lower_of_expectation_gap
    (μ : PMF Ω) (f : Ω → ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hgap : δ ≤ |expectation μ f - c|) :
    1 - variance μ f / (δ / 2) ^ 2 ≤
      eventProbability μ (Finset.univ.filter fun x ↦ δ / 2 ≤ |f x - c|) := by
  classical
  let a := δ / 2
  let s := Finset.univ.filter fun x ↦ a ≤ |f x - c|
  let t := Finset.univ.filter fun x ↦ a ≤ |f x - expectation μ f|
  have hst : Finset.univ \ s ⊆ t := by
    intro x hx
    have hnear : |f x - c| < a := by
      apply lt_of_not_ge
      intro hge
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    have htriangle : |expectation μ f - c| ≤ |f x - expectation μ f| + |f x - c| := by
      rw [show expectation μ f - c = (expectation μ f - f x) + (f x - c) by ring]
      rw [abs_sub_comm (f x) (expectation μ f)]
      exact abs_add_le _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a] at hnear ⊢; linarith⟩
  have hcomplement : eventProbability μ (Finset.univ \ s) + eventProbability μ s = 1 := by
    simp only [eventProbability, Finset.sum_sdiff (Finset.subset_univ s), sum_pmf_toReal]
  have hsubset : eventProbability μ (Finset.univ \ s) ≤ eventProbability μ t :=
    Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hcheb : eventProbability μ t ≤ variance μ f / a ^ 2 :=
    eventProbability_abs_sub_expectation_ge_le_variance_div μ f a (half_pos hδ)
  change 1 - variance μ f / a ^ 2 ≤ eventProbability μ s
  linarith

omit [Fintype Ω] in
/-- Averaging a family of finite laws averages its event probabilities. -/
theorem eventProbability_bind {A : Type*} [Fintype A] (history : PMF A)
    (κ : A → PMF Ω) (s : Finset Ω) :
    eventProbability (history.bind κ) s =
      expectation history (fun j ↦ eventProbability (κ j) s) := by
  simp only [eventProbability, Cslib.Probability.PMF.bind_apply_toReal, expectation, Finset.mul_sum]
  exact Finset.sum_comm

/-- The distinguishing event of (45)–(47) gives a total variation lower bound for a
mixture of laws with separated conditional means and a common variance bound. -/
theorem totalVariation_lower_bound_of_conditional_gaps {A : Type*} [Finite A]
    (history : PMF A) (κ : A → PMF Ω) (ν : PMF Ω) (f : Ω → ℝ) (c δ v : ℝ)
    (hδ : 0 < δ) (hν : expectation ν f = c)
    (hgap : ∀ j, 0 < (history j).toReal → δ ≤ |expectation (κ j) f - c|)
    (hvar : ∀ j, 0 < (history j).toReal → variance (κ j) f ≤ v) :
    1 - (v + variance ν f) / (δ / 2) ^ 2 ≤ totalVariation (history.bind κ) ν := by
  let := Fintype.ofFinite A
  let a := δ / 2
  let s := Finset.univ.filter fun x ↦ a ≤ |f x - c|
  have ha : 0 < a := half_pos hδ
  have hstat : eventProbability ν s ≤ variance ν f / a ^ 2 := by
    simpa only [s, hν] using eventProbability_abs_sub_expectation_ge_le_variance_div ν f a ha
  have hmix : 1 - v / a ^ 2 ≤ eventProbability (history.bind κ) s := by
    rw [eventProbability_bind, expectation]
    calc
      _ = ∑ j, (history j).toReal * (1 - v / a ^ 2) := by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rcases ENNReal.toReal_nonneg (a := history j) |>.eq_or_lt with hzero | hpos
        · simp [← hzero]
        · apply mul_le_mul_of_nonneg_left _ hpos.le
          apply le_trans _ (eventProbability_abs_sub_center_ge_lower_of_expectation_gap
            (κ j) f c δ hδ (hgap j hpos))
          exact sub_le_sub_left (div_le_div_of_nonneg_right (hvar j hpos) (sq_nonneg a)) _
  have htv := abs_eventProbability_sub_le_totalVariation (history.bind κ) ν s
  have hdiff := (le_abs_self (eventProbability (history.bind κ) s - eventProbability ν s)).trans
    htv
  change 1 - (v + variance ν f) / a ^ 2 ≤ _
  rw [add_div]
  linarith

end

end Papers.arxiv_2607_10119
