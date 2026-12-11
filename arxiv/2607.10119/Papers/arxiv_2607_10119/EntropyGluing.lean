module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.EntropyRefinement

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional entropy under gluing

Finite entropy convexity and the conditional independence comparison used in the
one-vertex and cycle attachment arguments of Section 4.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω I : Type*} [Fintype Ω]

/-- A nonnegative function with zero expectation vanishes at every point of positive mass. -/
theorem eq_zero_of_expectation_eq_zero_of_pos (μ : PMF Ω) {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hzero : expectation μ f = 0) {x : Ω}
    (hx : 0 < (μ x).toReal) : f x = 0 := by
  classical
  have hle : (μ x).toReal * f x ≤ expectation μ f :=
    Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf y)) (Finset.mem_univ x)
  rw [hzero] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right (by simpa only [mul_comm] using hle) hx) (hf x)

/-- Expectation commutes with a finite weighted sum of test functions. -/
theorem expectation_weighted_sum [Fintype I] (μ : PMF Ω)
    (w : I → ℝ) (g : I → Ω → ℝ) :
    expectation μ (fun x ↦ ∑ i, w i * g i x) = ∑ i, w i * expectation μ (g i) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

private theorem log_perspective_eq {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    m * (x / m * Real.log (x / m)) = x * (Real.log x - Real.log m) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  rw [Real.log_div h.ne' hm.ne']
  field_simp

private theorem entropy_eq_log_ratio (μ : PMF Ω) (f : Ω → ℝ) :
    entropy μ f =
      expectation μ (fun x ↦ f x * (Real.log (f x) - Real.log (expectation μ f))) := by
  unfold entropy expectation
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]

/-- Functional entropy is sublinear on nonnegative functions. -/
theorem entropy_weighted_sum_le [Fintype I] (μ : PMF Ω)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (g : I → Ω → ℝ) (hg : ∀ i x, 0 ≤ g i x) :
    entropy μ (fun x ↦ ∑ i, w i * g i x) ≤ ∑ i, w i * entropy μ (g i) := by
  classical
  let F (x : Ω) : ℝ := ∑ i, w i * g i x
  let m (i : I) := expectation μ (g i)
  let M := expectation μ F
  have hF (x : Ω) : 0 ≤ F x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hg i x)
  have hm (i : I) : 0 ≤ m i := Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hg i x)
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hF x)
  rcases hM.eq_or_lt with hz | hM
  · have hzero : entropy μ F = 0 := by
      rw [entropy_eq_log_ratio]
      unfold expectation
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      change (μ x).toReal * (F x * (Real.log (F x) - Real.log M)) = 0
      rcases (show 0 ≤ (μ x).toReal from ENNReal.toReal_nonneg).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [eq_zero_of_expectation_eq_zero_of_pos μ hF hz.symm h, zero_mul, mul_zero]
    change entropy μ F ≤ _
    rw [hzero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (entropy_nonneg μ (hg i))
  let weight (i : I) := w i * m i / M
  let r (i : I) (x : Ω) := g i x / m i
  have hweight (i : I) : 0 ≤ weight i := div_nonneg (mul_nonneg (hw i) (hm i)) hM.le
  have hweightsum : ∑ i, weight i = 1 := by
    dsimp only [weight]
    rw [← Finset.sum_div, ← expectation_weighted_sum μ w g, div_self hM.ne']
  have hr (i : I) (x : Ω) : 0 ≤ r i x := div_nonneg (hg i x) (hm i)
  have hmzero (i : I) (hi : m i = 0) (x : Ω) (hx : 0 < (μ x).toReal) : g i x = 0 :=
    eq_zero_of_expectation_eq_zero_of_pos μ (hg i) hi hx
  have hrsum (x : Ω) (hx : 0 < (μ x).toReal) : (∑ i, weight i * r i x) = F x / M := by
    dsimp only [F]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hm i).eq_or_lt with h | h
    · simp [weight, r, ← h, hmzero i h.symm x hx]
    · dsimp only [weight, r]
      field_simp
  have hpoint (x : Ω) (hx : 0 < (μ x).toReal) :
      F x * (Real.log (F x) - Real.log M) ≤
        ∑ i, w i * (g i x * (Real.log (g i x) - Real.log (m i))) := by
    have hJ := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := weight)
      (p := fun i ↦ r i x) (fun i _ ↦ hweight i) hweightsum (fun i _ ↦ hr i x)
    simp only [smul_eq_mul] at hJ
    rw [hrsum x hx] at hJ
    have h := mul_le_mul_of_nonneg_left hJ hM.le
    rw [log_perspective_eq (hF x) hM, Finset.mul_sum] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rcases (hm i).eq_or_lt with hz | hp
    · simp [weight, r, ← hz, hmzero i hz.symm x hx]
    · change M * (w i * m i / M * (r i x * Real.log (r i x))) = _
      rw [show M * (w i * m i / M * (r i x * Real.log (r i x))) =
        w i * (m i * (r i x * Real.log (r i x))) by field_simp]
      rw [show m i * (r i x * Real.log (r i x)) =
        g i x * (Real.log (g i x) - Real.log (m i)) from log_perspective_eq (hg i x) hp]
  change entropy μ F ≤ _
  simp_rw [entropy_eq_log_ratio]
  rw [← expectation_weighted_sum]
  apply Finset.sum_le_sum
  intro x _
  rcases (show 0 ≤ (μ x).toReal from ENNReal.toReal_nonneg).eq_or_lt with h | h
  · simp only [← h, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hpoint x h) h.le

end

end Papers.arxiv_2607_10119
