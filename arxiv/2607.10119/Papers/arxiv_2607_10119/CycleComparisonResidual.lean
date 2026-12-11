module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonMeasure
import Mathlib.Tactic

/-!
# Residual entropy in the pinned-cycle comparison

The residual accounting underlying equation (27) and the sharper bound
when the revealed color class is empty.
-/

namespace Papers.arxiv_2607_10119

public section

open InformationTheory
open scoped BigOperators ENNReal

variable {Ω A C : Type*} [Fintype Ω] [Fintype C]

private theorem expectation_add_cycle (μ : PMF Ω) (f g : Ω → ℝ) :
    expectation μ (fun x ↦ f x + g x) = expectation μ f + expectation μ g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

private theorem expectation_mul_cycle (μ : PMF Ω) (r : ℝ) (f : Ω → ℝ) :
    expectation μ (fun x ↦ r * f x) = r * expectation μ f := by
  simp only [expectation, Finset.mul_sum, mul_left_comm]

private theorem expectation_univ_sum {D : Type*} [Fintype D]
    (μ : PMF Ω) (f : D → Ω → ℝ) :
    (∑ d, expectation μ (f d)) = expectation μ (fun x ↦ ∑ d, f d x) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

private theorem expectation_const_cycle (μ : PMF Ω) (r : ℝ) :
    expectation μ (fun _ ↦ r) = r := by
  rw [expectation, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

private theorem conditionalExpectation_weighted_cycle
    (μ : PMF Ω) (obs : Ω → A) (w : A → ℝ) (f : Ω → ℝ) (x : Ω) :
    conditionalExpectation μ obs (fun y ↦ w (obs y) * f y) x =
      w (obs x) * conditionalExpectation μ obs f x := by
  classical
  simp only [conditionalExpectation_eq_div, fiberSum]
  rw [Finset.sum_congr rfl (fun y hy ↦ show (μ y).toReal * (w (obs y) * f y) =
      w (obs x) * ((μ y).toReal * f y) by
    rw [(Finset.mem_filter.mp hy).2, mul_left_comm]), ← Finset.mul_sum, mul_div_assoc]

private theorem expectation_weighted_conditionalExpectation_cycle
    (μ : PMF Ω) (obs : Ω → A) (w : A → ℝ) (f : Ω → ℝ) :
    expectation μ (fun x ↦ w (obs x) * conditionalExpectation μ obs f x) =
      expectation μ (fun x ↦ w (obs x) * f x) := by
  simp_rw [← conditionalExpectation_weighted_cycle]
  exact expectation_conditionalExpectation μ obs _

private theorem conditionalEntropy_klFun
    (μ : PMF Ω) (obs : Ω → A) (f : Ω → ℝ) {x : Ω} (hx : 0 < (μ x).toReal) :
    conditionalEntropy μ obs f x + klFun (conditionalExpectation μ obs f x) =
      conditionalExpectation μ obs (fun y ↦ klFun (f y)) x := by
  classical
  have ha := fiberMass_pos μ obs hx
  rw [conditionalEntropy_eq_entropy μ obs ha, conditionalExpectation_eq_expectation μ obs ha,
    conditionalExpectation_eq_expectation μ obs ha]
  simp only [entropy, klFun_apply]
  rw [expectation_sub, expectation_add_cycle, expectation_const_cycle]
  ring

private theorem conditionalExpectation_nonneg_cycle
    (μ : PMF Ω) (obs : Ω → A) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    0 ≤ conditionalExpectation μ obs f x :=
  div_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf y))
    (fiberMass_nonneg μ obs (obs x)) |>.trans_eq (conditionalExpectation_eq_div μ obs f x).symm

private theorem conditionalEntropy_nonneg_cycle
    (μ : PMF Ω) (obs : Ω → A) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) {x : Ω}
    (hx : 0 < (μ x).toReal) : 0 ≤ conditionalEntropy μ obs f x := by
  classical
  rw [conditionalEntropy_eq_entropy μ obs (fiberMass_pos μ obs hx)]
  exact entropy_nonneg _ (fun y ↦ hf y.val)

/-- The expected conditional entropy contributed by a specified event of the observation. -/
@[expose] noncomputable def expectedConditionalEntropyWhen
    (μ : PMF Ω) (obs : Ω → A) (event : A → Prop) (f : Ω → ℝ) : ℝ :=
  expectation μ (fun x ↦
    open Classical in if event (obs x) then conditionalEntropy μ obs f x else 0)

theorem expectedConditionalEntropyWhen_partition
    (μ : PMF Ω) (obs : Ω → A) (event : A → Prop) (f : Ω → ℝ) :
    expectedConditionalEntropyWhen μ obs event f +
      expectedConditionalEntropyWhen μ obs (fun a ↦ ¬ event a) f =
        expectedConditionalEntropy μ obs f := by
  classical
  unfold expectedConditionalEntropyWhen expectedConditionalEntropy
  rw [← expectation_add_cycle]
  congr 1
  funext x
  by_cases h : event (obs x) <;> simp [h]

/-- Nonnegative tests contribute nonnegative conditional entropy on every event. -/
theorem expectedConditionalEntropyWhen_nonneg (μ : PMF Ω)
    (hμ : ∀ x, 0 < (μ x).toReal) (obs : Ω → A) (event : A → Prop)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectedConditionalEntropyWhen μ obs event f := by
  classical
  unfold expectedConditionalEntropyWhen expectation
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  by_cases h : event (obs x)
  · simpa only [ite_eq_left h] using conditionalEntropy_nonneg_cycle μ obs f hf (hμ x)
  · simp only [ite_eq_right h, le_rfl]

/-- For a normalized test, the path comparison and the residual-weight estimate
give the refined one-color entropy lower bound of Lemma 4.7. -/
theorem refined_cycle_entropy_of_weighted_comparison (μ : PMF Ω)
    (hμ : ∀ x, 0 < (μ x).toReal) (obs : C → Ω → A) (empty : A)
    (β ψ : C → A → ℝ)
    (hβ : ∀ c x, 0 ≤ β c (obs c x))
    (hβempty : ∀ c, β c empty = 1)
    (hβsum : ∀ x, (∑ c, β c (obs c x)) = (Fintype.card C : ℝ) - 2)
    (hψ : ∀ c x, 1 - ψ c (obs c x) ≤ Real.log 2 * β c (obs c x))
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : expectation μ f = 1)
    (hcomparison : (∑ c, expectation μ (fun x ↦
      ψ c (obs c x) * klFun (conditionalExpectation μ (obs c) f x))) ≤ 2 * entropy μ f) :
    ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
      (∑ c, expectedConditionalEntropyWhen μ (obs c) (· ≠ empty) f) +
        (1 - Real.log 2) * ∑ c, expectedConditionalEntropyWhen μ (obs c) (· = empty) f := by
  classical
  let logTwo := Real.log 2
  let M := fun c ↦ conditionalExpectation μ (obs c) f
  let P := fun c x ↦ klFun (M c x)
  let E := fun c ↦ conditionalEntropy μ (obs c) f
  let Q := fun c ↦ conditionalExpectation μ (obs c) (fun x ↦ klFun (f x))
  let Z := fun c x ↦ if obs c x = empty then E c x else 0
  let Pe := fun c x ↦ ψ c (obs c x) * P c x
  have hP (c : C) (x : Ω) : 0 ≤ P c x :=
    klFun_nonneg (conditionalExpectation_nonneg_cycle μ (obs c) f hf x)
  have hE (c : C) (x : Ω) : 0 ≤ E c x :=
    conditionalEntropy_nonneg_cycle μ (obs c) f hf (hμ x)
  have hQ (c : C) (x : Ω) : E c x + P c x = Q c x :=
    conditionalEntropy_klFun μ (obs c) f (hμ x)
  have hlogTwo : 0 ≤ logTwo := Real.log_nonneg (by norm_num)
  have hp (c : C) (x : Ω) :
      P c x + logTwo * Z c x ≤ Pe c x + logTwo * β c (obs c x) * Q c x := by
    have hp := mul_le_mul_of_nonneg_right (hψ c x) (hP c x)
    change (1 - ψ c (obs c x)) * P c x ≤ logTwo * β c (obs c x) * P c x at hp
    by_cases hz : obs c x = empty
    · simp only [Z, ite_eq_left hz, ← hQ, Pe]
      rw [hz, hβempty, mul_one] at hp
      rw [hz, hβempty, mul_one]
      linarith
    · simp only [Z, ite_eq_right hz, mul_zero, add_zero, Pe]
      have hle := mul_le_mul_of_nonneg_left (show P c x ≤ Q c x by linarith [hQ c x, hE c x])
        (mul_nonneg hlogTwo (hβ c x))
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) fun c _ ↦
    (show expectation μ (fun x ↦ P c x + logTwo * Z c x) ≤
      expectation μ (fun x ↦ Pe c x + logTwo * β c (obs c x) * Q c x) from
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hp c x) ENNReal.toReal_nonneg)
  simp only [expectation_add_cycle, expectation_mul_cycle, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  have hqsum :
      (∑ c, expectation μ (fun x ↦ logTwo * β c (obs c x) * Q c x)) =
        logTwo * ((Fintype.card C : ℝ) - 2) * entropy μ f := by
    simp only [mul_assoc, Q, expectation_mul_cycle,
      expectation_weighted_conditionalExpectation_cycle, ← Finset.mul_sum]
    rw [expectation_univ_sum]
    simp only [← Finset.sum_mul, hβsum, expectation_mul_cycle,
      ← entropy_eq_expectation_klFun_of_mean_one μ f hmean]
  rw [hqsum] at hsum
  have htotal (c : C) :
      expectation μ (E c) + expectation μ (P c) = entropy μ f := by
    have hm : expectation μ (M c) = 1 :=
      (expectation_conditionalExpectation μ (obs c) f).trans hmean
    rw [show expectation μ (E c) = expectedConditionalEntropy μ (obs c) f from rfl,
      show expectation μ (P c) = entropy μ (M c) from
        (entropy_eq_expectation_klFun_of_mean_one μ (M c) hm).symm]
    linarith [law_total_entropy μ (obs c) f]
  have htotalSum : (∑ c, expectation μ (E c)) + (∑ c, expectation μ (P c)) =
      (Fintype.card C : ℝ) * entropy μ f := by
    simp only [← Finset.sum_add_distrib, htotal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpart (c : C) :
      expectedConditionalEntropyWhen μ (obs c) (· = empty) f +
        expectedConditionalEntropyWhen μ (obs c) (· ≠ empty) f = expectation μ (E c) :=
    expectedConditionalEntropyWhen_partition μ (obs c) (· = empty) f
  have hpartSum :
      (∑ c, expectation μ (Z c)) +
        (∑ c, expectedConditionalEntropyWhen μ (obs c) (· ≠ empty) f) =
          ∑ c, expectation μ (E c) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ ↦ hpart c)
  have hcomp : (∑ c, expectation μ (Pe c)) ≤ 2 * entropy μ f := hcomparison
  change _ ≤ (∑ c, expectedConditionalEntropyWhen μ (obs c) (· ≠ empty) f) +
    (1 - logTwo) * ∑ c, expectation μ (Z c)
  change ((Fintype.card C : ℝ) - 2) * (1 - logTwo) * entropy μ f ≤ _
  nlinarith only [hsum, hcomp, hpartSum, htotalSum]

private theorem entropy_mul_cycle (μ : PMF Ω) (r : ℝ) (hr : 0 < r) (f : Ω → ℝ) :
    entropy μ (fun x ↦ r * f x) = r * entropy μ f := by
  have h (y : ℝ) : (r * y) * Real.log (r * y) =
      r * (y * Real.log y) + (r * Real.log r) * y := by
    by_cases hy : y = 0
    · simp [hy]
    · rw [Real.log_mul hr.ne' hy]
      ring
  simp only [entropy, expectation_mul_cycle, h, expectation_add_cycle]
  ring

private theorem conditionalEntropy_mul_cycle (μ : PMF Ω) (obs : Ω → A)
    (f : Ω → ℝ) (r : ℝ) (hr : 0 < r) {x : Ω} (hx : 0 < (μ x).toReal) :
    conditionalEntropy μ obs (fun y ↦ r * f y) x = r * conditionalEntropy μ obs f x := by
  classical
  have ha := fiberMass_pos μ obs hx
  rw [conditionalEntropy_eq_entropy μ obs ha, conditionalEntropy_eq_entropy μ obs ha]
  exact entropy_mul_cycle _ r hr _

private theorem expectedConditionalEntropyWhen_mul_cycle (μ : PMF Ω)
    (hμ : ∀ x, 0 < (μ x).toReal) (obs : Ω → A) (event : A → Prop)
    (f : Ω → ℝ) (r : ℝ) (hr : 0 < r) :
    expectedConditionalEntropyWhen μ obs event (fun x ↦ r * f x) =
      r * expectedConditionalEntropyWhen μ obs event f := by
  classical
  rw [expectedConditionalEntropyWhen, expectedConditionalEntropyWhen, ← expectation_mul_cycle]
  congr 1
  funext x
  by_cases h : event (obs x) <;>
    simp [h, conditionalEntropy_mul_cycle μ obs f r hr (hμ x)]

/-- A refined comparison for all tests of mean one extends to every
nonnegative test by homogeneity of entropy. -/
theorem refined_cycle_entropy_of_mean_one (μ : PMF Ω) (hμ : ∀ x, 0 < (μ x).toReal)
    (obs : C → Ω → A) (empty : A)
    (hbound : ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → expectation μ f = 1 →
      ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
        (∑ c, expectedConditionalEntropyWhen μ (obs c) (· ≠ empty) f) +
          (1 - Real.log 2) * ∑ c, expectedConditionalEntropyWhen μ (obs c) (· = empty) f)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ((Fintype.card C : ℝ) - 2) * (1 - Real.log 2) * entropy μ f ≤
      (∑ c, expectedConditionalEntropyWhen μ (obs c) (· ≠ empty) f) +
        (1 - Real.log 2) * ∑ c, expectedConditionalEntropyWhen μ (obs c) (· = empty) f := by
  classical
  have hm : 0 ≤ expectation μ f :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)
  rcases hm.eq_or_lt with hzero | hpos
  · have hfzero (x : Ω) : f x = 0 := by
      have hle : (μ x).toReal * f x ≤ expectation μ f :=
        Finset.single_le_sum (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf y))
          (Finset.mem_univ x)
      rw [← hzero] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right hle (hμ x)) (hf x)
    rw [show f = fun _ ↦ 0 from funext hfzero]
    simp [entropy, expectedConditionalEntropyWhen, conditionalEntropy,
      conditionalExpectation_eq_div, fiberSum, expectation]
  · let r := (expectation μ f)⁻¹
    have hr : 0 < r := inv_pos.mpr hpos
    have hnormalize : expectation μ (fun x ↦ r * f x) = 1 := by
      rw [expectation_mul_cycle]
      exact inv_mul_cancel₀ hpos.ne'
    have h := hbound (fun x ↦ r * f x) (fun x ↦ mul_nonneg hr.le (hf x)) hnormalize
    simp only [entropy_mul_cycle μ r hr, expectedConditionalEntropyWhen_mul_cycle μ hμ _ _ _ r hr,
      ← Finset.mul_sum] at h
    apply (mul_le_mul_iff_right₀ hr).mp
    convert h using 1 <;> ring

end

end Papers.arxiv_2607_10119
