module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2607_10119.Entropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp

/-!
# Entropy and the heat-bath Dirichlet form

The conditional entropy estimate for heat-bath updates and the modified log-Sobolev
bound used in Theorem 1.3.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω A I : Type*} [Fintype Ω]

private theorem expectation_mono (μ : PMF Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation μ f ≤ expectation μ g := by
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

private theorem conditionalExpectation_mul_of_fiber_constant (μ : PMF Ω) (observe : Ω → A)
    (f g : Ω → ℝ) (x : Ω) (hg : ∀ y, observe y = observe x → g y = g x) :
    conditionalExpectation μ observe (fun y ↦ f y * g y) x =
      conditionalExpectation μ observe f x * g x := by
  classical
  simp only [conditionalExpectation_eq_div, fiberSum]
  rw [Finset.sum_congr rfl (fun y hy ↦
    show (μ y).toReal * (f y * g y) = (μ y).toReal * f y * g x by
      rw [hg y (Finset.mem_filter.mp hy).2, mul_assoc])]
  rw [← Finset.sum_mul, mul_div_right_comm]

/-- The averaging operator for a statistic is a self-adjoint projection in the stationary law. -/
theorem expectation_mul_conditionalExpectation (μ : PMF Ω) (observe : Ω → A) (f g : Ω → ℝ) :
    expectation μ (fun x ↦ f x * conditionalExpectation μ observe g x) =
      expectation μ (fun x ↦
        conditionalExpectation μ observe f x * conditionalExpectation μ observe g x) := by
  let p := fun x ↦ f x * conditionalExpectation μ observe g x
  calc
    expectation μ p = expectation μ (conditionalExpectation μ observe p) :=
      (expectation_conditionalExpectation μ observe p).symm
    _ = _ := by
      congr 1
      funext x
      exact conditionalExpectation_mul_of_fiber_constant μ observe f
        (conditionalExpectation μ observe g) x
        (fun y hy ↦ by simp only [conditionalExpectation_eq_div, hy])

private theorem conditionalExpectation_nonneg (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    0 ≤ conditionalExpectation μ observe f x := by
  classical
  rw [conditionalExpectation_eq_div]
  exact div_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf y))
    (fiberMass_nonneg μ observe (observe x))

private theorem conditionalExpectation_log_le (μ : PMF Ω) (observe : Ω → A) (f : Ω → ℝ)
    (hf : ∀ x, 0 < f x) {x : Ω} (ha : 0 < fiberMass μ observe (observe x)) :
    conditionalExpectation μ observe (fun y ↦ Real.log (f y)) x ≤
      Real.log (conditionalExpectation μ observe f x) := by
  classical
  rw [conditionalExpectation_eq_expectation μ observe ha, conditionalExpectation_eq_expectation μ
    observe ha]
  let ν := conditionalPMF μ observe (observe x) ha
  simpa only [expectation, smul_eq_mul] using
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := fun y ↦ (ν y).toReal) (p := fun y ↦ f y.val)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal ν) (fun y _ ↦ hf y.val)

/-- Expected conditional entropy is bounded by the Dirichlet form of the heat-bath step.
The test function is positive, as required for the logarithm in the Dirichlet form. -/
theorem expectedConditionalEntropy_le_heatBathDirichlet (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) (hf : ∀ x, 0 < f x) :
    expectedConditionalEntropy μ observe f ≤ expectation μ (fun x ↦
      f x * (Real.log (f x) - conditionalExpectation μ observe (fun y ↦ Real.log (f y)) x)) := by
  let m := conditionalExpectation μ observe f
  let g := fun x ↦ Real.log (f x)
  let l := conditionalExpectation μ observe g
  have hle (x : Ω) : m x * l x ≤ m x * Real.log (m x) := by
    by_cases ha : 0 < fiberMass μ observe (observe x)
    · exact mul_le_mul_of_nonneg_left (conditionalExpectation_log_le μ observe f hf ha)
        (conditionalExpectation_nonneg μ observe f (fun y ↦ (hf y).le) x)
    · have hz : fiberMass μ observe (observe x) = 0 :=
        le_antisymm (le_of_not_gt ha) (fiberMass_nonneg μ observe (observe x))
      simp [m, conditionalExpectation_eq_div, hz]
  calc
    expectedConditionalEntropy μ observe f =
        expectation μ (fun x ↦ f x * g x) - expectation μ (fun x ↦ m x * Real.log (m x)) := by
      change expectation μ (fun x ↦
        conditionalExpectation μ observe (fun y ↦ f y * g y) x - m x * Real.log (m x)) = _
      rw [expectation_sub, expectation_conditionalExpectation]
    _ ≤ expectation μ (fun x ↦ f x * g x) - expectation μ (fun x ↦ m x * l x) :=
      sub_le_sub_left (expectation_mono μ hle) _
    _ = _ := by
      rw [← expectation_mul_conditionalExpectation μ observe f g]
      simp only [mul_sub, expectation_sub, g]

variable [Fintype I]

/-- The Markov operator obtained by a uniform choice of a heat-bath observation. -/
@[expose] noncomputable def heatBathAverage [Nonempty I] (μ : PMF Ω) (observe : I → Ω → A)
    (f : Ω → ℝ) (x : Ω) : ℝ :=
  expectation (Cslib.Probability.PMF.uniformOfFintype I)
    (fun i ↦ conditionalExpectation μ (observe i) f x)

variable [Nonempty I]

/-- Uniform sampling evaluates to the arithmetic average over the observations. -/
theorem heatBathAverage_eq (μ : PMF Ω) (observe : I → Ω → A) (f : Ω → ℝ) (x : Ω) :
    heatBathAverage μ observe f x =
      (∑ i, conditionalExpectation μ (observe i) f x) / (Fintype.card I : ℝ) := by
  simp only [heatBathAverage, expectation, Cslib.Probability.PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]

private theorem sum_dirichlet_eq (μ : PMF Ω) (observe : I → Ω → A) (f g : Ω → ℝ) :
    (∑ i, expectation μ (fun x ↦ f x * (g x - conditionalExpectation μ (observe i) g x))) =
      (Fintype.card I : ℝ) *
        expectation μ (fun x ↦ f x * (g x - heatBathAverage μ observe g x)) := by
  unfold expectation
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [← mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, heatBathAverage_eq]
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Approximate tensorization for uniformly sampled heat-bath updates gives the
corresponding modified log-Sobolev lower bound. -/
theorem heatBath_modifiedLogSobolev (μ : PMF Ω) (observe : I → Ω → A) {C : ℝ}
    (hC : 0 < C)
    (hAT : ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) →
      entropy μ f ≤ C * ∑ i, expectedConditionalEntropy μ (observe i) f)
    (f : Ω → ℝ) (hf : ∀ x, 0 < f x) :
    (C * (Fintype.card I : ℝ))⁻¹ * entropy μ f ≤
      expectation μ (fun x ↦
        f x * (Real.log (f x) - heatBathAverage μ observe (fun y ↦ Real.log (f y)) x)) := by
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hle := hAT f (fun x ↦ (hf x).le)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ ↦ expectedConditionalEntropy_le_heatBathDirichlet μ (observe i) f hf)
  rw [sum_dirichlet_eq] at hsum
  have h := hle.trans (mul_le_mul_of_nonneg_left hsum hC.le)
  rw [← mul_assoc] at h
  rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hC hcard)]
  rwa [mul_comm]

omit [Nonempty I] in
private theorem expectation_average_eq (μ : PMF Ω) (g : I → Ω → ℝ) :
    expectation μ (fun x ↦ (∑ i, g i x) / (Fintype.card I : ℝ)) =
      (∑ i, expectation μ (g i)) / (Fintype.card I : ℝ) := by
  unfold expectation
  simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The uniform average of conditional expectations preserves the stationary mean. -/
theorem expectation_heatBathAverage (μ : PMF Ω) (observe : I → Ω → A) (f : Ω → ℝ) :
    expectation μ (heatBathAverage μ observe f) = expectation μ f := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [show heatBathAverage μ observe f = _ from funext (heatBathAverage_eq μ observe f)]
  rw [expectation_average_eq]
  simp only [expectation_conditionalExpectation, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel_left₀ _ h]

/-- A heat-bath step dissipates at least the average remaining entropy of its observations. -/
theorem heatBath_entropy_drop (μ : PMF Ω) (observe : I → Ω → A)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    entropy μ (heatBathAverage μ observe f) ≤
      entropy μ f - (∑ i, expectedConditionalEntropy μ (observe i) f) / (Fintype.card I : ℝ) :=
  by
    let φ := fun z : ℝ ↦ z * Real.log z
    let g := fun i ↦ conditionalExpectation μ (observe i) f
    let m := expectation μ f
    have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have hw : (∑ _ : I, (Fintype.card I : ℝ)⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    have he (x : Ω) : φ (heatBathAverage μ observe f x) ≤
        (∑ i, φ (g i x)) / (Fintype.card I : ℝ) := by
      simpa only [g, φ, heatBathAverage_eq, smul_eq_mul, ← Finset.mul_sum, ← div_eq_inv_mul,
        ← Finset.sum_div] using
        Real.convexOn_mul_log.map_sum_le
          (t := Finset.univ) (w := fun _ : I ↦ (Fintype.card I : ℝ)⁻¹) (p := fun i ↦ g i x)
          (fun _ _ ↦ (inv_pos.mpr hcard).le) hw
          (fun i _ ↦ conditionalExpectation_nonneg μ (observe i) f hf x)
    have hj := expectation_mono μ he
    rw [expectation_average_eq] at hj
    have hs (i : I) : entropy μ (g i) = entropy μ f - expectedConditionalEntropy μ (observe i) f :=
      eq_sub_of_add_eq (law_total_entropy μ (observe i) f).symm
    calc
      entropy μ (heatBathAverage μ observe f) =
          expectation μ (fun x ↦ φ (heatBathAverage μ observe f x)) - m * Real.log m := by
        rw [entropy, expectation_heatBathAverage]
      _ ≤ (∑ i, expectation μ (fun x ↦ φ (g i x))) / (Fintype.card I : ℝ) - m * Real.log m :=
        sub_le_sub_right hj _
      _ = (∑ i, entropy μ (g i)) / (Fintype.card I : ℝ) := by
        simp only [entropy, φ, g, expectation_conditionalExpectation, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hcard.ne', m]
      _ = _ := by
        simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          sub_div, mul_div_cancel_left₀ _ hcard.ne']

/-- Approximate tensorization gives a one-step entropy contraction for heat-bath updates. -/
theorem heatBath_entropy_contraction (μ : PMF Ω) (observe : I → Ω → A) {C : ℝ}
    (hC : 0 < C)
    (hAT : ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) →
      entropy μ f ≤ C * ∑ i, expectedConditionalEntropy μ (observe i) f)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    entropy μ (heatBathAverage μ observe f) ≤
      (1 - (C * (Fintype.card I : ℝ))⁻¹) * entropy μ f := by
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdiv : entropy μ f / (C * (Fintype.card I : ℝ)) ≤
      (∑ i, expectedConditionalEntropy μ (observe i) f) / (Fintype.card I : ℝ) := by
    rw [← div_div, div_le_div_iff_of_pos_right hcard, div_le_iff₀ hC, mul_comm]
    exact hAT f hf
  calc
    _ ≤ entropy μ f - (∑ i, expectedConditionalEntropy μ (observe i) f) / (Fintype.card I : ℝ) :=
      heatBath_entropy_drop μ observe f hf
    _ ≤ entropy μ f - entropy μ f / (C * (Fintype.card I : ℝ)) := sub_le_sub_left hdiv _
    _ = _ := by rw [sub_mul, one_mul, div_eq_inv_mul]

end

end Papers.arxiv_2607_10119
