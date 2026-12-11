module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.CycleComparisonAnalysis
public import Papers.arxiv_2607_10119.EntropyPushforward
import Papers.arxiv_2607_10119.EntropyExtension
import Mathlib.Tactic

/-!
# Entropy comparison for a restricted finite law

For a reference law and an event, the law on the event retains at least the
weighted entropy of observation marginals described in equation (22).
-/

namespace Papers.arxiv_2607_10119

public section

open InformationTheory
open scoped BigOperators ENNReal

variable {Ω A : Type*} [Fintype Ω]

private theorem fiberSum_mono_of_pointwise (μ : PMF Ω) (obs : Ω → A) (a : A)
    {f g : Ω → ℝ} (hle : ∀ x, f x ≤ g x) : fiberSum μ obs a f ≤ fiberSum μ obs a g := by
  classical
  unfold fiberSum
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg

private theorem eventObsMass_le_obsMass (μ : PMF Ω) (event : Ω → Bool)
    (obs : Ω → A) (a : A) :
    fiberMass μ (fun x ↦ (event x, obs x)) (true, a) ≤ fiberMass μ obs a := by
  classical
  simp only [fiberMass, Finset.sum_filter, Prod.mk.injEq]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : obs x = a <;> by_cases he : event x = true <;>
    simp [hx, he, ENNReal.toReal_nonneg]

/-- Conditional probability of the comparison event for a given observation.
Null fibers carry zero weight. -/
@[expose] noncomputable def cycleComparisonEventProbability (μ : PMF Ω) (event : Ω → Bool)
    (obs : Ω → A) (a : A) : ℝ :=
  if 0 < fiberMass μ obs a then
    fiberMass μ (fun x ↦ (event x, obs x)) (true, a) / fiberMass μ obs a
  else 0

theorem cycleComparisonEventProbability_eq_div (μ : PMF Ω) (event : Ω → Bool)
    (obs : Ω → A) (a : A) :
    cycleComparisonEventProbability μ event obs a =
      fiberMass μ (fun x ↦ (event x, obs x)) (true, a) / fiberMass μ obs a := by
  by_cases ha : 0 < fiberMass μ obs a
  · simp only [cycleComparisonEventProbability, ite_eq_left ha]
  · have hz : fiberMass μ obs a = 0 :=
      le_antisymm (le_of_not_gt ha) (fiberMass_nonneg μ obs a)
    rw [cycleComparisonEventProbability, ite_eq_right ha, hz, div_zero]

theorem cycleComparisonEventProbability_nonneg (μ : PMF Ω) (event : Ω → Bool)
    (obs : Ω → A) (a : A) : 0 ≤ cycleComparisonEventProbability μ event obs a := by
  rw [cycleComparisonEventProbability_eq_div]
  exact div_nonneg (fiberMass_nonneg μ _ _) (fiberMass_nonneg μ _ _)

theorem cycleComparisonEventProbability_le_one (μ : PMF Ω) (event : Ω → Bool)
    (obs : Ω → A) (a : A) : cycleComparisonEventProbability μ event obs a ≤ 1 := by
  by_cases ha : 0 < fiberMass μ obs a
  · rw [cycleComparisonEventProbability_eq_div, div_le_iff₀ ha, one_mul]
    exact eventObsMass_le_obsMass μ event obs a
  · simp only [cycleComparisonEventProbability, ite_eq_right ha, zero_le_one]

private theorem finite_expectation_observation [Fintype A] (μ : PMF Ω) (obs : Ω → A)
    (f : A → ℝ) : expectation μ (fun x ↦ f (obs x)) = ∑ a, fiberMass μ obs a * f a := by
  rw [← expectation_pmf_map μ obs f]
  simp only [expectation, pmf_map_toReal_eq_fiberMass]

private theorem finite_expectation_klFun (μ : PMF Ω) (f : Ω → ℝ) :
    expectation μ (fun x ↦ klFun (f x)) =
      expectation μ (fun x ↦ f x * Real.log (f x)) + 1 - expectation μ f := by
  unfold expectation
  simp only [klFun_apply, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_pmf_toReal]

/-- A test of mean one has entropy equal to the expectation of the KL integrand. -/
theorem entropy_eq_expectation_klFun_of_mean_one (μ : PMF Ω) (f : Ω → ℝ)
    (hmean : expectation μ f = 1) : entropy μ f = expectation μ (fun x ↦ klFun (f x)) := by
  rw [entropy, finite_expectation_klFun, hmean, Real.log_one, mul_zero, sub_zero,
    add_sub_cancel_right]

private theorem fiberSum_conditionalEvent (μ : PMF Ω) (event : Ω → Bool)
    (he : 0 < fiberMass μ event true) (obs : Ω → A) (a : A) (f : Ω → ℝ) :
    fiberSum (conditionalPMF μ event true he) (fun x ↦ obs x.val) a (fun x ↦ f x.val) =
      fiberSum μ (fun x ↦ (event x, obs x)) (true, a) f / fiberMass μ event true := by
  classical
  unfold fiberSum
  simp only [conditionalPMF_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_filter, ← Finset.sum_subtype
    (Finset.univ.filter (fun x ↦ event x = true)) (fun _ ↦ by simp)
    (fun x ↦ if obs x = a then (μ x).toReal * f x else 0)]
  simp only [Finset.sum_filter, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : event x = true <;> simp [h]

private theorem fiberSum_extend_event (μ : PMF Ω) (event : Ω → Bool)
    (obs : Ω → A) (a : A) (f : Ω → ℝ) :
    fiberSum μ obs a (fun x ↦ if event x = true then f x else 1) =
      fiberMass μ obs a +
        fiberSum μ (fun x ↦ (event x, obs x)) (true, a) f -
        fiberMass μ (fun x ↦ (event x, obs x)) (true, a) := by
  classical
  simp only [fiberSum, fiberMass, Finset.sum_filter, Prod.mk.injEq, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases he : event x = true <;> by_cases ho : obs x = a <;> simp [he, ho]

/-- A mean-one extension stays mean one under the reference law. -/
theorem expectation_extend_event_one (μ : PMF Ω) (event : Ω → Bool)
    (he : 0 < fiberMass μ event true) (f : Ω → ℝ)
    (hmean : expectation (conditionalPMF μ event true he) (fun x ↦ f x.val) = 1) :
    expectation μ (fun x ↦ if event x = true then f x else 1) = 1 := by
  classical
  let obs : Ω → Unit := fun _ ↦ ()
  have h := fiberSum_extend_event μ event obs () f
  have hp : fiberMass μ obs () = 1 := by simp [fiberMass, obs, sum_pmf_toReal]
  have hb : fiberMass μ (fun x ↦ (event x, obs x)) (true, ()) = fiberMass μ event true := by
    simp only [fiberMass, Finset.sum_filter, Prod.mk.injEq, obs, and_true]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases he : event x = true <;> simp [he]
  have hs := fiberSum_conditionalEvent μ event he obs () f
  conv_lhs at hs => simp only [fiberSum, obs, Finset.filter_true]
  have hsum : fiberSum μ (fun x ↦ (event x, obs x)) (true, ()) f = fiberMass μ event true :=
    (div_eq_one_iff_eq he.ne').mp (hs.symm.trans hmean)
  rw [hp, hb, hsum, add_sub_cancel_right] at h
  simpa only [fiberSum, obs, Finset.filter_true, expectation] using h

/-- On a positive observation fiber, the reference conditional expectation
of the extended test is its conditional expectation on the event diluted by
the probability of the event. This is equation (19). -/
theorem conditionalMean_extend_event (μ : PMF Ω) (event : Ω → Bool)
    (he : 0 < fiberMass μ event true) (obs : Ω → A) (a : A)
    (ha : 0 < fiberMass μ obs a) (f : Ω → ℝ) :
    fiberSum μ obs a (fun x ↦ if event x = true then f x else 1) / fiberMass μ obs a =
      1 + cycleComparisonEventProbability μ event obs a *
        (fiberSum (conditionalPMF μ event true he) (fun x ↦ obs x.val) a (fun x ↦ f x.val) /
          fiberMass (conditionalPMF μ event true he) (fun x ↦ obs x.val) a - 1) := by
  have hm := fiberMass_conditionalPMF_eq μ event true he obs a
  have hs := fiberSum_conditionalEvent μ event he obs a f
  let b := fiberMass μ (fun x ↦ (event x, obs x)) (true, a)
  rw [fiberSum_extend_event, cycleComparisonEventProbability_eq_div, hm, hs]
  change (fiberMass μ obs a + fiberSum μ (fun x ↦ (event x, obs x)) (true, a) f - b) /
    fiberMass μ obs a = 1 + b / fiberMass μ obs a *
      (fiberSum μ (fun x ↦ (event x, obs x)) (true, a) f / fiberMass μ event true /
        (b / fiberMass μ event true) - 1)
  by_cases hb : b = 0
  · have hz : fiberSum μ (fun x ↦ (event x, obs x)) (true, a) f = 0 := by
      classical
      apply Finset.sum_eq_zero
      intro x hx
      have hμ : (μ x).toReal ≤ b := Finset.single_le_sum
        (fun _ _ ↦ ENNReal.toReal_nonneg) hx
      rw [hb] at hμ
      rw [le_antisymm hμ ENNReal.toReal_nonneg, zero_mul]
    rw [hb, hz]
    simp [ha.ne']
  · field_simp [ha.ne', he.ne', hb]
    ring

/-- The entropy of a diluted marginal from a reference law dominates the
weighted entropy of the marginal on the event, as in equation (22). -/
theorem weighted_observation_entropy_le_reference [Finite A]
    (ν : PMF Ω) (event : Ω → Bool) (he : 0 < fiberMass ν event true)
    (obs : Ω → A) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hmean : expectation (conditionalPMF ν event true he) (fun x ↦ f x.val) = 1) :
    let μ := conditionalPMF ν event true he
    let obs' : {x // event x = true} → A := fun x ↦ obs x.val
    let F := fun x ↦ if event x = true then f x else 1
    fiberMass ν event true * expectation μ (fun x ↦
      cycleComparisonWeight (cycleComparisonEventProbability ν event obs (obs' x)) *
        klFun (conditionalExpectation μ obs' (fun y ↦ f y.val) x)) ≤
      entropy ν (conditionalExpectation ν obs F) := by
  let _ := Fintype.ofFinite A
  let μ := conditionalPMF ν event true he
  let obs' : {x // event x = true} → A := fun x ↦ obs x.val
  let F := fun x ↦ if event x = true then f x else 1
  let w := cycleComparisonEventProbability ν event obs
  let m := fun a ↦ fiberSum μ obs' a (fun x ↦ f x.val) / fiberMass μ obs' a
  let M := fun a ↦ fiberSum ν obs a F / fiberMass ν obs a
  change fiberMass ν event true * expectation μ (fun x ↦
    cycleComparisonWeight (w (obs' x)) *
      klFun (conditionalExpectation μ obs' (fun y ↦ f y.val) x)) ≤
    entropy ν (conditionalExpectation ν obs F)
  have hF : expectation ν (conditionalExpectation ν obs F) = 1 := by
    rw [expectation_conditionalExpectation]
    exact expectation_extend_event_one ν event he f hmean
  simp only [entropy_eq_expectation_klFun_of_mean_one ν _ hF,
    conditionalExpectation_eq_div]
  change fiberMass ν event true *
    expectation μ (fun x ↦ cycleComparisonWeight (w (obs' x)) * klFun (m (obs' x))) ≤
      expectation ν (fun x ↦ klFun (M (obs x)))
  rw [finite_expectation_observation μ obs' (fun a ↦ cycleComparisonWeight (w a) * klFun (m a)),
    finite_expectation_observation ν obs (fun a ↦ klFun (M a)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let p := fiberMass ν obs a
  let b := fiberMass ν (fun x ↦ (event x, obs x)) (true, a)
  have hmass : fiberMass ν event true * fiberMass μ obs' a = b := by
    rw [fiberMass_conditionalPMF_eq]
    exact mul_div_cancel₀ _ he.ne'
  by_cases ha : 0 < p
  · have hpw : p * w a = b := by
      rw [show w a = b / p from cycleComparisonEventProbability_eq_div ν event obs a]
      exact mul_div_cancel₀ _ ha.ne'
    have hM : M a = 1 + w a * (m a - 1) :=
      conditionalMean_extend_event ν event he obs a ha f
    have hm : 0 ≤ m a := by
      classical
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x.val))
        (fiberMass_nonneg μ obs' a)
    calc
      _ = p * (klFun (1 - w a) * klFun (m a)) := by
        rw [← mul_assoc, hmass, ← hpw, mul_assoc, ← mul_assoc (w a),
          mul_cycleComparisonWeight]
      _ ≤ _ := by
        rw [show fiberMass ν obs a = p from rfl, hM]
        exact mul_le_mul_of_nonneg_left
          (klFun_dilution (cycleComparisonEventProbability_nonneg ν event obs a)
            (cycleComparisonEventProbability_le_one ν event obs a) hm) ha.le
  · have hpz : p = 0 := le_antisymm (le_of_not_gt ha) (fiberMass_nonneg ν obs a)
    have hbz : b = 0 := le_antisymm
      ((eventObsMass_le_obsMass ν event obs a).trans_eq hpz) (fiberMass_nonneg ν _ _)
    rw [← mul_assoc, hmass, hbz, show fiberMass ν obs a = p from rfl, hpz, zero_mul, zero_mul]

end

end Papers.arxiv_2607_10119
