module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entropy of finite distributions

Finite conditional expectation along a revealed statistic and the law of total entropy
from §2.3.2.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω A B : Type*} [Fintype Ω]

/-- The expectation of a real-valued function on a finite probability space. -/
@[expose] noncomputable def expectation (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x

/-- The finite real weights of a probability mass function sum to one. -/
theorem sum_pmf_toReal (μ : PMF Ω) : ∑ x, (μ x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ μ.apply_ne_top x)]
  have h : (∑ x, μ x) = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  rw [h, ENNReal.toReal_one]

/-- Expectation commutes with subtraction. -/
theorem expectation_sub (μ : PMF Ω) (f g : Ω → ℝ) :
    expectation μ (fun x ↦ f x - g x) = expectation μ f - expectation μ g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

/-- The entropy functional, with the continuous extension of `x log x` at zero. -/
@[expose] noncomputable def entropy (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expectation μ (fun x ↦ f x * Real.log (f x)) -
    expectation μ f * Real.log (expectation μ f)

/-- Entropy is nonnegative on nonnegative functions. -/
theorem entropy_nonneg (μ : PMF Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ entropy μ f := by
  apply sub_nonneg.mpr
  simpa only [expectation, smul_eq_mul] using
    Real.convexOn_mul_log.map_sum_le
      (t := Finset.univ) (w := fun x ↦ (μ x).toReal) (p := f)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal μ) (fun x _ ↦ hf x)

/-- The contribution of an observation fiber to an expectation. -/
@[expose] noncomputable def fiberSum (μ : PMF Ω) (observe : Ω → A) (a : A)
    (f : Ω → ℝ) : ℝ := by
  classical
  exact ∑ x with observe x = a, (μ x).toReal * f x

/-- The probability of a value of the revealed statistic. -/
@[expose] noncomputable def fiberMass (μ : PMF Ω) (observe : Ω → A) (a : A) : ℝ := by
  classical
  exact ∑ x with observe x = a, (μ x).toReal

/-- The probability of any observation fiber is nonnegative. -/
theorem fiberMass_nonneg (μ : PMF Ω) (observe : Ω → A) (a : A) :
    0 ≤ fiberMass μ observe a := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- A state of positive mass lies in a fiber of positive mass. -/
theorem fiberMass_pos (μ : PMF Ω) (observe : Ω → A) {x : Ω}
    (hx : 0 < (μ x).toReal) : 0 < fiberMass μ observe (observe x) := by
  classical
  unfold fiberMass
  refine lt_of_lt_of_le hx (Finset.single_le_sum (f := fun y ↦ (μ y).toReal) ?_ ?_)
  · exact fun _ _ ↦ ENNReal.toReal_nonneg
  · simp

private theorem fiberSum_eq_zero (μ : PMF Ω) (observe : Ω → A) (a : A)
    (f : Ω → ℝ) (h : fiberMass μ observe a = 0) : fiberSum μ observe a f = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hw : (μ x).toReal ≤ fiberMass μ observe a :=
    Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx
  rw [h] at hw
  rw [le_antisymm hw ENNReal.toReal_nonneg, zero_mul]

/-- The conditional expectation given a revealed observation, with value zero on null fibers. -/
@[expose] noncomputable def conditionalExpectation (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) (x : Ω) : ℝ :=
  if 0 < fiberMass μ observe (observe x) then
    fiberSum μ observe (observe x) f / fiberMass μ observe (observe x)
  else 0

/-- Conditional entropy given a revealed observation. -/
@[expose] noncomputable def conditionalEntropy (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) (x : Ω) : ℝ :=
  conditionalExpectation μ observe (fun y ↦ f y * Real.log (f y)) x -
    conditionalExpectation μ observe f x * Real.log (conditionalExpectation μ observe f x)

/-- The expected entropy remaining after a revealed observation. -/
@[expose] noncomputable def expectedConditionalEntropy (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) : ℝ :=
  expectation μ (conditionalEntropy μ observe f)

/-- The expectation of a conditional expectation equals the original expectation. -/
theorem expectation_conditionalExpectation (μ : PMF Ω) (observe : Ω → A)
    (f : Ω → ℝ) : expectation μ (conditionalExpectation μ observe f) = expectation μ f := by
  classical
  unfold expectation
  let observations := Finset.univ.image observe
  have hmaps (x : Ω) (_ : x ∈ Finset.univ) : observe x ∈ observations :=
    Finset.mem_image_of_mem observe (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦
    (μ x).toReal * conditionalExpectation μ observe f x)]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ (μ x).toReal * f x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcond : ∀ x ∈ Finset.univ.filter (fun x ↦ observe x = a),
      conditionalExpectation μ observe f x =
        if 0 < fiberMass μ observe a then fiberSum μ observe a f / fiberMass μ observe a else 0 :=
    fun x hx ↦ by rw [conditionalExpectation, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl (fun x hx ↦ congrArg ((μ x).toReal * ·) (hcond x hx))]
  rw [← Finset.sum_mul]
  change fiberMass μ observe a * _ = fiberSum μ observe a f
  split_ifs with ha
  · field_simp
  · have hz : fiberMass μ observe a = 0 := le_antisymm (le_of_not_gt ha)
      (fiberMass_nonneg μ observe a)
    simp [fiberSum_eq_zero μ observe a f hz]

/-- The law of total entropy for a finite revealed statistic. -/
theorem law_total_entropy (μ : PMF Ω) (observe : Ω → A) (f : Ω → ℝ) :
    entropy μ f = entropy μ (conditionalExpectation μ observe f) +
      expectedConditionalEntropy μ observe f := by
  unfold entropy expectedConditionalEntropy
  change _ = _ + expectation μ (fun x ↦
    conditionalExpectation μ observe (fun y ↦ f y * Real.log (f y)) x -
      conditionalExpectation μ observe f x * Real.log (conditionalExpectation μ observe f x))
  rw [expectation_sub]
  simp only [expectation_conditionalExpectation]
  ring

variable (μ : PMF Ω) (observe : Ω → A) (a : A)

private theorem sum_fiber_toReal [Fintype {x // observe x = a}] :
    (∑ x : {x // observe x = a}, (μ x.val).toReal) = fiberMass μ observe a := by
  classical
  unfold fiberMass
  exact (Finset.sum_subtype (Finset.univ.filter (fun x ↦ observe x = a))
    (fun x ↦ by simp) (fun x ↦ (μ x).toReal)).symm

/-- The conditional distribution on a positive-mass fiber of the observation. -/
noncomputable def conditionalPMF (ha : 0 < fiberMass μ observe a) :
    PMF {x // observe x = a} := by
  classical
  let w (x : {x // observe x = a}) := (μ x.val).toReal / fiberMass μ observe a
  have hw (x) : 0 ≤ w x := div_nonneg ENNReal.toReal_nonneg ha.le
  refine PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw x)]
  simp only [w, ← Finset.sum_div, sum_fiber_toReal, div_self ha.ne', ENNReal.ofReal_one]

/-- Point masses of the conditional law are normalized by the probability of the fiber. -/
theorem conditionalPMF_toReal (ha : 0 < fiberMass μ observe a) (x : {x // observe x = a}) :
    (conditionalPMF μ observe a ha x).toReal = (μ x.val).toReal / fiberMass μ observe a := by
  change (ENNReal.ofReal ((μ x.val).toReal / fiberMass μ observe a)).toReal = _
  apply ENNReal.toReal_ofReal
  exact div_nonneg ENNReal.toReal_nonneg ha.le

/-- At a state in a positive-mass fiber, conditional expectation is expectation under its law. -/
theorem conditionalExpectation_eq_expectation [DecidableEq A] {x : Ω}
    (ha : 0 < fiberMass μ observe (observe x)) (f : Ω → ℝ) :
    conditionalExpectation μ observe f x =
      expectation (conditionalPMF μ observe (observe x) ha) (fun y ↦ f y.val) := by
  classical
  rw [conditionalExpectation, ite_eq_left ha]
  simp only [expectation, conditionalPMF_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  unfold fiberSum
  exact Finset.sum_subtype _ (by simp) _

/-- At a state in a positive-mass fiber, conditional entropy is entropy under its law. -/
theorem conditionalEntropy_eq_entropy [DecidableEq A] {x : Ω}
    (ha : 0 < fiberMass μ observe (observe x)) (f : Ω → ℝ) :
    conditionalEntropy μ observe f x =
      entropy (conditionalPMF μ observe (observe x) ha) (fun y ↦ f y.val) := by
  simp only [conditionalEntropy, entropy, conditionalExpectation_eq_expectation μ observe ha]

/-- The averaging formula, including the prescribed zero value on zero-mass fibers. -/
theorem conditionalExpectation_eq_div (f : Ω → ℝ) (x : Ω) :
    conditionalExpectation μ observe f x =
      fiberSum μ observe (observe x) f / fiberMass μ observe (observe x) := by
  unfold conditionalExpectation
  split_ifs with h
  · rfl
  · rw [le_antisymm (le_of_not_gt h) (fiberMass_nonneg μ observe _), div_zero]

private theorem fiberSum_conditionalPMF [DecidableEq A] (ha : 0 < fiberMass μ observe a)
    (refineObs : Ω → B)
    (hrefines : ∀ ⦃x y : Ω⦄, refineObs x = refineObs y → observe x = observe y)
    (f : Ω → ℝ) (x : {y // observe y = a}) :
    fiberSum (conditionalPMF μ observe a ha) (fun y ↦ refineObs y.val)
      (refineObs x.val) (fun y ↦ f y.val) =
        fiberSum μ refineObs (refineObs x.val) f / fiberMass μ observe a := by
  classical
  unfold fiberSum
  simp only [conditionalPMF_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_filter, ← Finset.sum_subtype (Finset.univ.filter (fun y ↦ observe y = a))
    (fun _ ↦ by simp) (fun y ↦ if refineObs y = refineObs x.val then (μ y).toReal * f y else 0)]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases he : refineObs y = refineObs x.val
  · simp [he, (hrefines he).trans x.property]
  · simp [he]

/-- When a second observation refines the first, its conditional expectation can be
computed inside a fiber of the first observation. -/
theorem conditionalExpectation_refinement [DecidableEq A] (ha : 0 < fiberMass μ observe a)
    (refineObs : Ω → B)
    (hrefines : ∀ ⦃x y : Ω⦄, refineObs x = refineObs y → observe x = observe y)
    (f : Ω → ℝ) (x : {y // observe y = a}) :
    conditionalExpectation (conditionalPMF μ observe a ha) (fun y ↦ refineObs y.val)
      (fun y ↦ f y.val) x = conditionalExpectation μ refineObs f x.val := by
  have hmass : fiberMass (conditionalPMF μ observe a ha) (fun y ↦ refineObs y.val)
      (refineObs x.val) = fiberMass μ refineObs (refineObs x.val) / fiberMass μ observe a := by
    simpa only [fiberMass, fiberSum, mul_one] using
      fiberSum_conditionalPMF μ observe a ha refineObs hrefines (fun _ ↦ 1) x
  rw [conditionalExpectation_eq_div, conditionalExpectation_eq_div,
    fiberSum_conditionalPMF μ observe a ha refineObs hrefines, hmass]
  by_cases h : fiberMass μ refineObs (refineObs x.val) = 0
  · simp [h]
  · field_simp

/-- Entropy disintegrates over successive observations, averaged over the first fiber. -/
theorem expectedConditionalEntropy_refinement [DecidableEq A] {x : Ω}
    (ha : 0 < fiberMass μ observe (observe x)) (refineObs : Ω → B)
    (hrefines : ∀ ⦃y z : Ω⦄, refineObs y = refineObs z → observe y = observe z)
    (f : Ω → ℝ) :
    expectedConditionalEntropy (conditionalPMF μ observe (observe x) ha)
      (fun y ↦ refineObs y.val) (fun y ↦ f y.val) =
        conditionalExpectation μ observe (conditionalEntropy μ refineObs f) x := by
  rw [conditionalExpectation_eq_expectation μ observe ha]
  unfold expectedConditionalEntropy
  congr 1
  funext y
  simp only [conditionalEntropy, conditionalExpectation_refinement μ observe _ ha refineObs
    hrefines (fun z ↦ f z * Real.log (f z)),
    conditionalExpectation_refinement μ observe _ ha refineObs hrefines f]

variable {X : Type*}

omit [Fintype Ω] in
/-- A bijection carries the mass of each state to the same mass in the image. -/
theorem pmf_map_equiv_apply (e : Ω ≃ X) (x : Ω) : (μ.map e) (e x) = μ x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    simp [e.injective.eq_iff, Ne.symm hy]

variable [Fintype X]

/-- Finite expectations are invariant under a change of coordinates. -/
theorem expectation_map_equiv (e : Ω ≃ X) (f : X → ℝ) :
    expectation (μ.map e) f = expectation μ (fun x ↦ f (e x)) := by
  unfold expectation
  rw [← e.sum_comp (fun y ↦ (μ.map e y).toReal * f y)]
  simp only [pmf_map_equiv_apply]

/-- Entropy is invariant under a change of coordinates. -/
theorem entropy_map_equiv (e : Ω ≃ X) (f : X → ℝ) :
    entropy (μ.map e) f = entropy μ (fun x ↦ f (e x)) := by
  simp only [entropy, expectation_map_equiv]

private theorem fiberSum_map_equiv (e : Ω ≃ X) (stat : X → A) (b : A) (f : X → ℝ) :
    fiberSum (μ.map e) stat b f = fiberSum μ (fun x ↦ stat (e x)) b (fun x ↦ f (e x)) := by
  classical
  simp only [fiberSum, Finset.sum_filter]
  rw [← e.sum_comp (fun y ↦ if stat y = b then (μ.map e y).toReal * f y else 0)]
  simp only [pmf_map_equiv_apply]

private theorem fiberMass_map_equiv (e : Ω ≃ X) (stat : X → A) (b : A) :
    fiberMass (μ.map e) stat b = fiberMass μ (fun x ↦ stat (e x)) b := by
  simpa only [fiberMass, fiberSum, mul_one] using
    fiberSum_map_equiv μ e stat b (fun _ ↦ 1)

/-- A conditional expectation is invariant under a change of coordinates. -/
theorem conditionalExpectation_map_equiv (e : Ω ≃ X) (stat : X → A) (f : X → ℝ) (x : Ω) :
    conditionalExpectation (μ.map e) stat f (e x) =
      conditionalExpectation μ (fun x ↦ stat (e x)) (fun x ↦ f (e x)) x := by
  rw [conditionalExpectation_eq_div, conditionalExpectation_eq_div,
    fiberSum_map_equiv, fiberMass_map_equiv]

/-- Expected conditional entropy is invariant under a change of coordinates. -/
theorem expectedConditionalEntropy_map_equiv (e : Ω ≃ X) (stat : X → A) (f : X → ℝ) :
    expectedConditionalEntropy (μ.map e) stat f =
      expectedConditionalEntropy μ (fun x ↦ stat (e x)) (fun x ↦ f (e x)) := by
  unfold expectedConditionalEntropy
  rw [expectation_map_equiv]
  congr 1
  funext x
  simp only [conditionalEntropy, conditionalExpectation_map_equiv]

/-- Relabeling observations with the same fibers preserves expected conditional entropy. -/
theorem expectedConditionalEntropy_congr_observe (other : Ω → B)
    (h : ∀ x y, observe x = observe y ↔ other x = other y) (f : Ω → ℝ) :
    expectedConditionalEntropy μ observe f = expectedConditionalEntropy μ other f := by
  have hcond (g : Ω → ℝ) (x : Ω) :
      conditionalExpectation μ observe g x = conditionalExpectation μ other g x := by
    classical
    have hfilter :
        Finset.univ.filter (fun y ↦ observe y = observe x) =
          Finset.univ.filter (fun y ↦ other y = other x) :=
      Finset.filter_congr fun y _ ↦ h y x
    simp only [conditionalExpectation_eq_div, fiberMass, fiberSum, hfilter]
  unfold expectedConditionalEntropy
  congr 1
  funext x
  simp only [conditionalEntropy, hcond]

end

end Papers.arxiv_2607_10119
