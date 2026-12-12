module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Entropy

import CslibFrontier.Probability.PMF.Expect

/-!
# Finite conditional entropy and pushforwards

Reindexing by a statistic that carries the test function and conditioning information.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω X A B : Type*} [Fintype Ω] [Fintype X]

/-- The mass of a pushed-forward atom is the mass of its preimage. -/
theorem pmf_map_toReal_eq_fiberMass (μ : PMF Ω) (stat : Ω → A) (a : A) :
    (μ.map stat a).toReal = fiberMass μ stat a := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [fiberMass, Finset.sum_filter, eq_comm, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  · intro x _
    split_ifs
    · exact μ.apply_ne_top _
    · simp

/-- The fiber probability is the expectation of its indicator. -/
theorem fiberMass_eq_expectation (μ : PMF Ω) (stat : Ω → A) (a : A) :
    fiberMass μ stat a = expectation μ (fun x ↦ open Classical in if stat x = a then 1 else 0) := by
  classical
  simp only [fiberMass, expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- A fiber sum is the expectation of the test function restricted to the fiber. -/
theorem fiberSum_eq_expectation (μ : PMF Ω) (stat : Ω → A) (a : A) (f : Ω → ℝ) :
    fiberSum μ stat a f =
      expectation μ (fun x ↦ open Classical in if stat x = a then f x else 0) := by
  classical
  simp only [fiberSum, expectation, Finset.sum_filter, mul_ite, mul_zero]

omit [Fintype X] in
/-- Conditioning on a finer statistic and averaging over a coarser fiber gives
the original conditional expectation on that fiber. -/
theorem conditionalExpectation_tower (μ : PMF Ω) (coarse : Ω → A) (fine : Ω → B)
    (hrefine : ∀ ⦃x y : Ω⦄, fine x = fine y → coarse x = coarse y)
    (f : Ω → ℝ) (x : Ω) :
    conditionalExpectation μ coarse (conditionalExpectation μ fine f) x =
      conditionalExpectation μ coarse f x := by
  classical
  by_cases h : 0 < fiberMass μ coarse (coarse x)
  · rw [conditionalExpectation_eq_expectation μ coarse h,
      conditionalExpectation_eq_expectation μ coarse h]
    let ν := conditionalPMF μ coarse (coarse x) h
    have hCE : (fun y : {y // coarse y = coarse x} ↦ conditionalExpectation μ fine f y.val) =
        conditionalExpectation ν (fun y ↦ fine y.val) (fun y ↦ f y.val) := by
      funext y
      exact (conditionalExpectation_refinement μ coarse (coarse x) h fine hrefine f y).symm
    rw [hCE, expectation_conditionalExpectation]
  · simp only [conditionalExpectation, ite_eq_right h]

/-- Expectation commutes with finite pushforward. -/
theorem expectation_pmf_map (μ : PMF Ω) (t : Ω → X) (f : X → ℝ) :
    expectation (μ.map t) f = expectation μ (fun x ↦ f (t x)) :=
  Cslib.Probability.PMF.sum_map_mul μ t f

/-- Entropy of a test function pulled back along a statistic. -/
theorem entropy_pmf_map (μ : PMF Ω) (t : Ω → X) (f : X → ℝ) :
    entropy (μ.map t) f = entropy μ (fun x ↦ f (t x)) := by
  simp only [entropy, expectation_pmf_map]

/-- Conditional expectation is invariant under a pushforward that retains the
test function and the revealed statistic. -/
theorem conditionalExpectation_pmf_map (μ : PMF Ω) (t : Ω → X)
    (obs : X → A) (f : X → ℝ) (x : Ω) :
    conditionalExpectation (μ.map t) obs f (t x) =
      conditionalExpectation μ (fun x ↦ obs (t x)) (fun x ↦ f (t x)) x := by
  rw [conditionalExpectation_eq_div, conditionalExpectation_eq_div]
  simp only [fiberSum_eq_expectation, fiberMass_eq_expectation, expectation_pmf_map]

/-- Expected conditional entropy is invariant under a pushforward that retains
the test function and the revealed statistic. -/
theorem expectedConditionalEntropy_pmf_map (μ : PMF Ω) (t : Ω → X)
    (obs : X → A) (f : X → ℝ) :
    expectedConditionalEntropy (μ.map t) obs f =
      expectedConditionalEntropy μ (fun x ↦ obs (t x)) (fun x ↦ f (t x)) := by
  unfold expectedConditionalEntropy
  rw [expectation_pmf_map]
  congr 1
  funext x
  simp only [conditionalEntropy, conditionalExpectation_pmf_map]

omit [Fintype X] in
/-- The conditional mass of a second observation is the joint mass divided by
the mass of the conditioning event. -/
theorem fiberMass_conditionalPMF_eq (μ : PMF Ω) (coarse : Ω → A) (a : A)
    (ha : 0 < fiberMass μ coarse a) [Fintype {x // coarse x = a}] (obs : Ω → B) (b : B) :
    fiberMass (conditionalPMF μ coarse a ha) (fun x ↦ obs x.val) b =
      fiberMass μ (fun x ↦ (coarse x, obs x)) (a, b) / fiberMass μ coarse a := by
  classical
  unfold fiberMass
  simp only [conditionalPMF_toReal, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_filter, ← Finset.sum_subtype (Finset.univ.filter (fun x ↦ coarse x = a))
    (fun _ ↦ by simp) (fun x ↦ if obs x = b then (μ x).toReal else 0)]
  simp only [Finset.sum_filter, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : coarse x = a <;> simp [hx]

omit [Fintype X] in
/-- Adding a deterministic function of an observed variable to the observation
preserves the fiber if its claimed value is consistent. -/
theorem fiberMass_pair_comp (μ : PMF Ω) (t : Ω → X) (c : X → A) (a : A) (x : X) :
    fiberMass μ (fun y ↦ (c (t y), t y)) (a, x) =
      open Classical in if c x = a then fiberMass μ t x else 0 := by
  classical
  simp only [fiberMass, Finset.sum_filter, Prod.mk.injEq]
  have h (y : Ω) : (c (t y) = a ∧ t y = x) ↔ (c x = a ∧ t y = x) := by
    by_cases ht : t y = x <;> simp [ht]
  simp only [h]
  split_ifs with hc
  · simp only [hc, true_and]
  · simp only [hc, false_and, ite_false, Finset.sum_const_zero]

end

end Papers.arxiv_2607_10119
