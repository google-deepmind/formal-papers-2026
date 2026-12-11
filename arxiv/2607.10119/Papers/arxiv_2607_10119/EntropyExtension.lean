module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Entropy
import Mathlib.Tactic.FieldSimp

/-!
# Extending a normalized test function from a fiber

The entropy identity (18) used to compare the pinned-cycle law with a larger law.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω A : Type*} [Fintype Ω] [DecidableEq A]

private theorem expectation_one (μ : PMF Ω) :
    expectation μ (fun _ ↦ 1) = 1 := by
  simpa only [expectation, mul_one] using sum_pmf_toReal μ

private theorem expectation_extend_zero (μ : PMF Ω) (observe : Ω → A) (a : A)
    (ha : 0 < fiberMass μ observe a) (f : {x // observe x = a} → ℝ) :
    expectation μ (fun x ↦ if hx : observe x = a then f ⟨x, hx⟩ else 0) =
      fiberMass μ observe a * expectation (conditionalPMF μ observe a ha) f := by
  unfold expectation
  calc
    _ = ∑ x : {x // observe x = a}, (μ x.val).toReal * f x := by
      exact Finset.sum_congr_set {x | observe x = a} _ _
        (fun x hx ↦ by simp only [dite_eq_left (show observe x = a from hx)])
        (fun x hx ↦ by simp only [dite_eq_right (show observe x ≠ a from hx), mul_zero])
    _ = _ := by
      simp only [conditionalPMF_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp

/-- Extending a density of mean one by one outside an observation fiber scales
its entropy by the probability of that fiber, as in (18). -/
theorem entropy_extend_one (μ : PMF Ω) (observe : Ω → A) (a : A)
    (ha : 0 < fiberMass μ observe a) (f : {x // observe x = a} → ℝ)
    (hmean : expectation (conditionalPMF μ observe a ha) f = 1) :
    entropy μ (fun x ↦ if hx : observe x = a then f ⟨x, hx⟩ else 1) =
      fiberMass μ observe a * entropy (conditionalPMF μ observe a ha) f := by
  let F (x : Ω) := if hx : observe x = a then f ⟨x, hx⟩ else 1
  let ν := conditionalPMF μ observe a ha
  have hshift : expectation μ (fun x ↦ F x - 1) = 0 := by
    calc
      _ = expectation μ (fun x ↦ if hx : observe x = a then f ⟨x, hx⟩ - 1 else 0) := by
        congr 1
        funext x
        by_cases hx : observe x = a <;> simp [F, hx]
      _ = fiberMass μ observe a * expectation ν (fun x ↦ f x - 1) :=
        expectation_extend_zero μ observe a ha (fun x ↦ f x - 1)
      _ = _ := by rw [expectation_sub, expectation_one, hmean, sub_self, mul_zero]
  rw [expectation_sub, expectation_one, sub_eq_zero] at hshift
  change entropy μ F = _
  unfold entropy
  rw [hshift, hmean]
  simp only [Real.log_one, mul_zero, sub_zero]
  calc
    _ = expectation μ (fun x ↦
        if hx : observe x = a then f ⟨x, hx⟩ * Real.log (f ⟨x, hx⟩) else 0) := by
      congr 1
      funext x
      by_cases hx : observe x = a <;> simp [F, hx]
    _ = _ := expectation_extend_zero μ observe a ha (fun x ↦ f x * Real.log (f x))

end

end Papers.arxiv_2607_10119
