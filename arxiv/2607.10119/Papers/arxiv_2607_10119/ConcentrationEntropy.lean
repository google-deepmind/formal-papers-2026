module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Concentration
import CslibFrontier.Probability.Divergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From entropy to total variation

Pinsker's inequality in the entropy and total variation notation of Section 2.3.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators Cslib.Probability.PMF

variable {Ω : Type*} [Fintype Ω]

/-- Pinsker's inequality for a finite law given by a density relative to the reference law. -/
theorem two_mul_totalVariation_sq_le_entropy (μ ν : PMF Ω) (f : Ω → ℝ)
    (hdensity : ∀ x, (ν x).toReal = (μ x).toReal * f x) :
    2 * totalVariation ν μ ^ 2 ≤ entropy μ f := by
  have hsupport : ν.support ⊆ μ.support := by
    intro x hx
    rw [PMF.mem_support_iff] at hx ⊢
    intro hzero
    have hpos := ENNReal.toReal_pos hx (ν.apply_ne_top x)
    rw [hdensity x, hzero, ENNReal.toReal_zero, zero_mul] at hpos
    exact (lt_irrefl _ hpos)
  have hnormalize : expectation μ f = 1 := by
    simp only [expectation, ← hdensity, sum_pmf_toReal]
  have hrelative :
      (∑ x, (ν x).toReal * Real.log ((ν x).toReal / (μ x).toReal)) = entropy μ f := by
    rw [entropy, hnormalize, Real.log_one, mul_zero, sub_zero, expectation]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : μ x = 0
    · simp [hdensity, hx]
    · have hx' := (ENNReal.toReal_pos hx (μ.apply_ne_top x)).ne'
      rw [hdensity x, mul_div_cancel_left₀ _ hx']
      ring
  exact (Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div hsupport).trans_eq hrelative

/-- A total variation bound in the normalization used by the WSK mixing proof. -/
theorem totalVariation_sq_le_entropy (μ ν : PMF Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hdensity : ∀ x, (ν x).toReal = (μ x).toReal * f x) :
    totalVariation ν μ ^ 2 ≤ entropy μ f := by
  linarith [two_mul_totalVariation_sq_le_entropy μ ν f hdensity, entropy_nonneg μ hf]

end

end Papers.arxiv_2607_10119
