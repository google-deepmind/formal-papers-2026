/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/sum_quad_expand.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- Expansion of a `Finset` sum of a product of two binomials: `∑ (c·A - B)(c·U - V)`
distributes into the four pairwise products. -/
theorem sum_quad_expand {ι : Type*} [Fintype ι] (A B U V : ι → ℝ) (c : ℝ) :
    (∑ x, (c * A x - B x) * (c * U x - V x))
      = c ^ 2 * (∑ x, A x * U x) - c * (∑ x, A x * V x)
          - c * (∑ x, B x * U x) + ∑ x, B x * V x := by
  have h : ∀ x, (c * A x - B x) * (c * U x - V x)
      = c^2 * (A x * U x) - c * (A x * V x) - c * (B x * U x) + B x * V x := by
    intro x; ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
