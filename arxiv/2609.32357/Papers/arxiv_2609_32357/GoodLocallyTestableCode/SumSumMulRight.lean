/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/sum_sum_mul_right.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- Double-counting identity: summing `f (g * B j)` over all pairs `(g, j)` equals
`|ι|` times the total sum of `f`. For each `j`, right multiplication by `B j` is a
permutation of the finite group `G`, hence `∑ g, f (g * B j) = ∑ g, f g`. -/
theorem sum_sum_mul_right {G ι : Type*} [Group G] [Fintype G] [Fintype ι] (B : ι → G) (f : G → ℝ) :
    ∑ g, ∑ j : ι, f (g * B j) = (Fintype.card ι : ℝ) * ∑ g, f g := by
  have h : ∀ j : ι, ∑ g, f (g * B j) = ∑ g, f g := by
    intro j
    rw [← Equiv.sum_comp (Equiv.mulRight (B j)) f]
    rfl
  rw [Finset.sum_comm]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
