/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/sum_sub_mul_sub.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

theorem sum_sub_mul_sub {ι : Type*} [Fintype ι] (f u : ι → ℝ) (a b : ℝ) :
    ∑ x, (f x - a) * (u x - b)
      = (∑ x, f x * u x) - a * (∑ x, u x) - b * (∑ x, f x)
        + a * b * (Fintype.card ι : ℝ) := by
  have h : ∀ x, (f x - a) * (u x - b) = f x * u x - a * u x - b * f x + a * b :=
    fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
