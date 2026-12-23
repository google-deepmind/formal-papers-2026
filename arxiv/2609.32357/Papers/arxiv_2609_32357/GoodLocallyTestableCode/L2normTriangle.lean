/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/l2norm_triangle.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.RelTDefs

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

open scoped Real

/-- `l2norm h = √(∑ x, Complex.normSq (h x))` agrees with the `ℓ²` norm of the element
`WithLp.toLp 2 h` of the Euclidean space `EuclideanSpace ℂ X`. -/
lemma l2norm_eq_norm {X : Type*} [Fintype X] (h : X → ℂ) :
    l2norm h = ‖(WithLp.toLp 2 h : EuclideanSpace ℂ X)‖ := by
  rw [l2norm, l2sq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.normSq_eq_norm_sq]

/-- Minkowski (triangle) inequality for the `ℓ²`-norm `l2norm h = √(∑ x, Complex.normSq (h x))` of a
complex-valued function on a finite type. -/
theorem l2norm_triangle {X : Type*} [Fintype X] (a b : X → ℂ) :
    l2norm (a + b) ≤ l2norm a + l2norm b := by
  rw [l2norm_eq_norm (a + b), l2norm_eq_norm a, l2norm_eq_norm b, WithLp.toLp_add]
  exact norm_add_le _ _

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
