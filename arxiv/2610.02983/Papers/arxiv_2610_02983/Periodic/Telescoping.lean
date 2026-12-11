module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A finite telescoping identity

Reindexing by a permutation preserves a finite sum. Hence a discrete difference
has zero total over a periodic cycle. This is an auxiliary identity for the
periodic time interfaces in Section 2.4, not the summation-by-parts theorem or
any paper-level Carleman estimate. No time-step or analytic assumptions enter.
-/

public section


namespace Papers.arxiv_2610_02983

open scoped BigOperators

/-- A finite difference along any permutation has zero total sum. -/
theorem sum_sub_perm {ι α : Type*} [Fintype ι] [AddCommGroup α]
    (σ : Equiv.Perm ι) (f : ι → α) :
    ∑ i, (f i - f (σ i)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ f, sub_self]

end Papers.arxiv_2610_02983
