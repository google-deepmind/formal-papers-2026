/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/gb_gaussian_prod_pos.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

theorem gb_gaussian_prod_pos (j : ℕ) :
    0 < ∏ i : Fin j, ((2:ℕ)^j - 2^(i:ℕ)) := by
  exact Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) i.isLt)

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
