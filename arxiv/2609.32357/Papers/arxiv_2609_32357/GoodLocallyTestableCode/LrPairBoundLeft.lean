/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/lr_pair_bound_left.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.Defs
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.LrClassDotBound

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- **Left-walk pair bound.** For the normalised left-averaging walk
`POp A b g = (∑ i, b (A i * g)) / Δ`, the mixed form `2 ⟨a, POp A b⟩` is at most
`μ (‖a‖² + ‖b‖²)` when `b` is mean-zero and the walk contracts mean-zero functions by `μ`
(`leftExpander A μ`). This is the left analogue of `lr_pair_bound_right`, and is the form in
which the one-sided spectral gap enters the DELLM pair bounds.

It is `lr_class_dot_bound` with `POp A b g` written out. -/
theorem lr_pair_bound_left {G : Type} [Group G] [Fintype G] {Δ : ℕ} (A : Fin Δ → G) (μ : ℝ)
    (hμ : 0 ≤ μ) (hA : leftExpander A μ) (a b : G → ℝ) (hb : ∑ g, b g = 0) :
    2 * (∑ g, a g * ((∑ i : Fin Δ, b (A i * g)) / (Δ : ℝ)))
      ≤ μ * ((∑ g, a g ^ 2) + ∑ g, b g ^ 2) := by
  simpa only [POp] using lr_class_dot_bound A μ hA hμ a b hb

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
