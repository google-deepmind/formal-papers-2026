/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/lr_walk_mean_zero.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.Defs

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- The right walk `x ↦ (g ↦ avg_j x (g * B j))` sends mean-zero functions to mean-zero functions
(namespace `Papers.arxiv_2609_32357.GoodLocallyTestableCode`). -/
theorem lr_walk_mean_zero {G : Type} [Group G] [Fintype G] {Δ : ℕ} (B : Fin Δ → G) (b : G → ℝ)
    (hb : ∑ g, b g = 0) :
    ∑ g, ((∑ j : Fin Δ, b (g * B j)) / (Δ : ℝ)) = 0 := by
  rw [← Finset.sum_div]
  have h : (∑ g, ∑ j : Fin Δ, b (g * B j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    exact (Equiv.sum_comp (Equiv.mulRight (B j)) b).trans hb
  rw [h, zero_div]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
