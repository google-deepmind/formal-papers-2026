/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/lr_mixing_count.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.Defs

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- Edge count as a bilinear form: the number of pairs `(g, j)` with `g ∈ S` and `g * B j ∈ T`
equals
`∑ g, 1_S g * ∑ j,
  1_T (g * B j)`. Pure Finset bookkeeping (namespace
  `Papers.arxiv_2609_32357.GoodLocallyTestableCode`). -/
theorem lr_mixing_count {G : Type} [Group G] [Fintype G] [DecidableEq G] {Δ : ℕ} (B : Fin Δ → G)
    (S T : Finset G) :
    ((S.sum fun g => (Finset.univ.filter (fun j : Fin Δ => g * B j ∈ T)).card : ℝ))
      = ∑ g : G, (if g ∈ S then (1:ℝ) else 0)
          * (∑ j : Fin Δ, (if g * B j ∈ T then (1:ℝ) else 0)) := by
  -- the inner sum is the cardinality of the fibre of `T` over `g * B j`
  have h1 : ∀ g : G, (∑ j : Fin Δ, (if g * B j ∈ T then (1:ℝ) else 0))
      = ((Finset.univ.filter (fun j : Fin Δ => g * B j ∈ T)).card : ℝ) := by
    intro g
    rw [Finset.sum_boole]
  simp only [h1]
  -- pull the indicator `1_S` inside the sum
  rw [show (∑ g : G, (if g ∈ S then (1:ℝ) else 0)
        * ((Finset.univ.filter (fun j : Fin Δ => g * B j ∈ T)).card : ℝ))
      = ∑ g : G,
          (if g ∈ S then ((Finset.univ.filter (fun j : Fin Δ => g * B j ∈ T)).card : ℝ) else 0) from
    Finset.sum_congr rfl (fun g _ => by by_cases h : g ∈ S <;> simp [h])]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
