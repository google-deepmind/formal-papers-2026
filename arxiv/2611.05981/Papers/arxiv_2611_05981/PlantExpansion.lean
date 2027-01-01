module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PlantEntropy

/-!
# Forcing expansion for every large disagreement set in the planted prefix
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}

theorem expansion_finite (hk : Large k) (hn : k ≤ n) (x : Assignment n) (hk' : 0 < k) :
    (law hk' hn x (prefixCount k n)).pr
      (fun d ↦ ¬ForcingExpansion (drawFormula d) x (radius k n) (expectedUnforced k n)) ≤
      (n + 1 : ℝ) * exp (-(1 / (4 * log k)) * n) := by
  let p := law hk' hn x (prefixCount k n)
  refine (p.cover (range (n + 1)) (missing x (expectedUnforced k n)) ?_).trans ?_
  · intro d hd
    unfold ForcingExpansion at hd
    push Not at hd
    obtain ⟨A, ha, he⟩ := hd
    refine ⟨A.card, mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_univ A).trans_eq (Fintype.card_fin _))), ha, A,
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
    exact he
  · refine (sum_le_sum fun i _ ↦ size_bound hk hn x hk' i).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Lemma 8.14. The probability is under independent clauses conditioned
on satisfying the fixed assignment, at the rounded prefix clause count. -/
theorem forcing_expansion :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hk : 0 < k) (hn : k ≤ n) (x : Assignment n),
      (law hk hn x (prefixCount k n)).pr
        (fun d ↦ ¬ForcingExpansion (drawFormula d) x (radius k n) (expectedUnforced k n)) ≤
          exp (-(n : ℝ) / (5 * log k)) := by
  filter_upwards [eventually_large] with k hk
  have hl := hk.lpos
  have he : 1 / (5 * log k) < 1 / (4 * log k) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  filter_upwards [absorb 1 zero_le_one 1 he] with n hs hk' hn x
  rw [one_mul, pow_one] at hs
  exact (expansion_finite hk hn x hk').trans (hs.trans_eq (by congr 1; ring))

end

end

end Papers.arxiv_2611_05981.Planted
