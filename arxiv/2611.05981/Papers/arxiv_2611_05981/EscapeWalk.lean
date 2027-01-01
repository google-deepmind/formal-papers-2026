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

public import Papers.arxiv_2611_05981.EscapeExpansion
public import Papers.arxiv_2611_05981.EscapeKernel
public import Papers.arxiv_2611_05981.EscapeStatic
public import Papers.arxiv_2611_05981.EscapeBall
public import Papers.arxiv_2611_05981.EscapeUnion
import Mathlib.Tactic.Positivity

/-!
# The Glauber escape estimate for a fixed starting assignment

An expansion estimate for small sets of good states reduces the probability
of a short displacement to the sum of bad-state probabilities up to the
cutoff time, plus a deterministic error. The local tree condition is kept
inside each event before taking the Poisson average.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ConnectEvents Spread

variable {n k t N D m : ℕ} {c η ρ : ℝ}

/-- Expansion on the good states of the retained formula, at the scale in Lemma 7.9. -/
@[expose] def SmallExpansion (η c : ℝ)
    (G : Multiset (RandomClause n k) → Finset (Assignment n)) : Prop :=
  ∀ S z, Expands (transition S z) (G (alive S z)) c (Real.exp (η * Real.log 2 / 2 * n))

variable {G : Multiset (RandomClause n k) → Finset (Assignment n)}

/-- Walk estimate before averaging over the choice of formula. -/
theorem walk_bound (hn : 0 < n) (hc : 0 < c) (hc' : c ≤ 1) (ht : N ≤ t)
    (he : SmallExpansion η c G) (z : Assignment n)
    (hB : ((ball k ρ z).card : ℝ) ≤ Real.exp (η / 8 * n)) (S : Multiset (RandomClause n k)) :
    shortRate t k D ρ η z S ≤ (∑ j ∈ range (N + 1), missRate D η G z j S) +
      Real.sqrt (Real.exp (η / 8 * n) * (2 / Real.exp (η * Real.log 2 / 2 * n) +
        Real.exp (-(c ^ 2 / 2) * N))) := by
  by_cases hlt : LocalTreeStructure (drawFormula (indexed S)) k D η
  · have hb := small_set_bound (transition_nonneg S z) (transition_symm S z)
      (transition_sum hn S z) (transition_lazy hn S z) (Real.exp_pos _) hc.le hc' (he S z)
      (u := law S z) (law_nonneg S z 0) (law_total hn S z 0) (law_succ hn S z) (ball k ρ z) ht
    simp only [law_sum] at hb
    simp only [shortRate, missRate, hlt, true_and]
    simp only [ball, mem_filter, mem_univ, true_and, mem_compl] at hb
    exact hb.trans (add_le_add le_rfl
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hB (by positivity))))
  · simp [shortRate, missRate, hlt, scheduleRate]

/-- Poisson average of the walk estimate. -/
theorem poisson_walk_bound (hn : 0 < n) (hkn : k ≤ n) (hc : 0 < c) (hc' : c ≤ 1)
    (ht : N ≤ t) (he : SmallExpansion η c G) (z : Assignment n)
    (hB : ((ball k ρ z).card : ℝ) ≤ Real.exp (η / 8 * n)) :
    poissonMass (clauseWeight hkn) (shortRate t k D ρ η z) m ≤
      (∑ j ∈ range (N + 1), poissonMass (clauseWeight hkn) (missRate D η G z j) m) +
        Real.sqrt (Real.exp (η / 8 * n) * (2 / Real.exp (η * Real.log 2 / 2 * n) +
          Real.exp (-(c ^ 2 / 2) * N))) :=
  poisson_union_add hkn m N (fun _ ↦ scheduleRate_mem _) (fun _ _ ↦ scheduleRate_mem _)
    (walk_bound hn hc hc' ht he z hB)

end

end Papers.arxiv_2611_05981.Escape
