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

public import Papers.arxiv_2611_05981.TreeMean
public import Papers.arxiv_2611_05981.TreeScopeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formula regularity for independent uniform scopes

The degree cutoff and the lower threshold on the number of variables are
uniform in the number of clauses and in the sign law.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Filter

open scoped Classical in
/-- Lemma 7.6 for finite random formulas with independent uniform scopes.
All sufficiently large fixed degree cutoffs work at each width at least 16. -/
theorem formula_regularity {k : ℕ} (hk : 16 ≤ k) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ 2 ^ k * n →
      ∀ {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {F : Ω → Formula n m},
        IndependentUniformScopes μ F k →
        (∑ ω with ¬FormulaRegular (F ω) k D ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹
          (Real.log k ^ 10 / (64 * k)), μ ω) ≤ 1 / (n : ℝ) ^ 4 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hη : 0 < Real.log k ^ 10 / (64 * k) :=
    div_pos (pow_pos (Real.log_pos hk') _) (by positivity)
  filter_upwards [eventual_tree_failure (k := k) (by omega) hη] with D hd
  filter_upwards [hd, eventually_ge_atTop k] with n hn hkn
  intro m hm Ω inst μ F h
  have ht := hn hkn m hm
  rw [← h.tree_failure_eq hkn] at ht
  refine le_trans ?_ ((add_le_add ht (h.localSparsity_failure hk hkn hm)).trans_eq ?_)
  · rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun ω _ ↦ ?_
    have hw := h.nonneg ω
    unfold FormulaRegular
    split_ifs <;> first | linarith | tauto
  · ring

end

end Papers.arxiv_2611_05981
