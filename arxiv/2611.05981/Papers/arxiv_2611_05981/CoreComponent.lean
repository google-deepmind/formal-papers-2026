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

public import Papers.arxiv_2611_05981.CoreRigid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A size bound for every connected component, including entirely exceptional ones
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}
variable {d : FormulaDraw n k m} {x y : Assignment n} {R : Finset (Fin n)}

theorem comp_rate (hk : Large k) (n : ℕ) :
    2 / (k * log k) * n + radius n k ≤ n / (2 * log k) := by
  have hp := hk.kpos
  have hl := hk.lpos
  have hs : (k : ℝ) * log k ≤ (k : ℝ) ^ 40 :=
    (show k * log k ≤ 2 * k * log k by nlinarith only [mul_pos hp hl]).trans
      ((powers hk).1.trans (powers hk).2)
  have ht : 3 * (n : ℝ) / (k * log k) ≤ n / (2 * log k) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (show (6 : ℝ) ≤ k by
      linarith only [wide hk]) (Nat.cast_nonneg n)]
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left
    (Nat.cast_nonneg n) (by positivity) hs)) (le_trans ?_ ht)
  exact le_of_eq (by ring)

theorem free_bound (hk : Large k) (hr : minimum n k ≤ R.card)
    (hz : exp ((n : ℝ) / (2 * log k)) ≤ α) :
    (2 : ℝ) ^ Rᶜ.card ≤ error n k * α := by
  have hs : ((Rᶜ.card : ℝ) + R.card) = n := by
    exact_mod_cast (card_compl_add_card R).trans (Fintype.card_fin n)
  have ht : (Rᶜ.card : ℝ) ≤ 2 / (k * log k) * n := by
    unfold minimum at hr
    linarith only [hr, hs]
  have hu : (Rᶜ.card : ℝ) * log 2 ≤ 2 / (k * log k) * n :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])).trans ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (exp_pos (-(n : ℝ) / k ^ 40)).le)
  rw [error, ← exp_add, show (2 : ℝ) ^ Rᶜ.card = exp (Rᶜ.card * log 2) by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)], exp_le_exp]
  have he := comp_rate hk n
  unfold radius at he
  rw [neg_div]
  linarith only [he, hu]

/-- Every component of the indicated solution graph has exponentially small mass. -/
@[expose] def TinyComponents (d : FormulaDraw n k m) :=
  ∀ D : ℕ, (D : ℝ) ≤ radius n k → ∀ x ∈ drawSolutions d,
    ((region (drawFormula d) D 0 x).card : ℝ) ≤ error n k * (drawSolutions d).card

theorem all_components (hk : Large k) (hn : 0 < n)
    (hz : exp ((n : ℝ) / (2 * log k)) ≤ (drawSolutions d).card)
    (hs : share deficient d ≤ error n k) : TinyComponents d := by
  classical
  intro D hD x _
  by_cases he : ∃ y ∈ region (drawFormula d) D 0 x, ¬deficient d y
  · obtain ⟨y, hy, hh⟩ := he
    obtain ⟨R, hr, _, hf⟩ := rigid_set hk hn hh
    rw [region_eq_of_reachable (mem_region.mp hy).2]
    exact le_trans (by exact_mod_cast hf D hD) (free_bound hk hr hz)
  · have hi : region (drawFormula d) D 0 x ⊆ (drawSolutions d).filter (deficient d) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_solutions.mpr (mem_region.mp hy).1,
        not_not.mp fun hn ↦ he ⟨y, hy, hn⟩⟩
    exact (Nat.cast_le.mpr (card_le_card hi)).trans
      ((div_le_iff₀ ((exp_pos _).trans_le hz)).mp hs)

end

end

end Papers.arxiv_2611_05981.CoreLaw
