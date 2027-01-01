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

public import Papers.arxiv_2611_05981.ExcessSigns
public import Papers.arxiv_2611_05981.ExcessMoment
import Mathlib.Tactic.Positivity

/-!
# A two-parameter exponential bound on the total and forcing incidence counts
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}

/-- Unmarked weight. Only the scope of the clause matters. -/
@[expose] def plainWeight (U : Finset (Fin n)) (z : ℝ) (c : RandomClause n k) :=
  z ^ surplus U (drawClause c).vars

theorem expect_plain (h : k ≤ n) (hn : 0 < n) (U : Finset (Fin n))
    (hz : 0 ≤ z) (hl : z * ((k : ℝ) * U.card / n) ≤ 1 / 2) :
    ∑ c, clauseWeight h c * plainWeight U z c ≤ 1 + 2 * z * ((k : ℝ) * U.card / n) ^ 2 := by
  have hc (c : RandomClause n k) :
      clauseWeight h c * plainWeight U z c ≤ clauseWeight h c *
        (1 + bump U z (drawClause c).vars) := by
    rw [add_comm]
    exact mul_le_mul_of_nonneg_left (bump_ge ..) (clauseWeight_pos _ _).le
  refine le_trans (sum_le_sum fun c _ ↦ hc c) ?_
  simp only [mul_add, mul_one, sum_add_distrib, sum_clauseWeight, expect_scope]
  exact add_le_add_right (bump_sum hn h U hz hl) _

theorem weights (h : k ≤ n) (hn : 0 < n) (U : Finset (Fin n))
    (hz : 1 ≤ z) (hza : z ≤ a) (hl : a * ((k : ℝ) * U.card / n) ≤ 1 / 2) :
    Test h U (markedWeight U a) (plainWeight U z)
      ((k : ℝ) / 2 ^ k * (2 * a * ((k : ℝ) * U.card / n) ^ 2))
      (1 + 2 * z * ((k : ℝ) * U.card / n) ^ 2) := by
  classical
  have ha := zero_le_one.trans (hz.trans hza)
  refine ⟨?_, fun _ ↦ pow_nonneg (zero_le_one.trans hz) _, ?_, ?_,
    expect_plain h hn U (zero_le_one.trans hz)
      ((mul_le_mul_of_nonneg_right hza (by positivity)).trans hl)⟩
  · intro x c
    exact ite_nonneg (bump_nonneg _ ha _) le_rfl
  · intro x c he
    exact by_contra fun h' ↦ he (ite_eq_right h')
  · intro x
    exact (expect_marked h U ha x).trans
      (mul_le_mul_of_nonneg_left (bump_sum hn h U ha hl) (by positivity))

open scoped Classical in
theorem weight_le (U : Finset (Fin n)) (hz : 1 ≤ z) (_hza : z ≤ a)
    (c : RandomClause n k) (x : Assignment n) :
    z ^ surplus U (drawClause c).vars *
      (a / z) ^ (if supported U x (drawClause c) then surplus U (drawClause c).vars else 0) ≤
      markedWeight U a x c + plainWeight U z c := by
  classical
  have hp := zero_lt_one.trans_le hz
  by_cases hf : supported U x (drawClause c)
  · rw [ite_eq_left hf, ← mul_pow, mul_div_cancel₀ _ hp.ne', markedWeight, ite_eq_left hf]
    exact (bump_ge ..).trans (add_le_add_right (one_le_pow₀ hz) _)
  · simp [hf, markedWeight, plainWeight]

theorem powers_le (U : Finset (Fin n)) (hz : 1 ≤ z) (hza : z ≤ a)
    (d : FormulaDraw n k m) (x : Assignment n) :
    z ^ total (drawFormula d) U * (a / z) ^ forced (drawFormula d) x U ≤
      ∏ i, (markedWeight U a x (d i) + plainWeight U z (d i)) := by
  classical
  have hp := zero_lt_one.trans_le hz
  have ha := hp.trans_le hza
  rw [total, forced, tally, tally, forcing, sum_filter, ← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ weight_le U hz hza (d i) x

end

end

end Papers.arxiv_2611_05981.Excess
