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

public import Papers.arxiv_2611_05981.ExcessPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Markov bound for a fixed set of variables
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ} {b : ℕ}

theorem markov (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop)
    (f : FormulaDraw n k m → Assignment n → ℝ)
    (hn : ∀ d x, 0 ≤ f d x) (hb : ∀ d x, P d x → a ≤ f d x) :
    a * mass h P ≤ moment h f := by
  rw [moment, mass, mul_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (drawMass_pos _ _).le
  rw [term, mul_comm a]
  split
  · next hP => exact mul_le_mul_of_nonneg_left (hb _ _ hP) (uniform_nonneg ..)
  · rw [zero_mul]
    exact mul_nonneg (uniform_nonneg ..) (hn ..)

theorem Dense.factor (hp : Dense b U F x) (hz : 1 ≤ z) (hza : z ≤ a) :
    a ^ (U.card - 1) * z ^ b ≤ z ^ total F U * (a / z) ^ forced F x U := by
  have hpos := zero_lt_one.trans_le hz
  have hl := (one_le_div hpos).mpr hza
  refine le_trans ?_ (mul_le_mul (pow_le_pow_right₀ hz hp.high)
    (pow_le_pow_right₀ hl hp.connected) (by positivity) (by positivity))
  rw [pow_add, div_pow]
  exact le_of_eq (by field_simp)

/-- Increment above one in the single-clause moment bound. -/
@[expose] def increment (n k j : ℕ) (a z : ℝ) :=
  (k : ℝ) / 2 ^ k * (2 * a * ((k : ℝ) * j / n) ^ 2) + 2 * z * ((k : ℝ) * j / n) ^ 2

/-- A fixed set witnesses both high total and high forcing incidence. -/
@[expose] def denseOn (U : Finset (Fin n)) (b : ℕ) (d : FormulaDraw n k m) (x : Assignment n) :=
  Dense b U (drawFormula d) x

theorem dense_markov (h : k ≤ n) (hn : 0 < n) (U : Finset (Fin n)) (b m : ℕ)
    (hz : 1 ≤ z) (hza : z ≤ a) (hl : a * ((k : ℝ) * U.card / n) ≤ 1 / 2) :
    a ^ (U.card - 1) * z ^ b * mass h (denseOn (m := m) U b) ≤
      2 ^ U.card * exp (m * increment n k U.card a z) := by
  have r := weights h hn U hz hza hl
  refine le_trans (markov h _ _ ?_ ?_) ((r.moment_le m).trans ?_)
  · exact fun _ _ ↦ prod_nonneg fun _ _ ↦ add_nonneg (r.f_nonneg ..) (r.g_nonneg ..)
  · exact fun d x hp ↦ (Dense.factor hp hz hza).trans (powers_le U hz hza d x)
  · rw [exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine pow_le_pow_left₀ (add_nonneg r.p_nonneg (r.g_sum.trans r.g_bound)) ?_ _
    exact le_trans (le_of_eq (by unfold increment; ring)) (add_one_le_exp _)

end

end

end Papers.arxiv_2611_05981.Excess
