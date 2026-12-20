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

public import Papers.arxiv_2611_05981.CoreExponent
public import Papers.arxiv_2611_05981.OverlapFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous solution counts and exceptional fractions
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}

open Obstruction

variable {a b : ℝ}

open scoped Classical in
/-- The fraction of solutions with a specified property. -/
@[expose] def share (P : FormulaDraw n k m → Assignment n → Prop) (d : FormulaDraw n k m) :=
  ((drawSolutions d).filter (P d)).card / ((drawSolutions d).card : ℝ)

theorem share_nonneg (P : FormulaDraw n k m → Assignment n → Prop) (d : FormulaDraw n k m) :
    0 ≤ share P d := by unfold share; positivity

open scoped Classical in
theorem count_compare (h : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop)
    (G : FormulaDraw n k m → Prop) (hb : 0 < b)
    (hg : ∀ d, CountCut d → share P d ≤ b → G d) :
    (∑ d : FormulaDraw n k m with CountCut d, drawMass h d) ≤
      (∑ d with G d, drawMass h d) + cutMass h P / b := by
  rw [cutMass_eq, sum_filter, sum_filter, sum_filter, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  have hw := (drawMass_pos h d).le
  have hn := div_nonneg (mul_nonneg hw (share_nonneg P d)) hb.le
  by_cases hc : CountCut d
  · rw [ite_eq_left hc, ite_eq_left hc]
    change _ ≤ _ + drawMass h d * share P d / b
    split
    · exact le_add_of_nonneg_right hn
    next he =>
      rw [zero_add, le_div_iff₀ hb]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge fun hl ↦ he (hg d hc hl)) hw
  · rw [ite_eq_right hc, ite_eq_right hc, zero_div, add_zero]
    exact ite_nonneg hw le_rfl

open scoped Classical in
theorem typical (h : k ≤ n) (hn : 0 < n) (hk : 0 < k)
    (P : FormulaDraw n k m → Assignment n → Prop) (G : FormulaDraw n k m → Prop)
    (hb : 0 < b) (hc : cutMass h P ≤ b / (2 * n))
    (hs : 1 - 1 / (2 * (n : ℝ)) ≤ ∑ d : FormulaDraw n k m with CountCut d, drawMass h d)
    (ht : a ≤ (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) / cutoffFactor n k m)
    (hg : ∀ d, (drawSolutions d).Nonempty → a ≤ (drawSolutions d).card → share P d ≤ b → G d) :
    1 - 1 / (n : ℝ) ≤ ∑ d with G d, drawMass h d := by
  have hh := count_compare h P G hb (fun d hd ↦ hg d (hd.nonempty hk) (ht.trans
    ((div_le_iff₀ (cutoffFactor_pos hn)).mpr (hd.trans_eq (mul_comm _ _)))))
  have hf : cutMass h P / b ≤ 1 / (2 * (n : ℝ)) := by
    rw [div_le_iff₀ hb, div_mul_eq_mul_div, one_mul]
    exact hc
  rw [show 1 - 1 / (n : ℝ) = 1 - 1 / (2 * n : ℝ) - 1 / (2 * n : ℝ) by ring]
  linarith only [hs, hh, hf]

/-- Excluded fraction allowed by Theorem 5.1. -/
@[expose] def error (n k : ℕ) := exp (-(n : ℝ) / k ^ 40)

theorem cost_decay (hk : Large k) :
    ∀ᶠ n : ℕ in atTop, exp (-(1 / (2 * (k : ℝ) ^ 35)) * n) ≤ error n k / (2 * n) := by
  have hp := hk.kpos
  have hr : 1 / (k : ℝ) ^ 40 < 1 / (2 * (k : ℝ) ^ 35) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    rw [show 40 = 5 + 35 by decide, pow_add]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3 ^ 5)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [wide hk]) _)
  filter_upwards [absorb 2 (by norm_num) 1 hr, eventually_gt_atTop 0] with n ht hn
  rw [le_div_iff₀ (by positivity), mul_comm, error, show -(n : ℝ) / k ^ 40 =
    -(1 / (k : ℝ) ^ 40) * n by ring]
  rw [pow_one] at ht
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (by norm_num)) (exp_pos _).le) ht

end

end

end Papers.arxiv_2611_05981.CoreLaw
