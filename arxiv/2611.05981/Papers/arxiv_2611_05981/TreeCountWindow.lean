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

public import Papers.arxiv_2611_05981.TreeCountOdds
import Mathlib.Tactic.Linarith

/-!
# Recovering the planted marginal and the symmetric reveal window
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
open Real

theorem answers_card (A : Finset (Assignment n)) (v : Fin n) (c : Bool) :
    ((A.filter fun y ↦ y v = c).card : ℝ) +
      (A.filter fun y ↦ y v = (!c)).card = A.card := by
  have he : (A.filter fun y ↦ y v = (!c)) = A.filter fun y ↦ ¬ y v = c := by
    refine filter_congr fun y _ ↦ ?_
    cases y v <;> cases c <;> simp
  rw [he, ← Nat.cast_add, card_filter_add_card_filter_not]

theorem prob_pair (hx : Satisfies F I x) (U R : Finset (Fin n)) (v : Fin n) (c : Bool) :
    probAt F I x U R v c + probAt F I x U R v (!c) = 1 := by
  have hi : 0 < (supportAt F I x U R).card := card_pos.mpr ⟨x, extensions_self F I hx _ _⟩
  rw [probAt_eq hx, probAt_eq hx, ← add_div, answers_card, div_self (Nat.cast_pos.mpr hi).ne']

theorem bool_not_eq {b c : Bool} (h : b ≠ c) : (!b) = c := by
  cases b <;> cases c <;> simp_all

theorem prob_of_planted (hx : Satisfies F I x) {z : ℝ}
    (he : probAt F I x U R v (x v) = q z) (c : Bool) :
    probAt F I x U R v c = if x v = c then q z else q (-z) := by
  split
  · rename_i h
    exact h ▸ he
  · rename_i h
    have hp := prob_pair hx U R v (x v)
    rw [bool_not_eq h, he] at hp
    rw [q_neg, ← hp, add_sub_cancel_left]

theorem slices_prob (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hR : Inside F I o H R)
    (hp : v ∉ R) (c : Bool) :
    probAt F I x (below F I o (t + 1) r v) R v c =
      countAt F I o t r v x R (branches F I o r v) c /
      (supportAt F I x (below F I o (t + 1) r v) R).card := by
  rw [probAt_eq hx, countAt, slice_full ha ht hv hx hR hp]

theorem marginal_of_odds (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hx : Satisfies F I x) (hR : Inside F I o H R)
    (hp : v ∉ R) {z : ℝ}
    (he : countAt F I o t r v x R (branches F I o r v) (x v) =
      exp (2 * z) * countAt F I o t r v x R (branches F I o r v) (!x v)) :
    probAt F I x (below F I o (t + 1) r v) R v (x v) = q z := by
  let g := probAt F I x (below F I o (t + 1) r v) R v
  have hh : g (x v) = exp (2 * z) * g (!x v) := by
    unfold g
    rw [slices_prob ha ht hv hx hR hp, he, mul_div_assoc,
      ← slices_prob ha ht hv hx hR hp]
  have hsum : g (x v) + g (!x v) = 1 := prob_pair hx _ _ _ _
  change g _ = _
  rw [q, eq_div_iff (by positivity)]
  linarith only [hh, congrArg (exp (2 * z) * ·) hsum]

theorem q_le {z w : ℝ} : q z ≤ q w ↔ z ≤ w := by
  rw [q, q, div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_add, mul_one,
    mul_one, mul_comm (exp (2 * w)) (exp (2 * z)), add_le_add_iff_right,
    exp_le_exp, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]

theorem window_eq (k : ℕ) : window k = q (-radius k) := by
  rw [q_neg, one_sub_q, one_div]
  rfl

theorem window_pos (k : ℕ) : 0 < window k := (window_eq k).symm ▸ q_pos _

theorem window_field (k : ℕ) (z : ℝ) :
    window k ≤ q z ∧ q z ≤ 1 - window k ↔ |z| ≤ radius k := by
  have he : 1 - q (-radius k) = q (radius k) := by rw [q_neg, sub_sub_cancel]
  rw [window_eq, he, q_le, q_le, abs_le]

end

end

end Papers.arxiv_2611_05981.Reveal
