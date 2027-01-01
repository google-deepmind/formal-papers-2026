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

public import Papers.arxiv_2611_05981.WitnessCover
import Mathlib.Tactic.Ring

/-!
# Bounding the column sum one symbol at a time
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B : Type} [Fintype A] [Fintype B]
  {u t ξ ρ : ℝ} {j l r : ℕ}

variable [DecidableEq A]

/-- Symbols still missing after reading the current word. -/
@[expose] def missing (d : A → ℕ) := univ.filter fun i ↦ d i = 0

theorem missing_tick (d : A → ℕ) (i : A) :
    missing (d + tick i) = (missing d).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [missing, tick]
  · simp [missing, tick, h]

theorem missing_sum (d : A → ℕ) (g : ℕ → ℝ) :
    ∑ i, g (missing (d + tick i)).card =
      (Fintype.card A - ((missing d).card : ℝ)) * g (missing d).card +
        (missing d).card * g ((missing d).card - 1) := by
  let U := missing d
  have he (i : A) : g (missing (d + tick i)).card =
      (if i ∈ U then g (U.card - 1) - g U.card else 0) + g U.card := by
    rw [missing_tick]
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi, card_erase_of_mem hi, sub_add_cancel]
    · rw [ite_eq_right hi, erase_eq_of_notMem hi, zero_add]
  simp only [he, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    card_univ, nsmul_eq_mul, U]
  ring

/-- Weighted count for a fixed remaining number of draws. -/
@[expose] def finish (ξ : ℝ) (d : A → ℕ) (j : ℕ) :=
  ∑ x : Fin j → A, penalty ξ (d + ∑ i, tick (x i))

theorem finish_zero (ξ : ℝ) (d : A → ℕ) : finish ξ d 0 = ξ ^ (missing d).card := by
  rw [finish, Fintype.sum_unique]
  simp [penalty_eq, missing]

theorem finish_succ (ξ : ℝ) (d : A → ℕ) (j : ℕ) :
    finish ξ d (j + 1) = ∑ i, finish ξ (d + tick i) j := by
  rw [finish, ← (Fin.consEquiv (fun _ : Fin (j + 1) ↦ A)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, finish,
    add_assoc]

theorem finish_le (ht : 0 < t) (hl : Fintype.card A * t < 1) (hx : 0 ≤ ξ)
    (d : A → ℕ) (j : ℕ) :
    ∑ i ∈ range j, t ^ i * finish ξ d i ≤
      cover (1 / t - Fintype.card A) t ξ (missing d).card := by
  induction j generalizing d with
  | zero =>
    rw [range_zero, sum_empty]
    exact cover_nonneg (order_pos ht hl) ht hx _
  | succ j ih =>
    rw [sum_range_succ', finish_zero, pow_zero, one_mul, add_comm, cover_eq ht hl]
    refine add_le_add le_rfl ?_
    simp only [finish_succ, pow_succ', mul_assoc, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    simp only [mul_sum]
    rw [sum_comm, ← missing_sum d (cover (1 / t - Fintype.card A) t ξ)]
    exact sum_le_sum fun i _ ↦ ih (d + tick i)

theorem columns_le (A : Type) [Fintype A] [DecidableEq A]
    (ht : 0 < t) (hl : Fintype.card A * t < 1) (hx : 0 ≤ ξ) (hy : ξ < 1) (j : ℕ) :
    ∑ i ∈ range j, t ^ i * words A ξ i ≤
      (1 - ξ) ^ ((Fintype.card A : ℝ) - 1 / t) * coupon (Fintype.card A) t := by
  have h := finish_le ht hl hx (0 : A → ℕ) j
  have he : missing (0 : A → ℕ) = univ := by simp [missing]
  rw [he, card_univ] at h
  simpa only [finish, zero_add, words] using h.trans (cover_start ht hl hx hy)

end

end

end Papers.arxiv_2611_05981.Witness
