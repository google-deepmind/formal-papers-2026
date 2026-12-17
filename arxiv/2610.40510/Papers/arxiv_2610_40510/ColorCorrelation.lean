module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorPool
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating large correlations inside the pooled block

There are at most 32 large entries in each row. On the other entries, retain
the linear term of the exponential, using the centered row sum to control it.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Finset Real
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ}

/-- Pooled colors with small or negative correlation with `a`. -/
@[expose] noncomputable def low (ν : Law q) (a : Fin q) : Finset (Fin q) :=
  (weak ν).filter fun b => p ν a b ≤ 1 / 32

/-- Pooled colors with a large positive correlation with `a`. -/
@[expose] noncomputable def high (ν : Law q) (a : Fin q) : Finset (Fin q) :=
  (weak ν).filter fun b => ¬p ν a b ≤ 1 / 32

lemma sum_split (ν : Law q) (a : Fin q) (w : Fin q → ℝ) :
    (∑ b ∈ low ν a, w b) + ∑ b ∈ high ν a, w b = ∑ b ∈ weak ν, w b :=
  sum_filter_add_sum_filter_not _ _ _

lemma high_gt {a b : Fin q} (hb : b ∈ high ν a) : 1 / 32 < p ν a b :=
  lt_of_not_ge (mem_filter.mp hb).2

lemma card_high (hν : Balanced ν) (a : Fin q) : #(high ν a) ≤ 32 := by
  have h0 : ∀ b ∈ high ν a, 1 / 32 ≤ row ν a b := by
    intro b hb
    exact (high_gt hb).le.trans (sub_le_self _ (by positivity))
  have h := (sum_le_sum h0).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => row_nonneg ν a j).trans_eq
      (row_sum hν a))
  rw [sum_const, nsmul_eq_mul] at h
  exact_mod_cast (show (#(high ν a) : ℝ) ≤ 32 by linarith)

lemma high_spread {a : Fin q} (ha : (high ν a).Nonempty) :
    1 / 1024 ≤ spread ν a := by
  obtain ⟨b, hb⟩ := ha
  have h1 : 1 / 1024 ≤ p ν a b ^ 2 := by nlinarith [high_gt hb]
  exact h1.trans (single_le_sum (f := fun j => p ν a j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ b))

lemma low_sum (hν : Balanced ν) (a : Fin q) :
    ∑ b ∈ low ν a, p ν a b ≤ (#(strong ν) : ℝ) / q := by
  have h1 : 0 ≤ ∑ b ∈ high ν a, p ν a b :=
    sum_nonneg fun b hb => le_trans (by norm_num) (high_gt hb).le
  have h2 : ∑ b ∈ strong ν, -(1 / (q : ℝ)) ≤ ∑ b ∈ strong ν, p ν a b :=
    sum_le_sum fun b _ => by unfold p; linarith [row_nonneg ν a b]
  have h3 := sum_add_sum_compl (strong ν) (p ν a)
  rw [p_sum hν, ← weak, ← sum_split ν a (p ν a)] at h3
  rw [sum_const, nsmul_eq_mul, mul_neg, ← mul_div_assoc, mul_one] at h2
  linarith

private lemma exp_remainder {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) :
    exp x ≤ 1 + x + exp y * x ^ 2 := by
  have h0 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h0
  have h1 : exp x - 1 ≤ x * exp x := by
    have h2 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos x).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
    linarith
  have h2 : exp x - 1 - x ≤ x * (exp x - 1) := by linarith
  rcases le_total 0 x with hx | hx
  · have h3 := mul_le_mul_of_nonneg_left h1 hx
    linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (sq_nonneg x)]
  · have h3 := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hx
    linarith [mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hy) (sq_nonneg x)]

/-- Coefficient of the quadratic remainder in a low-correlation entry. -/
@[expose] noncomputable def remainder (q : ℕ) (t : ℝ) : ℝ :=
  slope q t ^ 2 * exp (slope q t / 32)

lemma low_pair_sum (h : Regime q t) (hν : Balanced ν) (a : Fin q) :
    ∑ b ∈ low ν a, exp (slope q t * p ν a b) ≤
      #(weak ν) + slope q t * (#(strong ν) / (q : ℝ)) + remainder q t * spread ν a := by
  have hs := (slope_pos h.two h.pos).le
  have he (b : Fin q) (hb : b ∈ low ν a) :
      exp (slope q t * p ν a b) ≤ 1 + slope q t * p ν a b + remainder q t * p ν a b ^ 2 := by
    have h0 : slope q t * p ν a b ≤ slope q t / 32 := by
      linarith [mul_le_mul_of_nonneg_left (mem_filter.mp hb).2 hs]
    refine (exp_remainder (by positivity) h0).trans_eq ?_
    rw [remainder]
    ring
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ← mul_sum]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left (low_sum hν a) hs))
    (mul_le_mul_of_nonneg_left ?_ (by unfold remainder; positivity))
  · exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _

end Papers.arxiv_2610_40510.ColorEntropy
