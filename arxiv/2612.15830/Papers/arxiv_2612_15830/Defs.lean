module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Manji-Jung, "The real roots of the
   Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France",
   arXiv:2612.15830 (v1), https://arxiv.org/abs/2612.15830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Div

/-!
# The Rudin–Shapiro weight polynomials

This module defines the Golay–Rudin–Shapiro sequence `grs`, the binary weight `wt`, the
weight polynomials `P n = ∑_{0 ≤ j < 2^n} GRS(j) y^{wt(j)}` (Section 1 of the paper), the closed
form `A n = 2 b(n) + (n mod 2)` of OEIS A285869, the endpoints `L = -3 - 2√2`, `R = -3 + 2√2`, and
the quantities `q = (n + 3)/4`, `K = ⌈q⌉ - 1` and `[q ∈ ℤ]` used in Theorem 1.

## Main declarations

- `grs`, `wt`, `P`, `PR`: the sequence, the weight, and the polynomials over `ℤ` and `ℝ`.
- `P_zero`, `P_one`, `P_rec`: `P₀ = 1`, `P₁ = 1 + y` and the recurrence (1).
- `A`, `b`, `L`, `R`, `q`, `K`, `qInt`: the quantities appearing in Theorem 1.
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial

/-- The binary weight `wt(j)`: the sum of the binary digits of `j`. -/
@[expose] def wt (j : ℕ) : ℕ := (Nat.digits 2 j).sum

/-- The number of (possibly overlapping) occurrences of the block `11` in the binary expansion
of `j`, i.e. the number of pairs of adjacent binary digits of `j` that are both equal to `1`. -/
@[expose] def pairs11 (j : ℕ) : ℕ :=
  ((Nat.digits 2 j).zip (Nat.digits 2 j).tail).count (1, 1)

/-- The Golay–Rudin–Shapiro sequence: `GRS(j) = (-1)^e`, where `e` is the number of (possibly
overlapping) occurrences of `11` in the binary expansion of `j` (OEIS A020985). -/
@[expose] def grs (j : ℕ) : ℤ := (-1) ^ pairs11 j

/-- The Rudin–Shapiro weight polynomial `P_n(y) = ∑_{0 ≤ j < 2^n} GRS(j) y^{wt(j)}` (Section 1;
its coefficients form the OEIS triangle A347171). -/
@[expose] noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (2 ^ n), C (grs j) * X ^ wt j

/-- The weight polynomial `P_n` viewed as a real polynomial. -/
@[expose] noncomputable def PR (n : ℕ) : ℝ[X] := (P n).map (Int.castRingHom ℝ)

/-- `b(n) = ⌊n/2⌋ - ⌊(n+1)/4⌋` (Section 1). -/
@[expose] def b (n : ℕ) : ℤ := ⌊(n : ℚ) / 2⌋ - ⌊((n : ℚ) + 1) / 4⌋

/-- `A(n) = 2 b(n) + (n mod 2)`, the closed form of OEIS A285869 used in Theorem 1. -/
@[expose] def A (n : ℕ) : ℤ := 2 * b n + ((n % 2 : ℕ) : ℤ)

/-- The left endpoint `L = -3 - 2√2`. -/
@[expose] noncomputable def L : ℝ := -3 - 2 * Real.sqrt 2

/-- The right endpoint `R = -3 + 2√2`. -/
@[expose] noncomputable def R : ℝ := -3 + 2 * Real.sqrt 2

/-- `q = (n + 3)/4` (Theorem 1). -/
@[expose] def q (n : ℕ) : ℚ := ((n : ℚ) + 3) / 4

/-- `K = ⌈q⌉ - 1` (Theorem 1). -/
@[expose] def K (n : ℕ) : ℤ := ⌈q n⌉ - 1

/-- The condition `q ∈ ℤ` (Theorem 1). -/
@[expose] def qInt (n : ℕ) : Prop := ∃ k : ℤ, (k : ℚ) = q n

/-! ### Digit recursions -/

lemma digits_two_mul_add (j c : ℕ) (hc : c < 2) (h : 2 * j + c ≠ 0) :
    Nat.digits 2 (2 * j + c) = c :: Nat.digits 2 j := by
  rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h)]
  congr 1
  · omega
  · congr 1
    omega

lemma wt_two_mul_add (j c : ℕ) (hc : c < 2) : wt (2 * j + c) = wt j + c := by
  rcases Nat.eq_zero_or_pos (2 * j + c) with h | h
  · have hj : j = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hj hc0
    rfl
  · unfold wt
    rw [digits_two_mul_add j c hc h.ne', List.sum_cons]
    ring

lemma pairs11_two_mul_add (j c : ℕ) (hc : c < 2) :
    pairs11 (2 * j + c) = pairs11 j + c * (j % 2) := by
  rcases Nat.eq_zero_or_pos (2 * j + c) with h | h
  · have hj : j = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hj hc0
    rfl
  · unfold pairs11
    rw [digits_two_mul_add j c hc h.ne']
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp
    · rw [Nat.digits_def' (by norm_num) hj]
      simp only [List.tail_cons, List.zip_cons_cons, List.count_cons, beq_iff_eq,
        Prod.mk.injEq]
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      all_goals rcases Nat.mod_two_eq_zero_or_one j with h3 | h3 <;> simp [h3]

lemma grs_two_mul (j : ℕ) : grs (2 * j) = grs j := by
  have := pairs11_two_mul_add j 0 (by norm_num)
  simp only [add_zero, zero_mul] at this
  rw [grs, grs, this]

lemma grs_two_mul_add_one (j : ℕ) : grs (2 * j + 1) = (-1) ^ j * grs j := by
  have := pairs11_two_mul_add j 1 (by norm_num)
  rw [grs, grs, this, one_mul, pow_add, neg_one_pow_eq_pow_mod_two (R := ℤ) j]
  ring

lemma wt_two_mul (j : ℕ) : wt (2 * j) = wt j := by
  simpa using wt_two_mul_add j 0 (by norm_num)

lemma wt_two_mul_add_one (j : ℕ) : wt (2 * j + 1) = wt j + 1 :=
  wt_two_mul_add j 1 (by norm_num)

/-! ### The recurrence (1) -/

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- The companion polynomial `F_n(y) = ∑_{0 ≤ j < 2^n} (-1)^j GRS(j) y^{wt(j)}`. -/
noncomputable def Fcomp (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (2 ^ n), C ((-1) ^ j * grs j) * X ^ wt j

lemma P_succ (n : ℕ) : P (n + 1) = P n + X * Fcomp n := by
  rw [P, pow_succ, mul_comm, sum_range_two_mul, Finset.sum_add_distrib, P, Fcomp,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [grs_two_mul, wt_two_mul]
  · rw [grs_two_mul_add_one, wt_two_mul_add_one, pow_succ]
    ring

lemma Fcomp_succ (n : ℕ) : Fcomp (n + 1) = P n - X * Fcomp n := by
  rw [Fcomp, pow_succ, mul_comm, sum_range_two_mul, Finset.sum_add_distrib, P, Fcomp,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [grs_two_mul, wt_two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [grs_two_mul_add_one, wt_two_mul_add_one, pow_succ X, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul, C_mul, C_neg, C_1]
    ring

/-- `P₀ = 1`. -/
theorem P_zero : P 0 = 1 := by
  simp [P, grs, pairs11, wt]

lemma Fcomp_zero : Fcomp 0 = 1 := by
  simp [Fcomp, grs, pairs11, wt]

/-- `P₁ = 1 + y`. -/
theorem P_one : P 1 = 1 + X := by
  rw [P_succ, P_zero, Fcomp_zero, mul_one]

/-- The recurrence (1) of Doche and Mendès France:
`P_n(y) = (1 - y) P_{n-1}(y) + 2y P_{n-2}(y)` for `n ≥ 2`. -/
theorem P_rec (n : ℕ) : P (n + 2) = (1 - X) * P (n + 1) + 2 * X * P n := by
  have h1 : P (n + 2) = P (n + 1) + X * Fcomp (n + 1) := P_succ (n + 1)
  have h2 := Fcomp_succ n
  have h3 := P_succ n
  linear_combination h1 + X * h2 + X * h3

/-! ### Real evaluation -/

/-- Evaluation of `PR`. -/
lemma PR_zero : PR 0 = 1 := by simp [PR, P_zero]

lemma PR_one : PR 1 = 1 + X := by simp [PR, P_one]

lemma PR_rec (n : ℕ) : PR (n + 2) = (1 - X) * PR (n + 1) + 2 * X * PR n := by
  simp [PR, P_rec]

lemma eval_PR_zero (y : ℝ) : (PR 0).eval y = 1 := by simp [PR_zero]

lemma eval_PR_one (y : ℝ) : (PR 1).eval y = 1 + y := by simp [PR_one]

lemma eval_PR_rec (n : ℕ) (y : ℝ) :
    (PR (n + 2)).eval y = (1 - y) * (PR (n + 1)).eval y + 2 * y * (PR n).eval y := by
  simp [PR_rec]

end Papers.arxiv_2612_15830
