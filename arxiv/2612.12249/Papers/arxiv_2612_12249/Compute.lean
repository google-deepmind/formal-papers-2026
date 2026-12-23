/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Cusick's Sum-of-Digits
   Inequality Characterizes Base Two", arXiv:2612.12249 (v1), https://arxiv.org/abs/2612.12249.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_12249.MuOne
import Papers.arxiv_2612_12249.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Exact evaluation of the tails `H_t(x)`

Section 3 and Section 4 of arXiv:2612.12249v1 evaluate finitely many values of `H_t(x)` and
`c_t = H_t(0)` "numerically, with use of the recurrences". We implement the recurrences
Eq. (2.3) and Eq. (2.4) as a rational-valued evaluator `Hq` and prove `H_t(x) = Hq` (`H_eq_Hq`).
Concrete values are then checked by kernel evaluation (`decide +kernel`), which uses no axioms
beyond the standard ones.
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-- Exact rational evaluator for `H_t^{(b)}(x)`, following Eq. (2.3) with `t = (t / b) b + t % b`,
`H_0(x) = 𝟙_{x ≤ 0}` and Eq. (2.4) for `H_1`; `fuel` bounds the recursion depth
(`fuel > t` suffices, see `H_eq_Hq`). Exposed for kernel evaluation. -/
@[expose] def Hq (b : ℕ) : ℕ → ℕ → ℤ → ℚ
  | 0, _, _ => 0
  | fuel + 1, t, x =>
    if t = 0 then (if x ≤ 0 then 1 else 0)
    else if t = 1 then
      (if x ≤ 1 then 1 - 1 / (b : ℚ) ^ (((1 - x) / ((b : ℤ) - 1)).toNat + 1) else 0)
    else ((b : ℚ) - (t % b : ℕ)) / b * Hq b fuel (t / b) (x - (t % b : ℕ)) +
      ((t % b : ℕ) : ℚ) / b * Hq b fuel (t / b + 1) (x + b - (t % b : ℕ))

/-- Eq. (2.4) with the floor written as an integer division: for `x ≤ 1`,
`H_1(x) = 1 - 1/b^{⌊(1-x)/(b-1)⌋ + 1}`. -/
theorem H_one_ediv (hb : 2 ≤ b) {x : ℤ} (hx : x ≤ 1) :
    H b 1 x = 1 - 1 / (b : ℝ) ^ (((1 - x) / ((b : ℤ) - 1)).toNat + 1) := by
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have e := Int.mul_ediv_add_emod (1 - x) ((b : ℤ) - 1)
  have hr₀ := Int.emod_nonneg (1 - x) hb1.ne'
  have hr₁ := Int.emod_lt_of_pos (1 - x) hb1
  have hq := Int.ediv_nonneg (by omega : 0 ≤ 1 - x) hb1.le
  exact H_one_of_mul_le hb _ x (by rw [Int.toNat_of_nonneg hq]; linarith)
    (by rw [Int.toNat_of_nonneg hq]; linarith)

/-- The step `t ≥ 2` of `H_eq_Hq`. -/
theorem H_eq_Hq_step (hb : 2 ≤ b) {fuel t : ℕ} (ht : t < fuel + 1) (h0 : t ≠ 0) (h1 : t ≠ 1)
    (ih : ∀ t x, t < fuel → H b t x = (Hq b fuel t x : ℝ)) (x : ℤ) :
    H b t x = (Hq b (fuel + 1) t x : ℝ) := by
  have hr := Nat.mod_lt t (by omega : b > 0)
  have hq : t / b < fuel := lt_of_lt_of_le (Nat.div_lt_self (by omega) (by omega)) (by omega)
  rw [Hq, ite_eq_right h0, ite_eq_right h1]
  conv_lhs => rw [← Nat.div_add_mod' t b]
  rw [H_rec hb (t / b) hr x, ih _ _ hq]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
  by_cases hr0 : t % b = 0
  · rw [hr0, Nat.cast_zero, zero_div, zero_mul, zero_mul]
  · rw [ih _ _ (lt_of_lt_of_le (div_add_one_lt hb (by omega) hr0) (by omega))]

/-- `H_t(x) = Hq b fuel t x` whenever `fuel > t`. -/
theorem H_eq_Hq (hb : 2 ≤ b) (fuel : ℕ) : ∀ t x, t < fuel → H b t x = (Hq b fuel t x : ℝ) := by
  induction fuel with
  | zero => exact fun t _ h => absurd h (Nat.not_lt_zero t)
  | succ fuel ih =>
    intro t x ht
    by_cases h0 : t = 0
    · subst h0
      rw [Hq, ite_eq_left rfl, H_zero hb]
      split_ifs <;> simp
    by_cases h1 : t = 1
    · subst h1
      rw [Hq, ite_eq_right h0, ite_eq_left rfl]
      split_ifs with hx
      · rw [H_one_ediv hb hx]
        push_cast
        rfl
      · rw [H_one_of_gt hb (by omega), Rat.cast_zero]
    exact H_eq_Hq_step hb ht h0 h1 ih x

/-- `c_t = Hq b fuel t 0` whenever `fuel > t`. -/
theorem c_eq_Hq (hb : 2 ≤ b) {fuel t : ℕ} (ht : t < fuel) : c b t = (Hq b fuel t 0 : ℝ) :=
  H_eq_Hq hb fuel t 0 ht

end Papers.arxiv_2612_12249
