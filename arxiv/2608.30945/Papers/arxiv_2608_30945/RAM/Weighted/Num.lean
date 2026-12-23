/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.Lib.NumDefs

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Multiword nonnegative integers for the weighted Algorithm 4 layout

Re-exports `RAM.Lib.HoldsNum` together with the small radix helper lemmas used by
`RAM/Weighted/` and `RAM/Ops/`. Multiword comparison and arithmetic are provided directly by
`RAM/Lib/` (`CompareNum`, `AddNum`, `SubNum`, `SumNums`, `MinAddr`).
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Weighted

/-- Memory at address `a` holds the nonnegative integer `x` in base `2 ^ ℓ` (`encodeNum ℓ x`);
alias of `RAM.Lib.HoldsNum`. -/
abbrev HoldsNum := RAM.Lib.HoldsNum

/-- The number of words occupied by `encodeNum ℓ x`. -/
theorem length_encodeNum (ℓ x : ℕ) :
    (encodeNum ℓ x).length = 2 + (Nat.digits (2 ^ ℓ) x).length :=
  RAM.Lib.encodeNum_length ℓ x

/-- The base `2 ^ ℓ` is at least `2` whenever `1 ≤ ℓ`. -/
theorem two_le_two_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 2 ≤ 2 ^ ℓ :=
  RAM.Lib.one_lt_two_pow_of_pos hℓ

/-- Shorter base-`b` digit representation implies strictly smaller value. -/
theorem lt_of_digits_length_lt {b x y : ℕ} (hb : 2 ≤ b)
    (h : (Nat.digits b x).length < (Nat.digits b y).length) : x < y := by
  have hy0 : y ≠ 0 := by
    intro hy; subst hy; simp only [Nat.digits_zero, List.length_nil] at h; omega
  have hrx : x < b ^ (Nat.digits b x).length := by
    conv_lhs => rw [← Nat.ofDigits_digits b x]
    exact Nat.ofDigits_lt_base_pow_length (by omega) fun d hd => Nat.digits_lt_base (by omega) hd
  have hry : b ^ ((Nat.digits b y).length - 1) ≤ y := by
    rw [Nat.length_digits b y (by omega) hy0]
    simp only [Nat.add_sub_cancel]
    exact Nat.pow_log_le_self b hy0
  have hpow : b ^ (Nat.digits b x).length ≤ b ^ ((Nat.digits b y).length - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_lt_of_le hrx (le_trans hpow hry)

end Papers.arxiv_2608_30945.RAM.Weighted

end
