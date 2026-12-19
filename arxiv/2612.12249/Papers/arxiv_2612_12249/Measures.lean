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
public import Papers.arxiv_2612_12249.Defs
public import Papers.arxiv_2612_12249.Compute
import Papers.arxiv_2612_12249.Recurrence
import Papers.arxiv_2612_12249.MuOne
import Papers.arxiv_2612_12249.Measure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The explicit measures of Section 4

The proof of Theorem 4.1 in arXiv:2612.12249v1 lists the measures `μ_{23}^{(3)}`, `μ_2^{(4)}` and
`μ_{11}^{(4)}` as explicit combinations of Dirac measures. We prove these identities pointwise:
the mass at every `d ∈ ℤ` agrees (`mu_three_twentythree`, `mu_four_two`, `mu_four_eleven`).
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-- `δ_k(k) = 1`. -/
theorem dirac_self (k : ℤ) : dirac k k = 1 := by rw [dirac, ite_eq_left rfl]

/-- `δ_k(d) = 0` for `d ≠ k`. -/
theorem dirac_of_ne {k d : ℤ} (h : d ≠ k) : dirac k d = 0 := by rw [dirac, ite_eq_right h]

/-- `δ_0(d - k) = δ_k(d)`. -/
theorem dirac_zero_sub (k d : ℤ) : dirac 0 (d - k) = dirac k d := by
  by_cases h : d = k
  · rw [h, sub_self, dirac_self, dirac_self]
  · rw [dirac_of_ne h, dirac_of_ne (sub_ne_zero.mpr h)]

/-- The mass at an atom of `∑_j a_j δ_{-1-sj}` (`s ≠ 0`). -/
theorem tsum_atoms_of_eq {a : ℕ → ℝ} {s : ℤ} (hs : s ≠ 0) (j : ℕ) :
    ∑' i : ℕ, a i * dirac (-1 - s * i) (-1 - s * j) = a j := by
  rw [tsum_eq_single j]
  · rw [dirac_self, mul_one]
  · intro i hi
    rw [dirac_of_ne, mul_zero]
    intro e
    exact hi (by exact_mod_cast (mul_left_cancel₀ hs (by linarith : s * (i : ℤ) = s * j)))

/-- The mass of `∑_j a_j δ_{-1-sj}` outside its atoms is `0`. -/
theorem tsum_atoms_of_ne {a : ℕ → ℝ} (s d : ℤ) (h : ∀ j : ℕ, d ≠ -1 - s * j) :
    ∑' i : ℕ, a i * dirac (-1 - s * i) d = 0 :=
  (tsum_congr fun i => by rw [dirac_of_ne (h i), mul_zero]).trans tsum_zero

/-- Eq. (2.2) written with prescribed arguments (for chaining). -/
theorem mu_step (hb : 2 ≤ b) {n t m r : ℕ} (hn : t * b + r = n) (hm : t + 1 = m) (hr : r < b)
    {d e₁ e₂ : ℤ} (h₁ : e₁ = d - r) (h₂ : e₂ = d + b - r) :
    mu b n d = ((b : ℝ) - r) / b * mu b t e₁ + r / b * mu b m e₂ := by
  subst hn hm h₁ h₂
  exact mu_rec hb t hr d

/-- `μ_t(x) = H_t(x) - H_t(x + 1)` evaluated exactly. -/
theorem mu_of_Hq (hb : 2 ≤ b) {fuel t : ℕ} {x : ℤ} {q : ℚ} (ht : t < fuel)
    (h : Hq b fuel t x - Hq b fuel t (x + 1) = q) : mu b t x = (q : ℝ) := by
  rw [mu_eq_H_sub hb, H_eq_Hq hb fuel t x ht, H_eq_Hq hb fuel t (x + 1) ht, ← Rat.cast_sub, h]

/-- Eq. (2.1) at an atom, with a prescribed argument. -/
theorem mu_one_atom (hb : 2 ≤ b) (j : ℕ) {e : ℤ} (he : e = 1 - ((b : ℤ) - 1) * j) :
    mu b 1 e = ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) := by
  rw [he]
  exact mu_one_apply hb j

/-! ### `μ_{23}^{(3)}` -/

/-- `μ_{23}^{(3)}` through Eq. (2.2): `23 = 7·3 + 2`, `7 = 2·3 + 1`, `8 = 2·3 + 2`,
`2 = 0·3 + 2`, together with `μ_3 = μ_1` and `μ_0 = δ_0`. -/
theorem mu_three_23_rec (d : ℤ) : mu 3 23 d = 2 / 27 * dirac 5 d + 2 / 27 * dirac 3 d +
    4 / 27 * mu 3 1 (d - 2) + 7 / 27 * mu 3 1 d + 4 / 9 * mu 3 1 (d + 2) := by
  have hb : 2 ≤ 3 := by norm_num
  have s1 := mu_step hb (n := 23) (t := 7) (m := 8) (r := 2) rfl rfl (by norm_num)
    (d := d) (e₁ := d - 2) (e₂ := d + 1) (by omega) (by omega)
  have s2 := mu_step hb (n := 7) (t := 2) (m := 3) (r := 1) rfl rfl (by norm_num)
    (d := d - 2) (e₁ := d - 3) (e₂ := d) (by omega) (by omega)
  have s3 := mu_step hb (n := 8) (t := 2) (m := 3) (r := 2) rfl rfl (by norm_num)
    (d := d + 1) (e₁ := d - 1) (e₂ := d + 2) (by omega) (by omega)
  have s4 := mu_step hb (n := 2) (t := 0) (m := 1) (r := 2) rfl rfl (by norm_num)
    (d := d - 3) (e₁ := d - 5) (e₂ := d - 2) (by omega) (by omega)
  have s5 := mu_step hb (n := 2) (t := 0) (m := 1) (r := 2) rfl rfl (by norm_num)
    (d := d - 1) (e₁ := d - 3) (e₂ := d) (by omega) (by omega)
  have m3 : ∀ x, mu 3 3 x = mu 3 1 x := fun x => congrFun (mu_mul_base hb 1) x
  have m0 : ∀ x, mu 3 0 x = dirac 0 x := fun x => congrFun (mu_zero hb) x
  rw [m3] at s2 s3
  rw [m0, dirac_zero_sub] at s4 s5
  linear_combination s1 + 1 / 3 * s2 + 2 / 3 * s3 + 2 / 9 * s4 + 2 / 9 * s5

/-- `μ_{23}^{(3)}` at the atoms `-1 - 2j`. -/
theorem mu_three_23_atom (j : ℕ) : mu 3 23 (-1 - 2 * j) = 266 / 729 * (3 : ℝ) ^ (-(j : ℤ)) := by
  have hb : 2 ≤ 3 := by norm_num
  rw [mu_three_23_rec, dirac_of_ne (by omega), dirac_of_ne (by omega),
    mu_one_atom hb (j + 2) (e := -1 - 2 * j - 2) (by push_cast; ring),
    mu_one_atom hb (j + 1) (e := -1 - 2 * j) (by push_cast; ring),
    mu_one_atom hb j (e := -1 - 2 * j + 2) (by push_cast; ring), zpow_neg, zpow_natCast]
  push_cast
  field_simp
  ring

/-- `μ_{23}^{(3)}(d) = 0` away from `{5, 3, 1} ∪ {-1 - 2j}`. -/
theorem mu_three_23_of_ne {d : ℤ} (h5 : d ≠ 5) (h3 : d ≠ 3) (h1 : d ≠ 1)
    (hj : ∀ j : ℕ, d ≠ -1 - 2 * j) : mu 3 23 d = 0 := by
  have hb : 2 ≤ 3 := by norm_num
  rw [mu_three_23_rec, dirac_of_ne h5, dirac_of_ne h3,
    mu_one_of_ne hb fun k hk => hj (k - 2) (by push_cast at hk; omega),
    mu_one_of_ne hb fun k hk => hj (k - 1) (by push_cast at hk; omega),
    mu_one_of_ne hb fun k hk => hj k (by push_cast at hk; omega)]
  ring

/-- **Section 4.** `μ_{23}^{(3)} = 2/27 δ_5 + 14/81 δ_3 + 50/243 δ_1 +
266/729 ∑_{j ≥ 0} 3^{-j} δ_{-1-2j}`, as an identity of masses at every `d ∈ ℤ`. -/
theorem mu_three_twentythree (d : ℤ) :
    mu 3 23 d = 2 / 27 * dirac 5 d + 14 / 81 * dirac 3 d + 50 / 243 * dirac 1 d +
      266 / 729 * ∑' j : ℕ, (3 : ℝ) ^ (-(j : ℤ)) * dirac (-1 - 2 * j) d := by
  rcases em (∃ j : ℕ, d = -1 - 2 * j) with ⟨j, rfl⟩ | hj
  · rw [mu_three_23_atom, tsum_atoms_of_eq (by norm_num), dirac_of_ne (by omega),
      dirac_of_ne (by omega), dirac_of_ne (by omega)]
    ring
  have hj' : ∀ j : ℕ, d ≠ -1 - 2 * j := fun j h => hj ⟨j, h⟩
  rw [tsum_atoms_of_ne 2 d hj']
  by_cases h5 : d = 5
  · subst h5
    rw [mu_of_Hq (fuel := 24) (q := 2 / 27) (by norm_num) (by norm_num) (by decide +kernel),
      dirac_self, dirac_of_ne (by norm_num), dirac_of_ne (by norm_num)]
    norm_num
  by_cases h3 : d = 3
  · subst h3
    rw [mu_of_Hq (fuel := 24) (q := 14 / 81) (by norm_num) (by norm_num) (by decide +kernel),
      dirac_self, dirac_of_ne (by norm_num), dirac_of_ne (by norm_num)]
    norm_num
  by_cases h1 : d = 1
  · subst h1
    rw [mu_of_Hq (fuel := 24) (q := 50 / 243) (by norm_num) (by norm_num) (by decide +kernel),
      dirac_self, dirac_of_ne (by norm_num), dirac_of_ne (by norm_num)]
    norm_num
  rw [mu_three_23_of_ne h5 h3 h1 hj', dirac_of_ne h5, dirac_of_ne h3, dirac_of_ne h1]
  ring

/-! ### `μ_2^{(4)}` -/

/-- `μ_2^{(4)}` through Eq. (2.2) with `2 = 0·4 + 2`. -/
theorem mu_four_2_rec (d : ℤ) : mu 4 2 d = 1 / 2 * dirac 2 d + 1 / 2 * mu 4 1 (d + 2) := by
  have hb : 2 ≤ 4 := by norm_num
  have s := mu_step hb (n := 2) (t := 0) (m := 1) (r := 2) rfl rfl (by norm_num)
    (d := d) (e₁ := d - 2) (e₂ := d + 2) (by omega) (by omega)
  rw [congrFun (mu_zero hb), dirac_zero_sub] at s
  linear_combination s

/-- **Section 4.** `μ_2^{(4)} = 1/2 δ_2 + 3/8 ∑_{j ≥ 0} 4^{-j} δ_{-1-3j}`, as an identity of
masses at every `d ∈ ℤ`. -/
theorem mu_four_two (d : ℤ) :
    mu 4 2 d = 1 / 2 * dirac 2 d +
      3 / 8 * ∑' j : ℕ, (4 : ℝ) ^ (-(j : ℤ)) * dirac (-1 - 3 * j) d := by
  have hb : 2 ≤ 4 := by norm_num
  rw [mu_four_2_rec]
  rcases em (∃ j : ℕ, d = -1 - 3 * j) with ⟨j, rfl⟩ | hj
  · rw [tsum_atoms_of_eq (by norm_num), dirac_of_ne (by omega),
      mu_one_atom hb j (e := -1 - 3 * j + 2) (by push_cast; ring), zpow_neg, zpow_natCast]
    push_cast
    field_simp
    ring
  have hj' : ∀ j : ℕ, d ≠ -1 - 3 * j := fun j h => hj ⟨j, h⟩
  rw [tsum_atoms_of_ne 3 d hj', mu_one_of_ne hb fun k hk => hj' k (by push_cast at hk; omega)]
  ring

/-! ### `μ_{11}^{(4)}` -/

/-- `μ_{11}^{(4)}` through Eq. (2.2): `11 = 2·4 + 3`, `2 = 0·4 + 2`, `3 = 0·4 + 3`. -/
theorem mu_four_11_rec (d : ℤ) : mu 4 11 d = 1 / 8 * dirac 5 d + 3 / 16 * dirac 2 d +
    1 / 8 * mu 4 1 (d - 1) + 9 / 16 * mu 4 1 (d + 2) := by
  have hb : 2 ≤ 4 := by norm_num
  have s1 := mu_step hb (n := 11) (t := 2) (m := 3) (r := 3) rfl rfl (by norm_num)
    (d := d) (e₁ := d - 3) (e₂ := d + 1) (by omega) (by omega)
  have s2 := mu_step hb (n := 2) (t := 0) (m := 1) (r := 2) rfl rfl (by norm_num)
    (d := d - 3) (e₁ := d - 5) (e₂ := d - 1) (by omega) (by omega)
  have s3 := mu_step hb (n := 3) (t := 0) (m := 1) (r := 3) rfl rfl (by norm_num)
    (d := d + 1) (e₁ := d - 2) (e₂ := d + 2) (by omega) (by omega)
  rw [congrFun (mu_zero hb), dirac_zero_sub] at s2 s3
  linear_combination s1 + 1 / 4 * s2 + 3 / 4 * s3

/-- `μ_{11}^{(4)}` at the atoms `-1 - 3j`. -/
theorem mu_four_11_atom (j : ℕ) : mu 4 11 (-1 - 3 * j) = 57 / 128 * (4 : ℝ) ^ (-(j : ℤ)) := by
  have hb : 2 ≤ 4 := by norm_num
  rw [mu_four_11_rec, dirac_of_ne (by omega), dirac_of_ne (by omega),
    mu_one_atom hb (j + 1) (e := -1 - 3 * j - 1) (by push_cast; ring),
    mu_one_atom hb j (e := -1 - 3 * j + 2) (by push_cast; ring), zpow_neg, zpow_natCast]
  push_cast
  field_simp
  ring

/-- **Section 4.** `μ_{11}^{(4)} = 1/8 δ_5 + 9/32 δ_2 + 57/128 ∑_{j ≥ 0} 4^{-j} δ_{-1-3j}`, as an
identity of masses at every `d ∈ ℤ`. -/
theorem mu_four_eleven (d : ℤ) :
    mu 4 11 d = 1 / 8 * dirac 5 d + 9 / 32 * dirac 2 d +
      57 / 128 * ∑' j : ℕ, (4 : ℝ) ^ (-(j : ℤ)) * dirac (-1 - 3 * j) d := by
  have hb : 2 ≤ 4 := by norm_num
  rcases em (∃ j : ℕ, d = -1 - 3 * j) with ⟨j, rfl⟩ | hj
  · rw [mu_four_11_atom, tsum_atoms_of_eq (by norm_num), dirac_of_ne (by omega),
      dirac_of_ne (by omega)]
    ring
  have hj' : ∀ j : ℕ, d ≠ -1 - 3 * j := fun j h => hj ⟨j, h⟩
  rw [tsum_atoms_of_ne 3 d hj']
  by_cases h5 : d = 5
  · subst h5
    rw [mu_of_Hq (fuel := 12) (q := 1 / 8) (by norm_num) (by norm_num) (by decide +kernel),
      dirac_self, dirac_of_ne (by norm_num)]
    norm_num
  by_cases h2 : d = 2
  · subst h2
    rw [mu_of_Hq (fuel := 12) (q := 9 / 32) (by norm_num) (by norm_num) (by decide +kernel),
      dirac_self, dirac_of_ne (by norm_num)]
    norm_num
  rw [mu_four_11_rec, dirac_of_ne h5, dirac_of_ne h2,
    mu_one_of_ne hb fun k hk => hj' (k - 1) (by push_cast at hk; omega),
    mu_one_of_ne hb fun k hk => hj' k (by push_cast at hk; omega)]
  ring

end Papers.arxiv_2612_12249
