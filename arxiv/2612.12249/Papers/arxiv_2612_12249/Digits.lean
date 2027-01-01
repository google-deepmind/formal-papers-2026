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
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push

/-!
# Elementary facts about the base-`b` sum of digits

* `digitSum_eq_mod_add`: `s_b(n) = (n mod b) + s_b(⌊n / b⌋)`.
* `digitSum_mul_add`: `s_b(b u + i) = i + s_b(u)` for a digit `i < b` (Section 2).
* `digitSum_add_le`: subadditivity `s_b(n + t) ≤ s_b(n) + s_b(t)`, hence
  `Delta_le_digitSum`: `Δ_t(n) ≤ s_b(t)` (Section 2).
* `Delta_mul_add_of_lt`, `Delta_mul_add_of_le`: the digit decomposition of `Δ_{tb + r}`
  behind Eq. (2.2).
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-- `n / b = q` and `n % b = r` whenever `n = b q + r` with `r < b`. -/
theorem div_mod_of_eq {n q r : ℕ} (hr : r < b) (h : n = b * q + r) :
    n / b = q ∧ n % b = r :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by rw [h]; ring, hr⟩

/-- `s_b(0) = 0`. -/
@[simp] theorem digitSum_zero : digitSum b 0 = 0 := by
  simp [digitSum]

/-- The units digit splits off: `s_b(n) = (n mod b) + s_b(⌊n / b⌋)`. -/
theorem digitSum_eq_mod_add (hb : 2 ≤ b) (n : ℕ) :
    digitSum b n = n % b + digitSum b (n / b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [digitSum, Nat.digits_def' (by omega) hn, List.sum_cons, digitSum]

/-- Section 2: `s_b(b u + i) = s_b(u) + i` for a digit `0 ≤ i < b`. -/
theorem digitSum_mul_add (hb : 2 ≤ b) {i : ℕ} (hi : i < b) (u : ℕ) :
    digitSum b (b * u + i) = i + digitSum b u := by
  obtain ⟨h1, h2⟩ := div_mod_of_eq (b := b) (n := b * u + i) hi rfl
  rw [digitSum_eq_mod_add hb, h1, h2]

/-- Adding one raises the digit sum by at most one: `s_b(m + 1) ≤ s_b(m) + 1`. -/
theorem digitSum_succ_le (hb : 2 ≤ b) (m : ℕ) : digitSum b (m + 1) ≤ digitSum b m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hm := Nat.div_add_mod m b
  have hmb : m % b < b := Nat.mod_lt _ (by omega)
  rw [digitSum_eq_mod_add hb m]
  by_cases h : m % b + 1 < b
  · obtain ⟨h1, h2⟩ := div_mod_of_eq (b := b) (n := m + 1) (q := m / b) h (by omega)
    rw [digitSum_eq_mod_add hb (m + 1), h1, h2]
    omega
  · obtain ⟨h1, h2⟩ := div_mod_of_eq (b := b) (n := m + 1) (q := m / b + 1) (r := 0) (by omega)
      (by rw [Nat.mul_add]; omega)
    have hpos : 0 < m := by
      have := Nat.mod_le m b
      omega
    have := ih (m / b) (Nat.div_lt_self hpos (by omega))
    rw [digitSum_eq_mod_add hb (m + 1), h1, h2]
    omega

/-- Subadditivity of the digit sum: `s_b(n + t) ≤ s_b(n) + s_b(t)`. -/
theorem digitSum_add_le (hb : 2 ≤ b) (n t : ℕ) :
    digitSum b (n + t) ≤ digitSum b n + digitSum b t := by
  induction t using Nat.strong_induction_on generalizing n with
  | _ t ih =>
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hn := Nat.div_add_mod n b
  have ht' := Nat.div_add_mod t b
  have hnb : n % b < b := Nat.mod_lt _ (by omega)
  have htb : t % b < b := Nat.mod_lt _ (by omega)
  have ih' := ih (t / b) (Nat.div_lt_self ht (by omega)) (n / b)
  rw [digitSum_eq_mod_add hb n, digitSum_eq_mod_add hb t, digitSum_eq_mod_add hb (n + t)]
  by_cases h : n % b + t % b < b
  · obtain ⟨h1, h2⟩ := div_mod_of_eq (b := b) (n := n + t) (q := n / b + t / b) h
      (by rw [Nat.mul_add]; omega)
    rw [h1, h2]
    omega
  · obtain ⟨h1, h2⟩ := div_mod_of_eq (b := b) (n := n + t) (q := n / b + t / b + 1)
      (r := n % b + t % b - b) (by omega) (by rw [Nat.mul_add, Nat.mul_add]; omega)
    have := digitSum_succ_le hb (n / b + t / b)
    rw [h1, h2]
    omega

/-- `Δ_0(n) = 0`. -/
@[simp] theorem Delta_zero_shift (n : ℕ) : Delta b 0 n = 0 := by
  simp [Delta]

/-- Section 2: `Δ_t(n) ≤ s_b(t)`. -/
theorem Delta_le_digitSum (hb : 2 ≤ b) (t n : ℕ) : Delta b t n ≤ digitSum b t := by
  have := digitSum_add_le hb n t
  rw [Delta]
  omega

/-- Proof of Eq. (2.2), no carry: if `i + r < b` then `Δ_{tb + r}(bu + i) = r + Δ_t(u)`. -/
theorem Delta_mul_add_of_lt (hb : 2 ≤ b) {t r u i : ℕ} (hi : i < b) (h : i + r < b) :
    Delta b (t * b + r) (b * u + i) = r + Delta b t u := by
  have e : b * u + i + (t * b + r) = b * (u + t) + (i + r) := by ring
  rw [Delta, e, digitSum_mul_add hb h, digitSum_mul_add hb hi, Delta]
  push_cast
  ring

/-- Proof of Eq. (2.2), carry: if `b ≤ i + r` (with `i, r < b`) then
`Δ_{tb + r}(bu + i) = r - b + Δ_{t+1}(u)`. -/
theorem Delta_mul_add_of_le (hb : 2 ≤ b) {t r u i : ℕ} (hi : i < b) (hr : r < b)
    (h : b ≤ i + r) :
    Delta b (t * b + r) (b * u + i) = r - b + Delta b (t + 1) u := by
  have e : b * u + i + (t * b + r) = b * (u + (t + 1)) + (i + r - b) := by
    zify [h]
    ring
  rw [Delta, e, digitSum_mul_add hb (by omega), digitSum_mul_add hb hi, Delta]
  push_cast [h]
  ring

end Papers.arxiv_2612_12249
