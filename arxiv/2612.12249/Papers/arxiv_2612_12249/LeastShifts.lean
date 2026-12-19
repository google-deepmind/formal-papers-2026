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
import Papers.arxiv_2612_12249.Main
import Papers.arxiv_2612_12249.MuOne
import Papers.arxiv_2612_12249.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order

/-!
# Section 4: the least shifts and equality at one half

* `theorem_4_1`: the values of `T_≤(b)` and `T_<(b)` for every base `b ≥ 2` (Theorem 4.1); the
  row `b = 2` assumes Cusick's inequality Eq. (1.2), which the paper cites.
* `table_three`, `table_four`: the tables of `c_t^{(3)}` and `c_t^{(4)}` in the proof of
  Theorem 4.1.
* `observation_4_2`: some `t ≥ 1` has `c_t^{(b)} = 1/2` iff `b` is even and `b ≥ 4`
  (Observation 4.2); the case `b = 2` assumes Eq. (1.2).
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-! ### Least elements and `sInf` in `ℕ∞` -/

/-- The infimum in `ℕ∞` of the image of a set of naturals with least element `n` is `n`. -/
theorem sInf_image_eq {S : Set ℕ} {n : ℕ} (h : IsLeast S n) :
    sInf ((fun t : ℕ => (t : ℕ∞)) '' S) = n := by
  obtain ⟨hn, hlow⟩ := h
  refine IsLeast.csInf_eq ⟨⟨n, hn, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ENat.natCast_le_natCast.mpr (hlow ht)

/-- A least element of `{t ≥ 1 : P t}`. -/
theorem isLeast_of {P : ℕ → Prop} {n : ℕ} (hn : 1 ≤ n) (hP : P n)
    (hlt : ∀ t, 1 ≤ t → t < n → ¬ P t) : IsLeast {t | 1 ≤ t ∧ P t} n := by
  refine ⟨⟨hn, hP⟩, fun t ht => ?_⟩
  obtain ⟨h1, hPt⟩ := ht
  exact not_lt.mp fun h => hlt t h1 h hPt

/-- `T_≤(b) = n` if `c_n ≤ 1/2` and `c_t > 1/2` for `1 ≤ t < n`. -/
theorem TLe_eq {n : ℕ} (hn : 1 ≤ n) (hP : c b n ≤ 1 / 2)
    (hlt : ∀ t, 1 ≤ t → t < n → 1 / 2 < c b t) : TLe b = n :=
  sInf_image_eq (isLeast_of (P := fun t => c b t ≤ 1 / 2) hn hP
    fun t h1 h => not_le.mpr (hlt t h1 h))

/-- `T_<(b) = n` if `c_n < 1/2` and `c_t ≥ 1/2` for `1 ≤ t < n`. -/
theorem TLt_eq {n : ℕ} (hn : 1 ≤ n) (hP : c b n < 1 / 2)
    (hlt : ∀ t, 1 ≤ t → t < n → 1 / 2 ≤ c b t) : TLt b = n :=
  sInf_image_eq (isLeast_of (P := fun t => c b t < 1 / 2) hn hP
    fun t h1 h => not_lt.mpr (hlt t h1 h))

/-- `T_≤(b) = ∞` if `c_t > 1/2` for every `t ≥ 1`. -/
theorem TLe_eq_top (h : ∀ t, 1 ≤ t → 1 / 2 < c b t) : TLe b = ⊤ := by
  rw [TLe, sInf_eq_top]
  rintro _ ⟨t, ⟨ht, hc⟩, rfl⟩
  exact absurd hc (not_le.mpr (h t ht))

/-- `T_<(b) = ∞` if `c_t ≥ 1/2` for every `t ≥ 1`. -/
theorem TLt_eq_top (h : ∀ t, 1 ≤ t → 1 / 2 ≤ c b t) : TLt b = ⊤ := by
  rw [TLt, sInf_eq_top]
  rintro _ ⟨t, ⟨ht, hc⟩, rfl⟩
  exact absurd hc (not_lt.mpr (h t ht))

/-! ### Bases `b ≥ 5` -/

/-- Proof of Theorem 4.1: `c_t^{(b)} = 1 - t/b` for `t ≤ b - 2` (Eq. (2.6)). -/
theorem c_eq_one_sub (hb : 2 ≤ b) {t : ℕ} (ht : t ≤ b - 2) : c b t = 1 - t / b := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [c_digit hb ht, sub_div, div_self hb0]

/-- For `t ≤ b - 2`: `c_t^{(b)} ≤ 1/2 ↔ b/2 ≤ t`. -/
theorem c_le_half_iff (hb : 2 ≤ b) {t : ℕ} (ht : t ≤ b - 2) :
    c b t ≤ 1 / 2 ↔ (b : ℝ) / 2 ≤ t := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [c_digit hb ht, div_le_iff₀ hb0]
  constructor <;> intro h <;> linarith

/-- For `t ≤ b - 2`: `c_t^{(b)} < 1/2 ↔ b/2 < t`. -/
theorem c_lt_half_iff (hb : 2 ≤ b) {t : ℕ} (ht : t ≤ b - 2) :
    c b t < 1 / 2 ↔ (b : ℝ) / 2 < t := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [c_digit hb ht, div_lt_iff₀ hb0]
  constructor <;> intro h <;> linarith

/-- Theorem 4.1, `b ≥ 5`: `T_≤(b) = ⌈b/2⌉`. -/
theorem TLe_of_five_le (h5 : 5 ≤ b) : TLe b = ⌈(b : ℝ) / 2⌉₊ := by
  have hb2 : 2 ≤ b := by omega
  have hbr : (5 : ℝ) ≤ b := by exact_mod_cast h5
  have hn : ⌈(b : ℝ) / 2⌉₊ ≤ b - 2 :=
    Nat.ceil_le.mpr (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  refine TLe_eq (Nat.ceil_pos.mpr (by linarith)) ((c_le_half_iff hb2 hn).mpr (Nat.le_ceil _))
    fun t _ h => ?_
  rw [← not_le, c_le_half_iff hb2 (by omega)]
  exact fun h' => absurd (Nat.ceil_le.mpr h') (not_le.mpr h)

/-- Theorem 4.1, `b ≥ 5`: `T_<(b) = ⌊b/2⌋ + 1`. -/
theorem TLt_of_five_le (h5 : 5 ≤ b) : TLt b = (⌊(b : ℝ) / 2⌋₊ + 1 : ℕ) := by
  have hb2 : 2 ≤ b := by omega
  have hbr : (5 : ℝ) ≤ b := by exact_mod_cast h5
  have h0 : (0 : ℝ) ≤ (b : ℝ) / 2 := by linarith
  have hn : ⌊(b : ℝ) / 2⌋₊ + 1 ≤ b - 2 :=
    Nat.succ_le_of_lt ((Nat.floor_lt h0).mpr (by rw [Nat.cast_sub (by omega)]; push_cast; linarith))
  refine TLt_eq (by omega) ((c_lt_half_iff hb2 hn).mpr ?_) fun t _ h => ?_
  · push_cast
    exact Nat.lt_floor_add_one _
  · rw [← not_lt, c_lt_half_iff hb2 (by omega)]
    intro h'
    have := (Nat.floor_lt h0).mpr h'
    omega

/-! ### Bases three and four -/

/-- Transfer of an exact rational value of `c_t^{(b)}` computed by `Hq`. -/
theorem c_of_Hq {fuel t : ℕ} (q : ℚ) {r : ℝ} (h : Hq b fuel t 0 = q) (hr : (q : ℝ) = r)
    (hb : 2 ≤ b := by norm_num) (ht : t < fuel := by norm_num) : c b t = r := by
  rw [c_eq_Hq hb ht, h, hr]

/-- Proof of Theorem 4.1: `c_t^{(3)} > 1/2` for `1 ≤ t < 23`. -/
theorem half_lt_c_three {t : ℕ} (h1 : 1 ≤ t) (ht : t < 23) : 1 / 2 < c 3 t := by
  have key : ∀ t < 23, 1 ≤ t → (1 / 2 : ℚ) < Hq 3 24 t 0 := by decide +kernel
  have h : (((1 / 2 : ℚ)) : ℝ) < (Hq 3 24 t 0 : ℝ) := Rat.cast_lt.mpr (key t ht h1)
  rw [c_eq_Hq (b := 3) (by norm_num) (by omega : t < 24)]
  refine lt_of_eq_of_lt ?_ h
  norm_num

/-- Proof of Theorem 4.1: `c_t^{(4)} ≥ 1/2` for `1 ≤ t < 11`. -/
theorem half_le_c_four {t : ℕ} (h1 : 1 ≤ t) (ht : t < 11) : 1 / 2 ≤ c 4 t := by
  have key : ∀ t < 11, 1 ≤ t → (1 / 2 : ℚ) ≤ Hq 4 12 t 0 := by decide +kernel
  have h : (((1 / 2 : ℚ)) : ℝ) ≤ (Hq 4 12 t 0 : ℝ) := Rat.cast_le.mpr (key t ht h1)
  rw [c_eq_Hq (b := 4) (by norm_num) (by omega : t < 12)]
  refine le_of_eq_of_le ?_ h
  norm_num

/-- The table of `c_t^{(3)}` in the proof of Theorem 4.1 (`t ≤ 23`, `3 ∤ t`). -/
theorem table_three :
    c 3 1 = 2 / 3 ∧ c 3 2 = 7 / 9 ∧ c 3 4 = 19 / 27 ∧ c 3 5 = 14 / 27 ∧
    c 3 7 = 14 / 27 ∧ c 3 8 = 61 / 81 ∧ c 3 10 = 20 / 27 ∧ c 3 11 = 16 / 27 ∧
    c 3 13 = 44 / 81 ∧ c 3 14 = 157 / 243 ∧ c 3 16 = 163 / 243 ∧ c 3 17 = 122 / 243 ∧
    c 3 19 = 16 / 27 ∧ c 3 20 = 53 / 81 ∧ c 3 22 = 157 / 243 ∧ c 3 23 = 110 / 243 :=
  ⟨c_of_Hq (fuel := 24) (2 / 3) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (7 / 9) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (19 / 27) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (14 / 27) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (14 / 27) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (61 / 81) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (20 / 27) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (16 / 27) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (44 / 81) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (157 / 243) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (163 / 243) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (122 / 243) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (16 / 27) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (53 / 81) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (157 / 243) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 24) (110 / 243) (by decide +kernel) (by norm_num)⟩

/-- The table of `c_t^{(4)}` in the proof of Theorem 4.1 (`t ≤ 11`, `4 ∤ t`). -/
theorem table_four :
    c 4 1 = 3 / 4 ∧ c 4 2 = 1 / 2 ∧ c 4 3 = 13 / 16 ∧ c 4 5 = 9 / 16 ∧ c 4 6 = 23 / 32 ∧
    c 4 7 = 39 / 64 ∧ c 4 9 = 23 / 32 ∧ c 4 10 = 9 / 16 ∧ c 4 11 = 13 / 32 :=
  ⟨c_of_Hq (fuel := 12) (3 / 4) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (1 / 2) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (13 / 16) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (9 / 16) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (23 / 32) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (39 / 64) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (23 / 32) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (9 / 16) (by decide +kernel) (by norm_num),
   c_of_Hq (fuel := 12) (13 / 32) (by decide +kernel) (by norm_num)⟩

/-- Theorem 4.1, `b = 3`: `T_≤(3) = T_<(3) = 23`. -/
theorem TLe_TLt_three : TLe 3 = 23 ∧ TLt 3 = 23 := by
  obtain ⟨-, -, h23⟩ := eq_3_2
  have hle := TLe_eq (b := 3) (n := 23) (by norm_num) h23.le fun t h1 h => half_lt_c_three h1 h
  have hlt := TLt_eq (b := 3) (n := 23) (by norm_num) h23
    fun t h1 h => (half_lt_c_three h1 h).le
  exact ⟨by exact_mod_cast hle, by exact_mod_cast hlt⟩

/-- Theorem 4.1, `b = 4`: `T_≤(4) = 2` and `T_<(4) = 11`. -/
theorem TLe_TLt_four : TLe 4 = 2 ∧ TLt 4 = 11 := by
  obtain ⟨h1, h2, -⟩ := table_four
  obtain ⟨-, -, h11⟩ := eq_3_1
  have hlt := TLt_eq (b := 4) (n := 11) (by norm_num) h11 fun t ht h => half_le_c_four ht h
  have hle1 : ∀ t, 1 ≤ t → t < 2 → 1 / 2 < c 4 t := fun t ht h => by
    obtain rfl : t = 1 := by omega
    rw [h1]
    norm_num
  have hle := TLe_eq (b := 4) (n := 2) (by norm_num) h2.le hle1
  exact ⟨by exact_mod_cast hle, by exact_mod_cast hlt⟩

/-- Theorem 4.1, `b = 2`: assuming Cusick's inequality Eq. (1.2), `T_≤(2) = T_<(2) = ∞`. -/
theorem TLe_TLt_two (hC : CusickInequality) : TLe 2 = ⊤ ∧ TLt 2 = ⊤ := by
  have h : ∀ t, 1 ≤ t → 1 / 2 < c 2 t := fun t ht => by
    rw [c_eq_muSet]
    exact hC t ht
  exact ⟨TLe_eq_top h, TLt_eq_top fun t ht => (h t ht).le⟩

/-- **Theorem 4.1.** The least shifts `T_≤(b)` and `T_<(b)` for every base `b ≥ 2`:
`(∞, ∞)` for `b = 2` (assuming Cusick's inequality Eq. (1.2), which the paper cites), `(23, 23)`
for `b = 3`, `(2, 11)` for `b = 4` and `(⌈b/2⌉, ⌊b/2⌋ + 1)` for `b ≥ 5`. -/
theorem theorem_4_1 :
    (CusickInequality → TLe 2 = ⊤ ∧ TLt 2 = ⊤) ∧
    (TLe 3 = 23 ∧ TLt 3 = 23) ∧
    (TLe 4 = 2 ∧ TLt 4 = 11) ∧
    ∀ b : ℕ, 5 ≤ b → TLe b = ⌈(b : ℝ) / 2⌉₊ ∧ TLt b = (⌊(b : ℝ) / 2⌋₊ + 1 : ℕ) :=
  ⟨TLe_TLt_two, TLe_TLt_three, TLe_TLt_four, fun _ h5 => ⟨TLe_of_five_le h5, TLt_of_five_le h5⟩⟩

/-- Non-vacuity of the row `b ≥ 5` of Theorem 4.1: `T_≤(5) = 3` and `T_<(5) = 3`. -/
theorem theorem_4_1_witness : TLe 5 = 3 ∧ TLt 5 = 3 := by
  obtain ⟨-, -, -, h⟩ := theorem_4_1
  obtain ⟨h1, h2⟩ := h 5 le_rfl
  have e1 : ⌈((5 : ℕ) : ℝ) / 2⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have e2 : ⌊((5 : ℕ) : ℝ) / 2⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-! ### Observation 4.2 -/

/-- `ℤ[1/b]` is closed under addition. -/
theorem memZInvB_add (hb : 2 ≤ b) {p q : ℝ} (hp : MemZInvB b p) (hq : MemZInvB b q) :
    MemZInvB b (p + q) := by
  obtain ⟨a, i, rfl⟩ := hp
  obtain ⟨a', j, rfl⟩ := hq
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨a * (b : ℤ) ^ j + a' * (b : ℤ) ^ i, i + j, ?_⟩
  push_cast
  rw [div_add_div _ _ (pow_ne_zero _ hb0) (pow_ne_zero _ hb0), pow_add]
  ring

/-- `ℤ[1/b]` is closed under multiplication by `m/b`, `m ∈ ℤ`. -/
theorem memZInvB_mul (m : ℤ) {q : ℝ} (hq : MemZInvB b q) : MemZInvB b (m / b * q) := by
  obtain ⟨a, j, rfl⟩ := hq
  refine ⟨m * a, j + 1, ?_⟩
  push_cast
  rw [div_mul_div_comm, pow_succ']

/-- `1 - 1/b^n ∈ ℤ[1/b]`. -/
theorem memZInvB_one_sub (hb : 2 ≤ b) (n : ℕ) : MemZInvB b (1 - 1 / (b : ℝ) ^ n) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(b : ℤ) ^ n - 1, n, ?_⟩
  push_cast
  rw [sub_div, div_self (pow_ne_zero _ hb0)]

/-- Proof of Observation 4.2: `H_1(x) ∈ ℤ[1/b]` for every `x ∈ ℤ` (by Eq. (2.4)). -/
theorem memZInvB_H_one (hb : 2 ≤ b) (x : ℤ) : MemZInvB b (H b 1 x) := by
  by_cases hx : x ≤ 1
  · rw [H_one_ediv hb hx]
    exact memZInvB_one_sub hb _
  · rw [H_one_of_gt hb (by omega)]
    exact ⟨0, 0, by norm_num⟩

/-- Proof of Observation 4.2: `H_t(x) ∈ ℤ[1/b]` for all `t ∈ ℕ`, `x ∈ ℤ` (induction in
Eq. (2.3)). -/
theorem memZInvB_H (hb : 2 ≤ b) (t : ℕ) : ∀ x, MemZInvB b (H b t x) := by
  refine rec_induction (P := fun t => ∀ x, MemZInvB b (H b t x)) hb ?_ (memZInvB_H_one hb)
    ?_ ?_ t
  · intro x
    rw [H_zero hb]
    split_ifs
    · exact ⟨1, 0, by norm_num⟩
    · exact ⟨0, 0, by norm_num⟩
  · intro t ht x
    rw [mul_comm, H_mul_base hb]
    exact ht x
  · intro t r _ hr ht ht1 x
    rw [H_rec hb t hr x]
    refine memZInvB_add hb ?_ ?_
    · have h := memZInvB_mul ((b : ℤ) - r) (ht (x - r))
      push_cast at h
      exact h
    · have h := memZInvB_mul (r : ℤ) (ht1 (x + b - r))
      push_cast at h
      exact h

/-- Proof of Observation 4.2: for odd `b`, no element of `ℤ[1/b]` equals `1/2`. -/
theorem ne_half_of_odd (hodd : Odd b) {q : ℝ} (hq : MemZInvB b q) : q ≠ 1 / 2 := by
  obtain ⟨a, j, rfl⟩ := hq
  intro h
  have hb0 : (b : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hodd.pos.ne')
  rw [div_eq_iff hb0] at h
  have e : 2 * a = (b : ℤ) ^ j := by exact_mod_cast (by linarith : (2 * a : ℝ) = (b : ℝ) ^ j)
  obtain ⟨k, hk⟩ := hodd
  have ho : Odd ((b : ℤ) ^ j) := Odd.pow ⟨k, by rw [hk]; push_cast; ring⟩
  exact Int.not_even_iff_odd.mpr ho ⟨a, by rw [← e]; ring⟩

/-- Proof of Observation 4.2: for even `b ≥ 4`, `m = b/2` gives `c_m^{(b)} = 1/2`. -/
theorem exists_c_eq_half (heven : Even b) (h4 : 4 ≤ b) : ∃ t, 1 ≤ t ∧ c b t = 1 / 2 := by
  obtain ⟨k, rfl⟩ := heven
  refine ⟨k, by omega, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [c_digit (by omega) (by omega), div_eq_iff (ne_of_gt (by push_cast; linarith))]
  push_cast
  ring

/-- **Observation 4.2.** For `b ≥ 2`, assuming Cusick's inequality Eq. (1.2) (used only for
`b = 2`): there is a shift `t ≥ 1` with `c_t^{(b)} = 1/2` iff `b` is even and `b ≥ 4`. -/
theorem observation_4_2 (hb : 2 ≤ b) (hC : CusickInequality) :
    (∃ t, 1 ≤ t ∧ c b t = 1 / 2) ↔ Even b ∧ 4 ≤ b := by
  refine ⟨fun ⟨t, ht, hc⟩ => ?_, fun ⟨he, h4⟩ => exists_c_eq_half he h4⟩
  rcases Nat.even_or_odd b with he | ho
  · refine ⟨he, ?_⟩
    by_contra h4
    obtain ⟨k, hk⟩ := he
    obtain rfl : b = 2 := by omega
    rw [c_eq_muSet] at hc
    exact (hC t ht).ne' hc
  · exact absurd hc (ne_half_of_odd ho (memZInvB_H (by omega) t 0))

/-- Non-vacuity of Observation 4.2: `c_2^{(4)} = 1/2`. -/
theorem observation_4_2_witness : ∃ t, 1 ≤ t ∧ c 4 t = 1 / 2 :=
  exists_c_eq_half ⟨2, rfl⟩ le_rfl

end Papers.arxiv_2612_12249
