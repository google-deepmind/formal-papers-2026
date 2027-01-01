/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Zhuang, "On the Upper Bounds of
   Lehmer Number's Prime Factors", arXiv:2612.18460 (v1), https://arxiv.org/abs/2612.18460.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_18460.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Analytic estimates for the ratio `r`

Auxiliary estimates behind Sections 2–4 of arXiv:2612.18460v1. They are stated for an
arbitrary sequence `q : ℕ → ℕ` whose first `m` terms satisfy `q (i + 1) ≥ q i + 2`, so that
they apply both to the sorted prime factors `p₁, p₂, …` and to the tails `p₂, p₃, …` and
`p₃, p₄, …` used in Section 4.

* `ratio_eq_prod`: `r = ∏ (1 + 1 / (pᵢ - 1))` (Equation (3)).
* `log_ratio_le_sum`: `ln r ≤ ∑ 1 / (q₀ + 2j - 1)`, using `pᵢ ≥ p₁ + 2(i - 1)` and
  `ln (1 + x) ≤ x` (Section 3).
* `sum_lt_half_log`: the integral comparison of Section 3 (Fig. 1),
  `∑_{j<m} 1 / (a + 2j - 1) < ½ ln (1 + 2m / (a - 3))` for `a > 3`.
* `lt_of_lt_ratio`: the resulting bound `q₀ < 2m / (v² - 1) + 3` whenever `v < r` and `v² > 1`.
* `log_two_div_lt_two_rpow_sub_one`: the Lemma of Section 2, Equation (6).
-/

public section

namespace Papers.arxiv_2612_18460

open Finset

/-- If consecutive terms of `q` differ by at least `2`, then `q j ≥ q 0 + 2j` (Section 3: "the
`i`-th prime factor is not less than the `(i - 1)`-th odd integer after `p₁`"). -/
theorem add_two_mul_le {m : ℕ} {q : ℕ → ℕ} (h : ∀ i, i + 1 < m → q i + 2 ≤ q (i + 1)) :
    ∀ j < m, q 0 + 2 * j ≤ q j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := h j hj
    omega

theorem one_add_one_div_pos {x : ℝ} (hx : 1 < x) : 0 < 1 + 1 / (x - 1) :=
  add_pos one_pos (one_div_pos.mpr (by linarith))

/-- Equation (3), first part: `r = ∏ pᵢ / (pᵢ - 1) = ∏ (1 + 1 / (pᵢ - 1))`. -/
theorem ratio_eq_prod {m : ℕ} {q : ℕ → ℕ} (hq : ∀ i ∈ range m, (1 : ℝ) < q i) :
    ratio m q = ∏ i ∈ range m, (1 + 1 / ((q i : ℝ) - 1)) := by
  rw [ratio, ← prod_div_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [one_add_div (sub_pos.mpr (hq i hi)).ne', sub_add_cancel]

theorem ratio_pos {m : ℕ} {q : ℕ → ℕ} (hq : ∀ i ∈ range m, (1 : ℝ) < q i) : 0 < ratio m q := by
  rw [ratio_eq_prod hq]
  exact prod_pos fun i hi => one_add_one_div_pos (hq i hi)

/-- Splitting off the first `s` factors of `r` (Section 4). -/
theorem ratio_add (s m : ℕ) (p : ℕ → ℕ) (hp : ∀ i ∈ range (s + m), (1 : ℝ) < p i) :
    ratio (s + m) p =
      (∏ i ∈ range s, (1 + 1 / ((p i : ℝ) - 1))) * ratio m (fun i => p (s + i)) := by
  have hp' : ∀ i ∈ range m, (1 : ℝ) < p (s + i) := fun i hi =>
    hp (s + i) (mem_range.mpr (by have := mem_range.mp hi; omega))
  rw [ratio_eq_prod hp, ratio_eq_prod hp', prod_range_add]

/-- Section 3: `ln r ≤ ∑_{j<m} 1 / (q₀ + 2j - 1)`, from `q j ≥ q₀ + 2j` and
`ln (1 + x) ≤ x`. -/
theorem log_ratio_le_sum {m : ℕ} {q : ℕ → ℕ} {a : ℕ} (hq0 : q 0 = a) (h2 : 2 ≤ a)
    (hstep : ∀ i, i + 1 < m → q i + 2 ≤ q (i + 1)) :
    Real.log (ratio m q) ≤ ∑ j ∈ range m, 1 / ((a : ℝ) + 2 * j - 1) := by
  subst hq0
  have hle : ∀ j ∈ range m, (q 0 : ℝ) + 2 * j ≤ q j := fun j hj => by
    exact_mod_cast add_two_mul_le hstep j (mem_range.mp hj)
  have ha : (2 : ℝ) ≤ q 0 := by exact_mod_cast h2
  have hq : ∀ j ∈ range m, (1 : ℝ) < q j := fun j hj => by
    have h1 := hle j hj
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  rw [ratio_eq_prod hq, Real.log_prod fun j hj => (one_add_one_div_pos (hq j hj)).ne']
  refine sum_le_sum fun j hj => ?_
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog := Real.log_le_sub_one_of_pos (one_add_one_div_pos (hq j hj))
  have hmono : 1 / ((q j : ℝ) - 1) ≤ 1 / ((q 0 : ℝ) + 2 * j - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hle j hj])
  linarith

/-- `2 / x < ln x - ln (x - 2)` for `x > 2`: the area of one rectangle in Fig. 1 is less than
the integral of `1 / t` over `[x - 2, x]`. -/
theorem two_div_lt_log_sub_log {x : ℝ} (hx : 2 < x) :
    2 / x < Real.log x - Real.log (x - 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < (x - 2) / x := div_pos (by linarith) hx0
  have h2 : (x - 2) / x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hx0.ne']
    intro h
    linarith
  have h3 := Real.log_lt_sub_one_of_pos h1 h2
  rw [Real.log_div (sub_pos.mpr hx).ne' hx0.ne', sub_div, div_self hx0.ne'] at h3
  linarith

/-- The integral comparison of Section 3 (Fig. 1): for `a > 3` and `m ≥ 1`,
`∑_{j<m} 1 / (a + 2j - 1) < ½ ln (1 + 2m / (a - 3))`. -/
theorem sum_lt_half_log {a : ℝ} (ha : 3 < a) {m : ℕ} (hm : 0 < m) :
    ∑ j ∈ range m, 1 / (a + 2 * j - 1) < 1 / 2 * Real.log (1 + 2 * m / (a - 3)) := by
  have hterm : ∀ j ∈ range m, 2 * (1 / (a + 2 * j - 1)) <
      Real.log (a + 2 * ((j + 1 : ℕ) : ℝ) - 3) - Real.log (a + 2 * (j : ℝ) - 3) := by
    intro j _
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hx := two_div_lt_log_sub_log (x := a + 2 * j - 1) (by linarith)
    have e1 : a + 2 * ((j + 1 : ℕ) : ℝ) - 3 = a + 2 * j - 1 := by push_cast; ring
    have e2 : a + 2 * (j : ℝ) - 1 - 2 = a + 2 * j - 3 := by ring
    rw [e1, mul_one_div]
    rw [e2] at hx
    exact hx
  have hsum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne') hterm
  have tele := sum_range_sub (fun j : ℕ => Real.log (a + 2 * (j : ℝ) - 3)) m
  rw [tele, ← mul_sum, Nat.cast_zero, mul_zero, add_zero] at hsum
  have hpos : 0 < a - 3 := by linarith
  have hpos2 : 0 < a + 2 * (m : ℝ) - 3 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have key : Real.log (a + 2 * (m : ℝ) - 3) - Real.log (a - 3) =
      Real.log (1 + 2 * m / (a - 3)) := by
    rw [← Real.log_div hpos2.ne' hpos.ne', one_add_div hpos.ne']
    congr 1
    ring
  rw [key] at hsum
  linarith

/-- The algebra closing Sections 3 and 4: from `2 ln v < ln (1 + M / (a - 3))` deduce
`a < M / (v² - 1) + 3`. -/
theorem lt_div_sq_sub_one_add_three {v a M : ℝ} (ha : 3 < a) (hM : 0 ≤ M)
    (hv1 : 1 < v ^ 2) (h : 2 * Real.log v < Real.log (1 + M / (a - 3))) :
    a < M / (v ^ 2 - 1) + 3 := by
  have hpos : 0 < a - 3 := by linarith
  have hlog : Real.log (v ^ 2) < Real.log (1 + M / (a - 3)) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hMpos : 0 < 1 + M / (a - 3) := add_pos_of_pos_of_nonneg one_pos (div_nonneg hM hpos.le)
  have hlt := (Real.log_lt_log_iff (by linarith) hMpos).mp hlog
  have h1 : (v ^ 2 - 1) * (a - 3) < M := (lt_div_iff₀ hpos).mp (by linarith)
  have h2 : a - 3 < M / (v ^ 2 - 1) := by
    rw [lt_div_iff₀ (by linarith), mul_comm]
    exact h1
  linarith

/-- Sections 3 and 4: if `q` increases by at least `2` at each step, `q 0 = a > 3`, and
`0 < v < r` with `v² > 1`, then `a < 2m / (v² - 1) + 3`. -/
theorem lt_of_lt_ratio {m : ℕ} {q : ℕ → ℕ} {a : ℕ} (hq0 : q 0 = a) (hm : 0 < m) (h3 : 3 < a)
    (hstep : ∀ i, i + 1 < m → q i + 2 ≤ q (i + 1)) {v : ℝ} (hv : 0 < v) (hv1 : 1 < v ^ 2)
    (h : v < ratio m q) : (a : ℝ) < 2 * m / (v ^ 2 - 1) + 3 := by
  have ha : (3 : ℝ) < a := by exact_mod_cast h3
  have h1 := Real.log_lt_log hv h
  have h2 := log_ratio_le_sum hq0 (by omega) hstep
  have h4 := sum_lt_half_log ha hm
  refine lt_div_sq_sub_one_add_three ha (by positivity) hv1 ?_
  linarith

/-- Lemma of Section 2, Equation (6): `2^{1/k} - 1 > (log 2) / k` for every positive integer
`k`. -/
theorem log_two_div_lt_two_rpow_sub_one {k : ℕ} (hk : 0 < k) :
    Real.log 2 / k < (2 : ℝ) ^ ((1 : ℝ) / k) - 1 := by
  have hpos : 0 < Real.log 2 / k :=
    div_pos (Real.log_pos one_lt_two) (by exact_mod_cast hk)
  have h := Real.add_one_lt_exp hpos.ne'
  rw [Real.rpow_def_of_pos two_pos, mul_one_div]
  linarith

end Papers.arxiv_2612_18460
