/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Taylor expansions of `x^p (A log x + B)`

For `F_{p,A,B}(x) = x^p (A log x + B)` the `k`-th derivative is again of this form,
`F^{(k)} = F_{p−k, A φ_k(p), B φ_k(p) + A ψ_k(p)}` with the falling factorial `φ_k(p)` and its
`p`-derivative `ψ_k(p)`. We record Taylor's theorem at `d + h` (`|h| ≤ 1`, `d ≥ 2`) with a
remainder `O(d^{p−n−1}(1 + log d))`. This is the analytic input for the formal solutions of the
recurrence (1.14).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset

/-- `F_{p,A,B}(x) = x^p (A log x + B)`. -/
def logPowF (p A B x : ℝ) : ℝ := x ^ p * (A * Real.log x + B)

theorem logPowF_def (p A B x : ℝ) : logPowF p A B x = x ^ p * (A * Real.log x + B) := (rfl)

/-- The falling factorial `φ_k(p) = p (p−1) ⋯ (p−k+1)`, i.e. Mathlib's `descPochhammer`. -/
def fallF (p : ℝ) (k : ℕ) : ℝ := (descPochhammer ℝ k).eval p

theorem fallF_def (p : ℝ) (k : ℕ) : fallF p k = ∏ i ∈ range k, (p - i) :=
  descPochhammer_eval_eq_prod_range k p

/-- `ψ_k(p) = ∂_p φ_k(p)`, via `ψ_0 = 0`, `ψ_{k+1} = (p−k) ψ_k + φ_k`. -/
def fallD (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (p - k) * fallD p k + fallF p k

theorem fallD_zero (p : ℝ) : fallD p 0 = 0 := (rfl)

theorem fallD_succ (p : ℝ) (k : ℕ) : fallD p (k + 1) = (p - k) * fallD p k + fallF p k := (rfl)

private lemma lpt_hasDerivAt (q a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logPowF q a b) (logPowF (q - 1) (q * a) (q * b + a) x) x := by
  have hf : logPowF q a b = fun y => y ^ q * (a * Real.log y + b) :=
    funext (logPowF_def q a b)
  rw [hf]
  have h1 := Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.ne')
  have h2 := ((Real.hasDerivAt_log hx.ne').const_mul a).add_const b
  convert h1.mul h2 using 1
  rw [logPowF_def, Real.rpow_sub_one hx.ne']
  field_simp
  ring

private lemma lpt_contDiffAt (p A B : ℝ) {m : WithTop ℕ∞} {y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ m (logPowF p A B) y := by
  have hf : logPowF p A B = fun x => x ^ p * (A * Real.log x + B) :=
    funext (logPowF_def p A B)
  rw [hf]
  exact (Real.contDiffAt_rpow_const_of_ne hy.ne').mul
    ((contDiffAt_const.mul (Real.contDiffAt_log.mpr hy.ne')).add contDiffAt_const)

private lemma lpt_rpow_le (q : ℝ) {d ξ : ℝ} (hd : 0 < d) (h1 : d / 2 ≤ ξ) (h2 : ξ ≤ 2 * d) :
    ξ ^ q ≤ 2 ^ |q| * d ^ q := by
  rcases le_or_gt 0 q with hq | hq
  · calc ξ ^ q ≤ (2 * d) ^ q := Real.rpow_le_rpow (by linarith) h2 hq
      _ = 2 ^ q * d ^ q := Real.mul_rpow (by norm_num) hd.le
      _ ≤ 2 ^ |q| * d ^ q := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self q)) (by positivity)
  · calc ξ ^ q ≤ (d / 2) ^ q := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hq.le
      _ = 2 ^ |q| * d ^ q := by
        rw [Real.div_rpow hd.le (by norm_num), abs_of_neg hq, Real.rpow_neg (by norm_num)]
        ring

private lemma lpt_log_bound (a b : ℝ) {d ξ : ℝ} (hd : 2 ≤ d) (h1 : 1 ≤ ξ) (h2 : ξ ≤ 2 * d) :
    |a * Real.log ξ + b| ≤ (|a| + |b|) * (1 + Real.log d) := by
  have hl0 : 0 ≤ Real.log ξ := Real.log_nonneg h1
  have hld : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hl2 : Real.log ξ ≤ Real.log 2 + Real.log d := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) h2
  have h22 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  calc |a * Real.log ξ + b| ≤ |a * Real.log ξ| + |b| := abs_add_le _ _
    _ = |a| * Real.log ξ + |b| := by rw [abs_mul, abs_of_nonneg hl0]
    _ ≤ |a| * (1 + Real.log d) + |b| * (1 + Real.log d) := by
        have ha := abs_nonneg a
        have hb := abs_nonneg b
        nlinarith
    _ = (|a| + |b|) * (1 + Real.log d) := by ring

/-- The iterated derivatives of `F_{p,A,B}` on `(0, ∞)`. -/
theorem iteratedDeriv_logPowF (p A B : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (logPowF p A B) x =
      logPowF (p - k) (A * fallF p k) (B * fallF p k + A * fallD p k) x := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, fallF_def, range_zero, prod_empty,
      mul_one, fallD_zero, mul_zero, add_zero]
  | succ k ih =>
    have hev : iteratedDeriv k (logPowF p A B) =ᶠ[nhds x]
        logPowF (p - k) (A * fallF p k) (B * fallF p k + A * fallD p k) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq, (lpt_hasDerivAt _ _ _ hx).deriv]
    have he : p - ((k + 1 : ℕ) : ℝ) = p - k - 1 := by push_cast; ring
    rw [he, fallD_succ, fallF_def p (k + 1), prod_range_succ, ← fallF_def]
    simp only [logPowF_def]
    ring

/-- The Lagrange remainder bound: for `ξ ∈ (d − 1, d + 1)` and `|h| ≤ 1`,
`ξ^q |a log ξ + b| |h|^{n+1}/(n+1)! ≤ 2^{|q|} (|a| + |b|) d^q (1 + log d)`. -/
private lemma lpt_remainder_le (q a b : ℝ) (n : ℕ) {d h ξ : ℝ} (hd : 2 ≤ d) (hh : |h| ≤ 1)
    (hξ1 : d - 1 < ξ) (hξ2 : ξ < d + 1) :
    ξ ^ q * |a * Real.log ξ + b| * |h| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      2 ^ |q| * (|a| + |b|) * d ^ q * (1 + Real.log d) := by
  have hd0 : 0 < d := by linarith
  have hlog : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)]
  have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : |h| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
  have hr := lpt_rpow_le q hd0 (ξ := ξ) (by linarith) (by linarith)
  have hl := lpt_log_bound a b hd (ξ := ξ) (by linarith) (by linarith)
  calc ξ ^ q * |a * Real.log ξ + b| * |h| ^ (n + 1) / ((n + 1).factorial : ℝ)
      ≤ ξ ^ q * |a * Real.log ξ + b| * 1 / 1 := by
        have hX : 0 ≤ ξ ^ q * |a * Real.log ξ + b| :=
          mul_nonneg (Real.rpow_nonneg (by linarith) q) (abs_nonneg _)
        gcongr
    _ ≤ (2 ^ |q| * d ^ q) * ((|a| + |b|) * (1 + Real.log d)) := by
        rw [mul_one, div_one]
        exact mul_le_mul hr hl (abs_nonneg _) (by positivity)
    _ = 2 ^ |q| * (|a| + |b|) * d ^ q * (1 + Real.log d) := by ring

/-- **Taylor's theorem** for `F_{p,A,B}` at `d + h`, `|h| ≤ 1`, `d ≥ 2`, to order `n`. -/
theorem logPowF_taylor (p A B : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d h : ℝ, 2 ≤ d → |h| ≤ 1 →
      |logPowF p A B (d + h) - ∑ k ∈ range (n + 1), h ^ k / (k.factorial : ℝ) *
          logPowF (p - k) (A * fallF p k) (B * fallF p k + A * fallD p k) d| ≤
        C * d ^ (p - ((n + 1 : ℕ) : ℝ)) * (1 + Real.log d) := by
  set q : ℝ := p - ((n + 1 : ℕ) : ℝ) with hq
  set a : ℝ := A * fallF p (n + 1) with ha
  set b : ℝ := B * fallF p (n + 1) + A * fallD p (n + 1) with hb
  refine ⟨2 ^ |q| * (|a| + |b|), by positivity, ?_⟩
  intro d h hd hh
  have hd0 : 0 < d := by linarith
  have hlog : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)]
  obtain ⟨hh1, hh2⟩ := abs_le.mp hh
  rcases eq_or_ne h 0 with rfl | h0
  · rw [sum_range_succ', sum_eq_zero (fun k _ => by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
      sub_zero, fallF_def, range_zero, prod_empty, mul_one, fallD_zero, mul_zero, add_zero,
      zero_add, sub_self, abs_zero]
    positivity
  have hne : d ≠ d + h := fun e => h0 (by linarith)
  have hcd : ContDiffOn ℝ (n + 1) (logPowF p A B) (Set.uIcc d (d + h)) := by
    intro y hy
    obtain ⟨hy1, -⟩ := hy
    have : d - 1 ≤ y := le_trans (le_inf (by linarith) (by linarith)) hy1
    exact (lpt_contDiffAt p A B (by linarith)).contDiffWithinAt
  obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
  obtain ⟨hξl, hξr⟩ := hξ
  have hξ1 : d - 1 < ξ := lt_of_le_of_lt (le_inf (by linarith) (by linarith)) hξl
  have hξ2 : ξ < d + 1 := lt_of_lt_of_le hξr (sup_le (by linarith) (by linarith))
  have hsum : taylorWithinEval (logPowF p A B) n (Set.uIcc d (d + h)) d (d + h) =
      ∑ k ∈ range (n + 1), h ^ k / (k.factorial : ℝ) *
        logPowF (p - k) (A * fallF p k) (B * fallF p k + A * fallD p k) d := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) (lpt_contDiffAt p A B hd0)
      Set.left_mem_uIcc, iteratedDeriv_logPowF p A B k hd0, smul_eq_mul, add_sub_cancel_left]
    ring
  rw [← hsum, heq, iteratedDeriv_logPowF p A B (n + 1) (by linarith), ← hq, ← ha, ← hb,
    logPowF_def, add_sub_cancel_left, abs_div, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) q)]
  exact lpt_remainder_le q a b n hd hh hξ1 hξ2

end Papers.arxiv_2609_07802
