module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic separation for the WSK lower bound

The stationary mean of the edge statistic in Section 5 has denominator `q.choose 2`.
For `q ≥ 3`, this denominator has an odd factor, which gives the separation in (44).
-/

namespace Papers.arxiv_2607_10119

public section

private theorem two_dvd_of_dvd_two_pow {m k : ℕ} (hm : 1 < m) (hd : m ∣ 2 ^ k) : 2 ∣ m := by
  obtain ⟨i, _, rfl⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hd
  cases i with
  | zero => simp at hm
  | succ i =>
    refine ⟨2 ^ i, ?_⟩
    rw [pow_succ, Nat.mul_comm]

/-- The number of unordered color pairs does not divide a power of two when there are
at least three colors. -/
theorem choose_two_not_dvd_two_pow (q t : ℕ) (hq : 3 ≤ q) : ¬ q.choose 2 ∣ 2 ^ t := by
  intro hd
  obtain ⟨k, _, hk⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hd
  have hp : 2 ^ (k + 1) = q * (q - 1) := by
    rw [pow_succ, ← hk, Nat.choose_two_right, Nat.div_mul_cancel q.even_mul_pred_self.two_dvd]
  have hq_dvd : q ∣ 2 ^ (k + 1) := ⟨q - 1, hp⟩
  have hpred_dvd : q - 1 ∣ 2 ^ (k + 1) := ⟨q, hp.trans (Nat.mul_comm _ _)⟩
  have he := two_dvd_of_dvd_two_pow (by omega) hq_dvd
  have he_pred := two_dvd_of_dvd_two_pow (by omega) hpred_dvd
  omega

/-- Equation (44) for a statistic whose conditional mean is dyadic at time `t`. -/
theorem choose_two_dyadic_gap (q t : ℕ) (hq : 3 ≤ q) (m : ℝ)
    (hdyadic : ∃ z : ℤ, (2 : ℝ) ^ t * m = z) :
    1 / ((2 : ℝ) ^ t * (q.choose 2 : ℝ)) ≤ |m - 1 / (q.choose 2 : ℝ)| := by
  obtain ⟨z, hz⟩ := hdyadic
  let b : ℝ := q.choose 2
  have hb : 0 < b := by
    change (0 : ℝ) < (q.choose 2 : ℝ)
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ q)
  have ht : 0 < (2 : ℝ) ^ t := by positivity
  have hne : z * (q.choose 2 : ℤ) - (2 : ℤ) ^ t ≠ 0 := by
    intro h
    have hd : (q.choose 2 : ℤ) ∣ (2 : ℤ) ^ t :=
      ⟨z, (sub_eq_zero.mp h).symm.trans (mul_comm _ _)⟩
    exact choose_two_not_dvd_two_pow q t hq (by exact_mod_cast hd)
  have hsep : (1 : ℝ) ≤ |(z : ℝ) * b - (2 : ℝ) ^ t| := by
    change (1 : ℝ) ≤ |(z : ℝ) * (q.choose 2 : ℝ) - (2 : ℝ) ^ t|
    exact_mod_cast Int.one_le_abs hne
  have hrec : 1 / b * ((2 : ℝ) ^ t * b) = (2 : ℝ) ^ t := by
    field_simp
  apply (div_le_iff₀ (mul_pos ht hb)).mpr
  calc
    1 ≤ |(z : ℝ) * b - (2 : ℝ) ^ t| := hsep
    _ = |(m - 1 / b) * ((2 : ℝ) ^ t * b)| := by
      congr 1
      rw [sub_mul, hrec, ← hz]
      ring
    _ = |m - 1 / b| * ((2 : ℝ) ^ t * b) := by
      rw [abs_mul, abs_of_pos (mul_pos ht hb)]

end

end Papers.arxiv_2607_10119
