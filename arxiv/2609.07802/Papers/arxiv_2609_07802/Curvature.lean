/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Binomial

/-!
# The curvature function `φ(t) = (1+t)^{3/2} + (1−t)^{3/2} − 2 − 3t²/4`

Power-series facts behind Lemma 6, the positivity of the bracket in (4.1), and the lower
bound `q_{d−1} > 3/(64 d^{5/2})` from the upper-bound part of the proof of Theorem 1:

* `phi t = Σ_n C(3/2, n+4) (t^{n+4} + (−t)^{n+4})` for `|t| < 1`, with nonnegative terms when
  `t > 0`;
* `3t⁴/64 < φ(t)` for `0 < t < 1`;
* (4.6): `64 φ(t)/(3t⁴) < −log(1−t)/(t(1+t/2))` for `0 < t < 1`, by coefficientwise
  comparison of the two power series.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Polynomial

/-- `φ(t) = (1+t)^{3/2} + (1−t)^{3/2} − 2 − 3t²/4`. -/
def phi (t : ℝ) : ℝ :=
  (1 + t) ^ ((3 : ℝ) / 2) + (1 - t) ^ ((3 : ℝ) / 2) - 2 - 3 / 4 * t ^ 2

theorem phi_def (t : ℝ) :
    phi t = (1 + t) ^ ((3 : ℝ) / 2) + (1 - t) ^ ((3 : ℝ) / 2) - 2 - 3 / 4 * t ^ 2 := (rfl)

/-- The binomial coefficients `C(3/2, n)`. -/
def bc (n : ℕ) : ℝ := Ring.choose ((3 : ℝ) / 2) n

theorem choose_succ_eq (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, smeval_mul,
    smeval_sub, smeval_X, smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_one, pow_zero, nsmul_eq_mul,
    mul_one]
  push_cast
  field_simp

theorem bc_succ (n : ℕ) : bc (n + 1) = bc n * (3 / 2 - n) / (n + 1) := choose_succ_eq _ n

theorem bc_zero : bc 0 = 1 := Ring.choose_zero_right _
theorem bc_one : bc 1 = 3 / 2 := by rw [bc_succ, bc_zero]; norm_num
theorem bc_two : bc 2 = 3 / 8 := by rw [bc_succ, bc_one]; norm_num
theorem bc_three : bc 3 = -1 / 16 := by rw [bc_succ, bc_two]; norm_num
theorem bc_four : bc 4 = 3 / 128 := by rw [bc_succ, bc_three]; norm_num

/-- Two-step recursion for even-shifted coefficients. -/
theorem bc_add_two (n : ℕ) :
    bc (n + 2) = bc n * ((3 / 2 - n) * (3 / 2 - (n + 1))) / ((n + 1) * (n + 2)) := by
  rw [bc_succ, bc_succ]
  push_cast
  field_simp
  ring

theorem bc_even_pos (j : ℕ) : 0 < bc (2 * j + 4) := by
  induction j with
  | zero => rw [bc_four]; norm_num
  | succ j ih =>
    rw [show 2 * (j + 1) + 4 = (2 * j + 4) + 2 by ring, bc_add_two]
    have h1 : (3 / 2 - ((2 * j + 4 : ℕ) : ℝ)) < 0 := by
      push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
    have h2 : (3 / 2 - (((2 * j + 4 : ℕ) : ℝ) + 1)) < 0 := by
      push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
    have : 0 < (3 / 2 - ((2 * j + 4 : ℕ) : ℝ)) * (3 / 2 - (((2 * j + 4 : ℕ) : ℝ) + 1)) :=
      mul_pos_of_neg_of_neg h1 h2
    positivity

/-- Binomial series for `(1+y)^{3/2}`, `|y| < 1`. -/
theorem hasSum_one_add_rpow {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n ↦ bc n * y ^ n) ((1 + y) ^ ((3 : ℝ) / 2)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (3 : ℝ) / 2)).hasSum
    (y := y) (by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_lt_one.mpr hy)
  convert h using 2 with n
  · rw [bc, binomialSeries_apply, List.prod_ofFn, Fin.prod_const, smul_eq_mul]
  · simp

/-- The series of `φ`. -/
theorem hasSum_phi {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n ↦ bc (n + 4) * (t ^ (n + 4) + (-t) ^ (n + 4))) (phi t) := by
  have h1 := hasSum_one_add_rpow ht
  have h2 := hasSum_one_add_rpow (y := -t) (by rwa [abs_neg])
  have h := h1.add h2
  simp only [← mul_add] at h
  rw [← hasSum_nat_add_iff' 4] at h
  convert h using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc_zero, bc_one, bc_two, bc_three,
    phi_def, sub_eq_add_neg (1 : ℝ) t]
  ring

theorem phi_term_nonneg {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 ≤ bc (n + 4) * (t ^ (n + 4) + (-t) ^ (n + 4)) := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hpos := bc_even_pos j
    rw [show j + j + 4 = 2 * j + 4 by ring]
    have : (-t) ^ (2 * j + 4) = t ^ (2 * j + 4) := Even.neg_pow ⟨j + 2, by ring⟩ t
    rw [this]; positivity
  · have : (-t) ^ (2 * j + 1 + 4) = -t ^ (2 * j + 1 + 4) := Odd.neg_pow ⟨j + 2, by ring⟩ t
    rw [this]; simp

/-- `3t⁴/64 < φ(t)` for `0 < t < 1`. -/
theorem lt_phi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 3 * t ^ 4 / 64 < phi t := by
  have hs := hasSum_phi (t := t) (by rw [abs_lt]; constructor <;> linarith)
  have hf : HasSum (fun n : ℕ ↦ if n = 0 then 3 * t ^ 4 / 64 else 0) (3 * t ^ 4 / 64) :=
    hasSum_ite_eq 0 _
  refine hasSum_lt (f := fun n : ℕ ↦ if n = 0 then 3 * t ^ 4 / 64 else 0) (i := 2) ?_ ?_ hf hs
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp only
      simp only [↓reduceIte, zero_add, bc_four]
      have : (-t) ^ 4 = t ^ 4 := Even.neg_pow ⟨2, rfl⟩ t
      rw [this]; linarith
    · dsimp only
      simp only [hn.ne', ↓reduceIte]; exact phi_term_nonneg ht0 n
  · simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have := bc_even_pos 1
    have h6 : (-t) ^ (2 + 4) = t ^ (2 + 4) := Even.neg_pow ⟨3, rfl⟩ t
    rw [h6]
    norm_num at this ⊢
    positivity

theorem phi_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < phi t :=
  lt_trans (by positivity) (lt_phi ht0 ht1)

/-! ### The right-hand side series of (4.6) -/

/-- Coefficients `a_m = Σ_{k≤m} (−1/2)^{m−k}/(k+1)` of `−log(1−t)/(t(1+t/2))`. -/
def acoef (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), 1 / ((k : ℝ) + 1) * (-1 / 2) ^ (m - k)

theorem acoef_zero : acoef 0 = 1 := by simp [acoef]

theorem acoef_succ (m : ℕ) : acoef (m + 1) = 1 / ((m : ℝ) + 2) - acoef m / 2 := by
  have hs : ∑ k ∈ range (m + 1), 1 / ((k : ℝ) + 1) * (-1 / 2) ^ (m + 1 - k) =
      ∑ k ∈ range (m + 1), -(1 / ((k : ℝ) + 1) * (-1 / 2) ^ (m - k) / 2) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
    ring
  simp only [acoef]
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, hs, sum_neg_distrib, ← sum_div]
  push_cast
  ring

theorem acoef_bounds (m : ℕ) : 0 ≤ acoef m ∧ acoef m ≤ 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => rw [acoef_zero]; norm_num
  | succ m ih =>
    rw [acoef_succ]
    obtain ⟨h0, h1⟩ := ih
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    constructor
    · have : 1 / ((m : ℝ) + 1) / 2 ≤ 1 / ((m : ℝ) + 2) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · have : 1 / ((m : ℝ) + 2) = 1 / ((m : ℝ) + 1 + 1) := by ring
      linarith

theorem acoef_two : acoef 2 = 1 / 3 := by
  rw [acoef_succ, acoef_succ, acoef_zero]; norm_num

theorem acoef_four : acoef 4 = 19 / 120 := by
  rw [acoef_succ, acoef_succ, acoef_two]; norm_num

private theorem acoef_step (x A : ℝ) (hx : 0 ≤ x) (hA : 1 / (3 * (x + 1)) ≤ A) :
    1 / (3 * (x + 1 + 1)) ≤ 1 / (2 * x + 1 + 2) - (1 / (2 * x + 2) - A / 2) / 2 := by
  have h1 : 1 / (2 * x + 1 + 2) - (1 / (2 * x + 2) - A / 2) / 2 =
      (1 / (2 * x + 3) - 1 / (6 * (x + 1))) + (A - 1 / (3 * (x + 1))) / 4 := by
    field_simp; ring
  have h2 : 1 / (2 * x + 3) - 1 / (6 * (x + 1)) - 1 / (3 * (x + 1 + 1)) =
      x / (6 * (2 * x + 3) * (x + 1) * (x + 2)) := by
    field_simp; ring
  have h3 : 0 ≤ x / (6 * (2 * x + 3) * (x + 1) * (x + 2)) := by positivity
  rw [h1]; linarith

/-- `a_{2j} ≥ 1/(3(j+1))`. -/
theorem acoef_even_ge (j : ℕ) : 1 / (3 * ((j : ℝ) + 1)) ≤ acoef (2 * j) := by
  induction j with
  | zero => rw [acoef_zero]; norm_num
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, acoef_succ, acoef_succ]
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    push_cast at ih ⊢
    exact acoef_step j _ hj ih

/-- The series of the right-hand side of (4.6). -/
theorem hasSum_rhs {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun m ↦ acoef m * t ^ m) (-Real.log (1 - t) / (t * (1 + t / 2))) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := t)
    (by rw [abs_lt]; constructor <;> linarith)
  have hf : HasSum (fun k : ℕ ↦ t ^ k / ((k : ℝ) + 1)) (-Real.log (1 - t) / t) := by
    have := hlog.div_const t
    convert this using 1
    funext k; field_simp; ring
  have hgeo : |(-t / 2)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hg : HasSum (fun i : ℕ ↦ (-t / 2) ^ i) (1 / (1 + t / 2)) := by
    have := hasSum_geometric_of_abs_lt_one hgeo
    convert this using 1; rw [one_div]; congr 1; ring
  have hfn : Summable fun k : ℕ ↦ ‖t ^ k / ((k : ℝ) + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one ht0.le ht1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
  have hgn : Summable fun i : ℕ ↦ ‖(-t / 2) ^ i‖ := by
    simp_rw [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) (by rwa [Real.norm_eq_abs])
  have h := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at h
  convert h using 1
  · funext m
    rw [acoef, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show t ^ m = t ^ k * t ^ (m - k) by rw [← pow_add]; congr 1; omega,
      show (-t / 2) ^ (m - k) = (-1 / 2) ^ (m - k) * t ^ (m - k) by rw [← mul_pow]; ring_nf]
    ring
  · rw [div_mul_div_comm, mul_one]

/-- `λ_j := (128/3) C(3/2, 2j+4)` satisfies `λ_j < 1/(3(j+1))` for `j ≥ 3`. -/
theorem lam_lt (j : ℕ) (hj : 3 ≤ j) : 128 / 3 * bc (2 * j + 4) < 1 / (3 * ((j : ℝ) + 1)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show 2 * 3 + 4 = 4 + 2 + 2 + 2 by rfl, bc_add_two, bc_add_two, bc_add_two, bc_four]
    norm_num
  | succ j hj ih =>
    rw [show 2 * (j + 1) + 4 = (2 * j + 4) + 2 by ring, bc_add_two]
    have hpos := bc_even_pos j
    have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at ih ⊢
    set b := bc (2 * j + 4)
    have hratio : ((3 / 2 - (2 * (j : ℝ) + 4)) * (3 / 2 - (2 * (j : ℝ) + 4 + 1))) /
        ((2 * (j : ℝ) + 4 + 1) * (2 * (j : ℝ) + 4 + 2)) < ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have : 128 / 3 * (b * ((3 / 2 - (2 * (j : ℝ) + 4)) * (3 / 2 - (2 * (j : ℝ) + 4 + 1))) /
        ((2 * (j : ℝ) + 4 + 1) * (2 * (j : ℝ) + 4 + 2))) =
        (128 / 3 * b) * (((3 / 2 - (2 * (j : ℝ) + 4)) * (3 / 2 - (2 * (j : ℝ) + 4 + 1))) /
        ((2 * (j : ℝ) + 4 + 1) * (2 * (j : ℝ) + 4 + 2))) := by ring
    rw [this]
    have hb : 0 < 128 / 3 * b := by positivity
    calc (128 / 3 * b) * (((3 / 2 - (2 * (j : ℝ) + 4)) * (3 / 2 - (2 * (j : ℝ) + 4 + 1))) /
          ((2 * (j : ℝ) + 4 + 1) * (2 * (j : ℝ) + 4 + 2)))
        < (128 / 3 * b) * (((j : ℝ) + 1) / ((j : ℝ) + 2)) := mul_lt_mul_of_pos_left hratio hb
      _ ≤ 1 / (3 * ((j : ℝ) + 1)) * (((j : ℝ) + 1) / ((j : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right ih.le (by positivity)
      _ = 1 / (3 * ((j : ℝ) + 1 + 1)) := by field_simp; ring

/-- Coefficients of the left-hand side of (4.6). -/
def ecoef (n : ℕ) : ℝ := 64 / 3 * bc (n + 4) * (1 + (-1) ^ n)

theorem ecoef_le_acoef (n : ℕ) : ecoef n ≤ acoef n := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [ecoef, show j + j = 2 * j by ring, pow_mul, neg_one_sq, one_pow]
    rcases lt_or_ge j 3 with hj | hj
    · interval_cases j
      · rw [bc_four, acoef_zero]; norm_num
      · rw [show 2 * 1 + 4 = 4 + 2 by rfl, bc_add_two, bc_four, acoef_two]; norm_num
      · rw [show 2 * 2 = 4 by rfl, show 4 + 4 = 4 + 2 + 2 by rfl, bc_add_two, bc_add_two, bc_four,
          acoef_four]
        norm_num
    · have h1 := lam_lt j hj
      have h2 := acoef_even_ge j
      linarith
  · rw [ecoef, pow_succ, pow_mul, neg_one_sq, one_pow]
    simp only [mul_neg, mul_one, add_neg_cancel, mul_zero]
    exact (acoef_bounds _).left

/-- The series of the left-hand side of (4.6). -/
theorem hasSum_lhs {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun n ↦ ecoef n * t ^ n) (64 / (3 * t ^ 4) * phi t) := by
  have h := (hasSum_phi (t := t) (by rw [abs_lt]; constructor <;> linarith)).mul_left
    (64 / (3 * t ^ 4))
  convert h using 1
  funext n
  rw [ecoef, neg_pow t, pow_add, pow_add]
  have : t ^ 4 ≠ 0 := by positivity
  field_simp

/-- **(4.6)**: `64 φ(t)/(3t⁴) < −log(1−t)/(t(1+t/2))` for `0 < t < 1`. -/
theorem curvature_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    64 / (3 * t ^ 4) * phi t < -Real.log (1 - t) / (t * (1 + t / 2)) := by
  refine hasSum_lt (i := 2) (fun n ↦ ?_) ?_ (hasSum_lhs ht0 ht1) (hasSum_rhs ht0 ht1)
  · exact mul_le_mul_of_nonneg_right (ecoef_le_acoef n) (by positivity)
  · refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [ecoef, acoef_two, show (2 : ℕ) + 4 = 4 + 2 by rfl, bc_add_two, bc_four]
    norm_num

end Papers.arxiv_2609_07802
