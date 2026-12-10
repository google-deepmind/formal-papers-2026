/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.LogPowTaylor
public import Papers.arxiv_2609_07802.BoxSum
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2609_07802.Common

/-!
# Formal solutions of the recurrence (1.14)

We consider `Φ_K(x) = Σ_{j≤K} x^{3/2−2j} (P_j log x + Q_j)` and show that if the coefficients
satisfy the triangular system `FormalEq P Q m` for `m ≤ K` (the vanishing of the coefficients of
`x^{3/2} x^{−2(m+1)}` and `x^{3/2} x^{−2(m+1)} log x` in
`Φ_K(x+1) − (2 + 3/(4x²)) Φ_K(x) + Φ_K(x−1)`), then this residual is `O(x^{−2K−1})`.
This is the "Taylor expansion of the recurrence operator" step (5.12)–(5.14) of the paper. The
system is solvable for all `m`, with `Q_0` and `Q_1` free and `P_0 = 0`, `P_1 = 3Q_0/128`
(the resonances at `m = 0, 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset

/-- The exponents `p_j = 3/2 − 2j`. -/
def pE (j : ℕ) : ℝ := 3 / 2 - 2 * (j : ℝ)

theorem pE_def (j : ℕ) : pE j = 3 / 2 - 2 * (j : ℝ) := (rfl)

/-- Log-coefficient of the `k`-th derivative of `x^{p_j}(P_j log x + Q_j)`. -/
def aL (P : ℕ → ℝ) (j k : ℕ) : ℝ := P j * fallF (pE j) k

/-- Constant coefficient of the `k`-th derivative of `x^{p_j}(P_j log x + Q_j)`. -/
def aC (P Q : ℕ → ℝ) (j k : ℕ) : ℝ := Q j * fallF (pE j) k + P j * fallD (pE j) k

/-- Coefficient of `x^{3/2} x^{−2(j+i+1)} log x` in the residual from the term `j`. -/
def cL (P : ℕ → ℝ) (j i : ℕ) : ℝ :=
  2 / ((2 * i + 2).factorial : ℝ) * aL P j (2 * i + 2) - if i = 0 then 3 / 4 * P j else 0

/-- Coefficient of `x^{3/2} x^{−2(j+i+1)}` in the residual from the term `j`. -/
def cC (P Q : ℕ → ℝ) (j i : ℕ) : ℝ :=
  2 / ((2 * i + 2).factorial : ℝ) * aC P Q j (2 * i + 2) - if i = 0 then 3 / 4 * Q j else 0

/-- The triangular system at order `m`. -/
def FormalEq (P Q : ℕ → ℝ) (m : ℕ) : Prop :=
  ∑ j ∈ range (m + 1), cL P j (m - j) = 0 ∧ ∑ j ∈ range (m + 1), cC P Q j (m - j) = 0

/-- The truncated formal solution `Φ_K`. -/
def PhiK (P Q : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K + 1), logPowF (pE j) (P j) (Q j) x

theorem PhiK_def (P Q : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    PhiK P Q K x = ∑ j ∈ range (K + 1), logPowF (pE j) (P j) (Q j) x := (rfl)

/-! ### Small computations -/

theorem fallF_zero (p : ℝ) : fallF p 0 = 1 := by simp [fallF_def]

theorem fallF_two (p : ℝ) : fallF p 2 = p * (p - 1) := by
  simp [fallF_def, prod_range_succ]

theorem fallD_two (p : ℝ) : fallD p 2 = 2 * p - 1 := by
  have h1 : fallF p 1 = p := by simp [fallF_def]
  rw [fallD_succ, fallD_succ, fallD_zero, fallF_zero, h1]
  push_cast
  ring

theorem cL_zero (P : ℕ → ℝ) (m : ℕ) : cL P m 0 = 4 * m * (m - 1) * P m := by
  rw [cL, aL, fallF_two, pE_def, ite_eq_left rfl, mul_zero, zero_add, Nat.factorial_two]
  push_cast
  ring

theorem cC_zero (P Q : ℕ → ℝ) (m : ℕ) :
    cC P Q m 0 = 4 * m * (m - 1) * Q m + (2 * pE m - 1) * P m := by
  rw [cC, aC, fallF_two, fallD_two, pE_def, ite_eq_left rfl, mul_zero, zero_add,
    Nat.factorial_two]
  push_cast
  ring

theorem cL_congr {P P' : ℕ → ℝ} {j : ℕ} (h : P j = P' j) (i : ℕ) : cL P j i = cL P' j i := by
  rw [cL, cL, aL, aL, h]

theorem cC_congr {P P' Q Q' : ℕ → ℝ} {j : ℕ} (h : P j = P' j) (h' : Q j = Q' j) (i : ℕ) :
    cC P Q j i = cC P' Q' j i := by
  rw [cC, cC, aC, aC, h, h']

/-- The even part of the two Taylor sums at `±1`. -/
theorem sum_even_taylor (M : ℕ) (G : ℕ → ℝ) :
    ∑ k ∈ range (2 * M + 3), ((1 : ℝ) ^ k / (k.factorial : ℝ) * G k +
        (-1 : ℝ) ^ k / (k.factorial : ℝ) * G k) =
      2 * G 0 + ∑ i ∈ range (M + 1), 2 / ((2 * i + 2).factorial : ℝ) * G (2 * i + 2) := by
  induction M with
  | zero =>
    simp only [mul_zero, zero_add, one_pow, one_div, sum_range_succ, range_one, sum_singleton,
      Nat.factorial, Nat.cast_one, inv_one, one_mul, pow_zero, ne_eq, one_ne_zero,
      not_false_eq_true, div_self, Nat.succ_eq_add_one, mul_one, pow_one, div_one, neg_mul,
      add_neg_cancel, add_zero, Nat.reduceAdd, Nat.cast_ofNat, even_two, Even.neg_pow,
      Nat.cast_mul, Nat.cast_add, CharP.cast_eq_zero]
    ring
  | succ M ih =>
    rw [show 2 * (M + 1) + 3 = 2 * M + 3 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i ↦ 2 / ((2 * i + 2).factorial : ℝ) * G (2 * i + 2)) (M + 1)]
    have h1 : (-1 : ℝ) ^ (2 * M + 3) = -1 := by
      rw [pow_succ, pow_add, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * M + 3 + 1) = 1 := by
      rw [pow_succ, h1]; norm_num
    rw [h1, h2, show 2 * M + 3 + 1 = 2 * (M + 1) + 2 by ring]
    simp only [one_pow]
    ring

/-- `d^{p_j − (2i+2)} = d^{3/2} (d^{−2})^{j+i+1}`. -/
theorem rpow_pE_sub {d : ℝ} (hd : 0 < d) (j i : ℕ) :
    d ^ (pE j - ((2 * i + 2 : ℕ) : ℝ)) = d ^ ((3 : ℝ) / 2) * ((d ^ 2)⁻¹) ^ (j + i + 1) := by
  rw [show pE j - ((2 * i + 2 : ℕ) : ℝ) = 3 / 2 - ((2 * (j + i + 1) : ℕ) : ℝ) by
    rw [pE_def]; push_cast; ring, Real.rpow_sub hd, Real.rpow_natCast, pow_mul, inv_pow,
    div_eq_mul_inv]

/-- `d^{p_j} = d^{3/2} (d^{−2})^j`. -/
theorem rpow_pE {d : ℝ} (hd : 0 < d) (j : ℕ) :
    d ^ pE j = d ^ ((3 : ℝ) / 2) * ((d ^ 2)⁻¹) ^ j := by
  rw [show pE j = 3 / 2 - ((2 * j : ℕ) : ℝ) by rw [pE_def]; push_cast; ring, Real.rpow_sub hd,
    Real.rpow_natCast, pow_mul, inv_pow, div_eq_mul_inv]

theorem PhiK_eq {P Q : ℕ → ℝ} {K : ℕ} {d : ℝ} (hd : 0 < d) :
    PhiK P Q K d = d ^ ((3 : ℝ) / 2) *
      ∑ j ∈ range (K + 1), ((d ^ 2)⁻¹) ^ j * (P j * Real.log d + Q j) := by
  rw [PhiK_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [logPowF_def, rpow_pE hd]
  ring

/-- The derivative terms `F_{jk}(d)`. -/
def derivTerm (P Q : ℕ → ℝ) (j k : ℕ) (d : ℝ) : ℝ :=
  logPowF (pE j - k) (P j * fallF (pE j) k) (Q j * fallF (pE j) k + P j * fallD (pE j) k) d

theorem derivTerm_zero (P Q : ℕ → ℝ) (j : ℕ) (d : ℝ) :
    derivTerm P Q j 0 d = logPowF (pE j) (P j) (Q j) d := by
  simp [derivTerm, fallF_zero, fallD_zero]

/-- The main part of the residual for one term `j`. -/
theorem residual_main_j (P Q : ℕ → ℝ) (K j : ℕ) {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ range (2 * K + 2 + 1), ((1 : ℝ) ^ k / (k.factorial : ℝ) * derivTerm P Q j k d +
        (-1 : ℝ) ^ k / (k.factorial : ℝ) * derivTerm P Q j k d) -
      (2 + 3 / (4 * d ^ 2)) * logPowF (pE j) (P j) (Q j) d =
    d ^ ((3 : ℝ) / 2) * (d ^ 2)⁻¹ * ∑ i ∈ range (K + 1),
      (cL P j i * Real.log d + cC P Q j i) * ((d ^ 2)⁻¹) ^ (1 * j + i) := by
  rw [show 2 * K + 2 + 1 = 2 * K + 3 by ring, sum_even_taylor, derivTerm_zero]
  have hT : ∀ i ∈ range (K + 1), 2 / ((2 * i + 2).factorial : ℝ) * derivTerm P Q j (2 * i + 2) d =
      d ^ ((3 : ℝ) / 2) * (d ^ 2)⁻¹ * ((2 / ((2 * i + 2).factorial : ℝ) * aL P j (2 * i + 2) *
        Real.log d + 2 / ((2 * i + 2).factorial : ℝ) * aC P Q j (2 * i + 2)) *
          ((d ^ 2)⁻¹) ^ (1 * j + i)) := by
    intro i _
    rw [derivTerm, logPowF_def, rpow_pE_sub hd, aL, aC]
    ring
  rw [sum_congr rfl hT, ← mul_sum]
  have hite : ∀ i ∈ range (K + 1),
      (cL P j i * Real.log d + cC P Q j i) * ((d ^ 2)⁻¹) ^ (1 * j + i) =
      (2 / ((2 * i + 2).factorial : ℝ) * aL P j (2 * i + 2) * Real.log d +
        2 / ((2 * i + 2).factorial : ℝ) * aC P Q j (2 * i + 2)) * ((d ^ 2)⁻¹) ^ (1 * j + i) -
      if i = 0 then (3 / 4 * P j * Real.log d + 3 / 4 * Q j) * ((d ^ 2)⁻¹) ^ j else 0 := by
    intro i _
    rw [cL, cC]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl hite, sum_sub_distrib, sum_ite_eq', ite_eq_left (by simp), logPowF_def,
    rpow_pE hd]
  have hd2 : d ^ 2 ≠ 0 := by positivity
  field_simp
  ring


theorem boxFib_triangle {c : ℕ → ℕ → ℝ} {K m : ℕ} (hm : m ≤ K) :
    boxFib 1 (K + 1) (K + 1) c m = ∑ j ∈ range (m + 1), c j (m - j) := by
  rw [boxFib_def, ← sum_filter]
  refine sum_congr ?_ fun j _ ↦ by rw [one_mul]
  ext j
  simp only [mem_filter, mem_range]
  omega

theorem one_add_log_le_two_sqrt {d : ℝ} (hd : 1 ≤ d) : 1 + Real.log d ≤ 2 * Real.sqrt d := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (by linarith)] at h
  linarith

/-- The Taylor remainder of the term `j` at `d + h`, to order `2K + 2`. -/
private def tayRem (P Q : ℕ → ℝ) (K j : ℕ) (d h : ℝ) : ℝ :=
  logPowF (pE j) (P j) (Q j) (d + h) -
    ∑ k ∈ range (2 * K + 2 + 1), h ^ k / (k.factorial : ℝ) * derivTerm P Q j k d

/-- Per-term decomposition: the residual of `x^{p_j}(P_j log x + Q_j)` is its main part plus the
two Taylor remainders. -/
private theorem residual_term (P Q : ℕ → ℝ) (K j : ℕ) {d : ℝ} (hd : 0 < d) :
    logPowF (pE j) (P j) (Q j) (d + 1) - (2 + 3 / (4 * d ^ 2)) * logPowF (pE j) (P j) (Q j) d +
        logPowF (pE j) (P j) (Q j) (d - 1) =
      d ^ ((3 : ℝ) / 2) * (d ^ 2)⁻¹ * ∑ i ∈ range (K + 1),
        (cL P j i * Real.log d + cC P Q j i) * ((d ^ 2)⁻¹) ^ (1 * j + i) +
      (tayRem P Q K j d 1 + tayRem P Q K j d (-1)) := by
  rw [← residual_main_j P Q K j hd, sub_eq_add_neg d 1, tayRem, tayRem, sum_add_distrib]
  ring

/-- The residual of `Φ_K` as a double sum of the coefficients `cL`, `cC` plus remainders. -/
private theorem residual_decomp (P Q : ℕ → ℝ) (K : ℕ) {d : ℝ} (hd : 0 < d) :
    PhiK P Q K (d + 1) - (2 + 3 / (4 * d ^ 2)) * PhiK P Q K d + PhiK P Q K (d - 1) =
      d ^ ((3 : ℝ) / 2) * (d ^ 2)⁻¹ *
        (Real.log d * ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1),
            cL P j i * ((d ^ 2)⁻¹) ^ (1 * j + i) +
          ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), cC P Q j i * ((d ^ 2)⁻¹) ^ (1 * j + i)) +
      ∑ j ∈ range (K + 1), (tayRem P Q K j d 1 + tayRem P Q K j d (-1)) := by
  rw [PhiK_def, PhiK_def, PhiK_def, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
    sum_congr rfl fun j _ ↦ residual_term P Q K j hd, sum_add_distrib]
  congr 1
  rw [← mul_sum]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- If the triangular sums vanish up to order `K`, so does the low-order part of the box. -/
private theorem box_low_eq_zero {c : ℕ → ℕ → ℝ} {K : ℕ}
    (hz : ∀ m ≤ K, ∑ j ∈ range (m + 1), c j (m - j) = 0) (s : ℝ) :
    ∑ m ∈ range (K + 1), boxFib 1 (K + 1) (K + 1) c m * s ^ m = 0 :=
  sum_eq_zero fun m hm ↦ by
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [boxFib_triangle hmK, hz m hmK, zero_mul]

/-- `d^{3/2} s^{K+2} ≤ d^{3/2} / d^{2K+3}` for `s = d^{−2}`. -/
private theorem scale_le {d : ℝ} (hd : 1 ≤ d) (K : ℕ) :
    d ^ ((3 : ℝ) / 2) * (d ^ 2)⁻¹ * ((d ^ 2)⁻¹) ^ (K + 1) ≤
      d ^ ((3 : ℝ) / 2) / d ^ (2 * K + 3) := by
  rw [mul_assoc, ← pow_succ', inv_pow, ← pow_mul, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hd (by omega))

/-- `d^{p_j − (2K+3)} ≤ d^{3/2} / d^{2K+3}` for `d ≥ 1`. -/
private theorem rpow_pE_sub_le {d : ℝ} (hd : 1 ≤ d) (K j : ℕ) :
    d ^ (pE j - ((2 * K + 2 + 1 : ℕ) : ℝ)) ≤ d ^ ((3 : ℝ) / 2) / d ^ (2 * K + 3) := by
  rw [← Real.rpow_natCast d (2 * K + 3), ← Real.rpow_sub (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hd ?_
  rw [pE_def]
  push_cast
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- `d^{3/2} / d^{2K+3} · (1 + log d) ≤ 2 / d^{2K+1}` for `d ≥ 1`. -/
private theorem scale_log_le {d : ℝ} (hd : 1 ≤ d) (K : ℕ) :
    d ^ ((3 : ℝ) / 2) / d ^ (2 * K + 3) * (1 + Real.log d) ≤ 2 / d ^ (2 * K + 1) := by
  have hd0 : 0 < d := by linarith
  have hl := one_add_log_le_two_sqrt hd
  have hsq := Real.sq_sqrt hd0.le
  rw [rpow_three_halves hd0.le, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < d ^ (2 * K + 1) := by positivity
  have hsq0 := Real.sqrt_nonneg d
  calc d * Real.sqrt d * (1 + Real.log d) * d ^ (2 * K + 1) ≤
        d * Real.sqrt d * (2 * Real.sqrt d) * d ^ (2 * K + 1) := by gcongr
    _ = 2 * Real.sqrt d ^ 2 * d * d ^ (2 * K + 1) := by ring
    _ = 2 * d ^ (2 * K + 3) := by rw [hsq]; ring

/-- Bound on the main part `d^{3/2} s (ℓ t_L + t_C)` from the box-tail bounds on `t_L`, `t_C`. -/
private theorem main_part_le {d s ℓ tL tC BL BC E : ℝ} {K : ℕ} (hd : 0 < d) (hs0 : 0 ≤ s)
    (hℓ0 : 0 ≤ ℓ) (hBL0 : 0 ≤ BL) (hBC0 : 0 ≤ BC) (htL : |tL| ≤ BL * s ^ (K + 1))
    (htC : |tC| ≤ BC * s ^ (K + 1)) (hE1 : d ^ ((3 : ℝ) / 2) * s * s ^ (K + 1) ≤ E) :
    |d ^ ((3 : ℝ) / 2) * s * (ℓ * tL + tC)| ≤ E * (1 + ℓ) * (BL + BC) := by
  have hE0 : 0 ≤ E := le_trans (by positivity) hE1
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |ℓ * tL + tC| ≤ (ℓ * BL + BC) * s ^ (K + 1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hℓ0, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left htL hℓ0) htC
  calc d ^ ((3 : ℝ) / 2) * s * |ℓ * tL + tC| ≤
        d ^ ((3 : ℝ) / 2) * s * ((ℓ * BL + BC) * s ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = d ^ ((3 : ℝ) / 2) * s * s ^ (K + 1) * (ℓ * BL + BC) := by ring
    _ ≤ E * (ℓ * BL + BC) := mul_le_mul_of_nonneg_right hE1 (by positivity)
    _ ≤ E * (1 + ℓ) * (BL + BC) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hE0
        nlinarith

/-- Bound on the sum of the Taylor remainders from the per-term bounds. -/
private theorem rem_part_le {K : ℕ} {rp rm C e : ℕ → ℝ} {ℓ E : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hC0 : ∀ j, 0 ≤ C j) (he : ∀ j, e j ≤ E) (hrp : ∀ j, |rp j| ≤ C j * e j * (1 + ℓ))
    (hrm : ∀ j, |rm j| ≤ C j * e j * (1 + ℓ)) :
    |∑ j ∈ range (K + 1), (rp j + rm j)| ≤ E * (1 + ℓ) * (2 * ∑ j ∈ range (K + 1), C j) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_
  have h1 : C j * e j * (1 + ℓ) ≤ C j * E * (1 + ℓ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he j) (hC0 j)) (by linarith)
  linarith [hrp j, hrm j]

/-- **The residual bound.** If the system holds up to order `K`, then
`Φ_K(d+1) − (2 + 3/(4d²)) Φ_K(d) + Φ_K(d−1) = O(d^{−2K−1})`. -/
theorem residual_bound (P Q : ℕ → ℝ) (K : ℕ) (hE : ∀ m ≤ K, FormalEq P Q m) :
    ∃ G : ℝ, ∀ d : ℝ, 2 ≤ d →
      |PhiK P Q K (d + 1) - (2 + 3 / (4 * d ^ 2)) * PhiK P Q K d + PhiK P Q K (d - 1)| ≤
        G / d ^ (2 * K + 1) := by
  have hT := fun j ↦ logPowF_taylor (pE j) (P j) (Q j) (2 * K + 2)
  choose C hC0 hC using hT
  set BL := ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), |cL P j i| with hBL
  set BC := ∑ j ∈ range (K + 1), ∑ i ∈ range (K + 1), |cC P Q j i| with hBC
  set BR := ∑ j ∈ range (K + 1), C j with hBR
  have hBL0 : 0 ≤ BL := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBC0 : 0 ≤ BC := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBR0 : 0 ≤ BR := sum_nonneg fun j _ ↦ hC0 j
  refine ⟨2 * (BL + BC + 2 * BR), fun d hd ↦ ?_⟩
  have hd0 : 0 < d := by linarith
  have hd1 : 1 ≤ d := by linarith
  have hs0 : 0 ≤ (d ^ 2)⁻¹ := by positivity
  have hs1 : (d ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hℓ0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  rw [residual_decomp P Q K hd0, box_regroup 1 (K + 1) (K + 1) K (cL P),
    box_regroup 1 (K + 1) (K + 1) K (cC P Q),
    box_low_eq_zero (fun m hm ↦ (hE m hm).left), box_low_eq_zero (fun m hm ↦ (hE m hm).right),
    zero_add, zero_add]
  have htL := abs_box_tail_le 1 (K + 1) (K + 1) K (cL P) hs0 hs1
  have htC := abs_box_tail_le 1 (K + 1) (K + 1) K (cC P Q) hs0 hs1
  rw [← hBL] at htL
  rw [← hBC] at htC
  set E := d ^ ((3 : ℝ) / 2) / d ^ (2 * K + 3) with hEdef
  have hmain := main_part_le hd0 hs0 hℓ0 hBL0 hBC0 htL htC (scale_le hd1 K)
  have hrest := rem_part_le (K := K) (rp := fun j ↦ tayRem P Q K j d 1)
    (rm := fun j ↦ tayRem P Q K j d (-1)) hℓ0 hC0 (rpow_pE_sub_le hd1 K)
    (fun j ↦ hC j d 1 hd (by norm_num)) (fun j ↦ hC j d (-1) hd (by norm_num))
  rw [← hBR] at hrest
  calc _ ≤ E * (1 + Real.log d) * (BL + BC) + E * (1 + Real.log d) * (2 * BR) :=
        (abs_add_le _ _).trans (add_le_add hmain hrest)
    _ = E * (1 + Real.log d) * (BL + BC + 2 * BR) := by ring
    _ ≤ 2 / d ^ (2 * K + 1) * (BL + BC + 2 * BR) :=
        mul_le_mul_of_nonneg_right (scale_log_le hd1 K) (by linarith)
    _ = 2 * (BL + BC + 2 * BR) / d ^ (2 * K + 1) := by ring


/-! ### Solving the triangular system -/

/-- One step: `(P_m, Q_m)` from the previous coefficients `f j`, `j < m`. -/
def solveStep (q0 q1 : ℝ) (f : ℕ → ℝ × ℝ) (m : ℕ) : ℝ × ℝ :=
  if m = 0 then (0, q0)
  else if m = 1 then (cC (fun j ↦ (f j).fst) (fun j ↦ (f j).snd) 0 1 / 2, q1)
  else
    (-(∑ j ∈ range m, cL (fun j ↦ (f j).fst) j (m - j)) / (4 * m * (m - 1)),
      -(∑ j ∈ range m, cC (fun j ↦ (f j).fst) (fun j ↦ (f j).snd) j (m - j) +
        (2 * pE m - 1) * (-(∑ j ∈ range m, cL (fun j ↦ (f j).fst) j (m - j)) /
          (4 * m * (m - 1)))) / (4 * m * (m - 1)))

/-- The prefixes of the solution. -/
def solvePre (q0 q1 : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ ↦ (0, q0)
  | n + 1 => fun j ↦
    if j ≤ n then solvePre q0 q1 n j else solveStep q0 q1 (solvePre q0 q1 n) (n + 1)

/-- The solution `(P_m, Q_m)` with `Q_0 = q0`, `Q_1 = q1`. -/
def solPQ (q0 q1 : ℝ) (m : ℕ) : ℝ × ℝ := solvePre q0 q1 m m

/-- `P_m`. -/
def solP (q0 q1 : ℝ) (m : ℕ) : ℝ := (solPQ q0 q1 m).fst

/-- `Q_m`. -/
def solQ (q0 q1 : ℝ) (m : ℕ) : ℝ := (solPQ q0 q1 m).snd

theorem solvePre_stable (q0 q1 : ℝ) : ∀ n j, j ≤ n → solvePre q0 q1 n j = solPQ q0 q1 j := by
  intro n
  induction n with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            rfl
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · rw [solvePre]
      dsimp only
      rw [ite_eq_left (by omega : j ≤ n), ih j (by omega)]
    · obtain rfl : j = n + 1 := by omega
      rfl

theorem solveStep_congr (q0 q1 : ℝ) {f f' : ℕ → ℝ × ℝ} {m : ℕ} (h : ∀ j < m, f j = f' j) :
    solveStep q0 q1 f m = solveStep q0 q1 f' m := by
  have hL : ∑ j ∈ range m, cL (fun j ↦ (f j).fst) j (m - j) =
      ∑ j ∈ range m, cL (fun j ↦ (f' j).fst) j (m - j) :=
    sum_congr rfl fun j hj ↦ cL_congr (congrArg Prod.fst (h j (mem_range.mp hj))) _
  have hC : ∑ j ∈ range m, cC (fun j ↦ (f j).fst) (fun j ↦ (f j).snd) j (m - j) =
      ∑ j ∈ range m, cC (fun j ↦ (f' j).fst) (fun j ↦ (f' j).snd) j (m - j) :=
    sum_congr rfl fun j hj ↦ cC_congr (congrArg Prod.fst (h j (mem_range.mp hj)))
      (congrArg Prod.snd (h j (mem_range.mp hj))) _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rfl
    · simp only [solveStep, one_ne_zero, ite_false, ite_true]
      rw [cC_congr (P' := fun j ↦ (f' j).fst) (Q' := fun j ↦ (f' j).snd)
        (congrArg Prod.fst (h 0 (by omega))) (congrArg Prod.snd (h 0 (by omega)))]
  · simp only [solveStep, show m ≠ 0 by omega, show m ≠ 1 by omega, ite_false]
    rw [hL, hC]

theorem solPQ_eq (q0 q1 : ℝ) (m : ℕ) : solPQ q0 q1 m = solveStep q0 q1 (solPQ q0 q1) m := by
  rcases m with _ | n
  · rfl
  · rw [solPQ, solvePre]
    dsimp only
    rw [ite_eq_right (by omega : ¬ n + 1 ≤ n)]
    exact solveStep_congr q0 q1 fun j hj ↦ solvePre_stable q0 q1 n j (by omega)

theorem solP_zero (q0 q1 : ℝ) : solP q0 q1 0 = 0 := by
  rw [solP, solPQ_eq, solveStep, ite_eq_left rfl]

theorem solQ_zero (q0 q1 : ℝ) : solQ q0 q1 0 = q0 := by
  rw [solQ, solPQ_eq, solveStep, ite_eq_left rfl]

theorem solQ_one (q0 q1 : ℝ) : solQ q0 q1 1 = q1 := by
  rw [solQ, solPQ_eq, solveStep, ite_eq_right one_ne_zero, ite_eq_left rfl]

theorem solP_one (q0 q1 : ℝ) : solP q0 q1 1 = 3 * q0 / 128 := by
  have h : solP q0 q1 1 = cC (solP q0 q1) (solQ q0 q1) 0 1 / 2 := by
    rw [solP, solPQ_eq, solveStep, ite_eq_right one_ne_zero, ite_eq_left rfl]
    rfl
  rw [h, cC, aC, solQ_zero, solP_zero, ite_eq_right one_ne_zero]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, zero_add, mul_one,
    Nat.reduceMul, Nat.cast_ofNat, pE_def, CharP.cast_eq_zero, mul_zero, sub_zero, fallF_def,
    prod_range_succ, range_one, prod_singleton, Nat.cast_one, zero_mul, add_zero]
  ring

/-- The solution satisfies the system at every order. -/
theorem formalEq_sol (q0 q1 : ℝ) (m : ℕ) : FormalEq (solP q0 q1) (solQ q0 q1) m := by
  set P := solP q0 q1
  set Q := solQ q0 q1
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · constructor
      · simp [cL_zero]
      · simp [cC_zero, P, solP_zero]
    · constructor
      · rw [sum_range_succ, sum_range_one, cL_zero]
        simp [cL, aL, P, solP_zero]
      · rw [sum_range_succ, sum_range_one, cC_zero, pE_def]
        have h : solP q0 q1 1 = cC P Q 0 1 / 2 := by
          rw [solP, solPQ_eq, solveStep, ite_eq_right one_ne_zero, ite_eq_left rfl]
          rfl
        simp only [P] at h ⊢
        rw [h]
        push_cast
        ring
  · have hm0 : (4 * (m : ℝ) * (m - 1)) ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) < 4 * (m : ℝ) * (m - 1) := by nlinarith
      exact this.ne'
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hm2 : (m : ℝ) ≠ 0 := by positivity
    have hPQ : solPQ q0 q1 m = solveStep q0 q1 (solPQ q0 q1) m := solPQ_eq q0 q1 m
    have hPm : P m = -(∑ j ∈ range m, cL P j (m - j)) / (4 * m * (m - 1)) := by
      simp only [P]
      rw [solP, hPQ, solveStep, ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    have hQm : Q m = -(∑ j ∈ range m, cC P Q j (m - j) + (2 * pE m - 1) * P m) /
        (4 * m * (m - 1)) := by
      rw [hPm]
      simp only [Q]
      rw [solQ, hPQ, solveStep, ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    constructor
    · rw [sum_range_succ, Nat.sub_self, cL_zero, hPm]
      field_simp
      ring
    · rw [sum_range_succ, Nat.sub_self, cC_zero, hQm]
      field_simp
      ring

end Papers.arxiv_2609_07802
