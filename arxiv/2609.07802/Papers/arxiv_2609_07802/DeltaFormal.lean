/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.FormalSolution
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From an expansion of `α` to an expansion of `Δ_d = α(d) − α(d+1)`

If `α(d) = Σ_{j≤K} (P_j log d + Q_j) d^{−2j} + O(d^{−2K})` with `P_0 = 0` and `K ≥ M + 2`, then
`Δ_d = Σ_{i≤M} (C_i log d + D_i) d^{−(i+3)} + O(log d / d^{M+4})`, where `C_i, D_i` are explicit
finite sums of the derivative coefficients (Taylor expansion of each term at `d + 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Asymptotics

/-- Log-coefficient of `d^{−(2j+k+1)}` in `g_j(d) − g_j(d+1)`. -/
def eL (P : ℕ → ℝ) (j k : ℕ) : ℝ :=
  -(1 / ((k + 1).factorial : ℝ)) * (P j * fallF (-2 * (j : ℝ)) (k + 1))

/-- Constant coefficient of `d^{−(2j+k+1)}` in `g_j(d) − g_j(d+1)`. -/
def eC (P Q : ℕ → ℝ) (j k : ℕ) : ℝ :=
  -(1 / ((k + 1).factorial : ℝ)) *
    (Q j * fallF (-2 * (j : ℝ)) (k + 1) + P j * fallD (-2 * (j : ℝ)) (k + 1))

theorem eL_def (P : ℕ → ℝ) (j k : ℕ) :
    eL P j k = -(1 / ((k + 1).factorial : ℝ)) * (P j * fallF (-2 * (j : ℝ)) (k + 1)) := (rfl)

theorem eC_def (P Q : ℕ → ℝ) (j k : ℕ) : eC P Q j k = -(1 / ((k + 1).factorial : ℝ)) *
    (Q j * fallF (-2 * (j : ℝ)) (k + 1) + P j * fallD (-2 * (j : ℝ)) (k + 1)) := (rfl)

/-- The coefficients `C_i` of (1.16). -/
def deltaC (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 3), if 2 * j ≤ i + 2 then eL P j (i + 2 - 2 * j) else 0

/-- The coefficients `D_i` of (1.16). -/
def deltaD (P Q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 3), if 2 * j ≤ i + 2 then eC P Q j (i + 2 - 2 * j) else 0

theorem deltaC_def (P : ℕ → ℝ) (i : ℕ) : deltaC P i =
    ∑ j ∈ range (i + 3), if 2 * j ≤ i + 2 then eL P j (i + 2 - 2 * j) else 0 := (rfl)

theorem deltaD_def (P Q : ℕ → ℝ) (i : ℕ) : deltaD P Q i =
    ∑ j ∈ range (i + 3), if 2 * j ≤ i + 2 then eC P Q j (i + 2 - 2 * j) else 0 := (rfl)

theorem boxFib_two_eq (c : ℕ → ℕ → ℝ) {J N m : ℕ} (hJ : m < J) (hN : m < N) :
    boxFib 2 J N c m = ∑ j ∈ range (m + 1), if 2 * j ≤ m then c j (m - 2 * j) else 0 := by
  rw [boxFib_def, ← sum_subset (range_subset_range.2 (by omega : m + 1 ≤ J))]
  · refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : 2 * j ≤ m
    · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h h'.1), ite_eq_right h]
  · intro j _ hj
    rw [mem_range] at hj
    exact ite_eq_right (fun h' ↦ by omega)

theorem logPowF_neg_two {d : ℝ} (hd : 0 < d) (j : ℕ) (A B : ℝ) :
    logPowF (-2 * (j : ℝ)) A B d = ((d ^ 2)⁻¹) ^ j * (A * Real.log d + B) := by
  rw [logPowF_def, show -2 * (j : ℝ) = -((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hd.le,
    Real.rpow_natCast, pow_mul, inv_pow]

theorem rpow_neg_two_sub {d : ℝ} (hd : 0 < d) (j k : ℕ) :
    d ^ (-2 * (j : ℝ) - ((k + 1 : ℕ) : ℝ)) = d⁻¹ * d⁻¹ ^ (2 * j + k) := by
  rw [show -2 * (j : ℝ) - ((k + 1 : ℕ) : ℝ) = -((2 * j + k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hd.le, Real.rpow_natCast, ← inv_pow, pow_succ]
  ring

/-- **Transfer to the decrement.** -/
theorem delta_expansion_of_alpha (P Q : ℕ → ℝ) (hP0 : P 0 = 0) {K M : ℕ} (hKM : M + 2 ≤ K)
    (α : ℕ → ℝ) (A : ℝ) (d1 : ℕ)
    (hα : ∀ d ≥ d1, |α d - ∑ j ∈ range (K + 1), (((d : ℝ) ^ 2)⁻¹) ^ j *
      (P j * Real.log d + Q j)| ≤ A / (d : ℝ) ^ (2 * K)) :
    (fun d : ℕ ↦ α d - α (d + 1) -
        ∑ i ∈ range (M + 1), (deltaC P i * Real.log d + deltaD P Q i) / (d : ℝ) ^ (i + 3))
      =O[atTop] fun d : ℕ ↦ Real.log d / (d : ℝ) ^ (M + 4) := by
  have hT := fun j : ℕ ↦ logPowF_taylor (-2 * (j : ℝ)) (P j) (Q j) (M + 3)
  choose C hC0 hC using hT
  set BL := ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3), |eL P j k| with hBL
  set BC := ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3), |eC P Q j k| with hBC
  set BR := ∑ j ∈ range (K + 1), C j with hBR
  have hBL0 : 0 ≤ BL := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBC0 : 0 ≤ BC := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBR0 : 0 ≤ BR := sum_nonneg fun j _ ↦ hC0 j
  have hA0 : 0 ≤ A := by
    have h := hα (max d1 1) (le_max_left _ _)
    have hp : (0 : ℝ) < ((max d1 1 : ℕ) : ℝ) ^ (2 * K) := by
      have : (1 : ℝ) ≤ ((max d1 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d1 1
      positivity
    have := (abs_nonneg _).trans h
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hp)
  refine IsBigO.of_bound (2 * (BL + BC + BR) + 4 * A) ?_
  filter_upwards [eventually_ge_atTop d1, eventually_ge_atTop 3] with d hd1 hd3
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd0 : (0 : ℝ) < d := by linarith
  set x : ℝ := (d : ℝ) with hx
  set t := x⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set ℓ := Real.log x with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  -- Taylor at `d + 1`
  set r : ℕ → ℝ := fun j ↦ logPowF (-2 * (j : ℝ)) (P j) (Q j) (x + 1) -
    ∑ k ∈ range (M + 3 + 1), (1 : ℝ) ^ k / (k.factorial : ℝ) *
      logPowF (-2 * (j : ℝ) - k) (P j * fallF (-2 * (j : ℝ)) k)
        (Q j * fallF (-2 * (j : ℝ)) k + P j * fallD (-2 * (j : ℝ)) k) x with hr
  have hrb : ∀ j, |r j| ≤ C j * (1 + ℓ) / x ^ (M + 4) := by
    intro j
    refine (hC j x 1 (by linarith) (by norm_num)).trans ?_
    have h1 : x ^ (-2 * (j : ℝ) - ((M + 3 + 1 : ℕ) : ℝ)) ≤ 1 / x ^ (M + 4) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc C j * x ^ (-2 * (j : ℝ) - ((M + 3 + 1 : ℕ) : ℝ)) * (1 + ℓ) ≤
          C j * (1 / x ^ (M + 4)) * (1 + ℓ) := by gcongr; exact hC0 j
      _ = C j * (1 + ℓ) / x ^ (M + 4) := by ring
  have hgj : ∀ j ∈ range (K + 1), ((x ^ 2)⁻¹) ^ j * (P j * ℓ + Q j) -
      ((((x + 1) ^ 2)⁻¹) ^ j * (P j * Real.log (x + 1) + Q j)) =
      t * ∑ k ∈ range (M + 3), (eL P j k * ℓ + eC P Q j k) * t ^ (2 * j + k) - r j := by
    intro j _
    rw [← logPowF_neg_two hd0, ← logPowF_neg_two (by linarith), hr]
    simp only
    rw [sum_range_succ' _ (M + 3)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
      sub_zero, fallF_zero, fallD_zero, mul_one, mul_zero, add_zero, one_pow]
    rw [mul_sum]
    have hk : ∀ k ∈ range (M + 3), (1 : ℝ) / (((k + 1).factorial : ℕ) : ℝ) *
        logPowF (-2 * (j : ℝ) - ((k + 1 : ℕ) : ℝ)) (P j * fallF (-2 * (j : ℝ)) (k + 1))
          (Q j * fallF (-2 * (j : ℝ)) (k + 1) + P j * fallD (-2 * (j : ℝ)) (k + 1)) x =
        -(t * ((eL P j k * ℓ + eC P Q j k) * t ^ (2 * j + k))) := by
      intro k _
      rw [logPowF_def, rpow_neg_two_sub hd0, eL, eC]
      ring
    rw [sum_congr rfl hk, sum_neg_distrib]
    ring
  have hcast : ((d + 1 : ℕ) : ℝ) = x + 1 := by push_cast; ring
  have hmain : α d - α (d + 1) -
      ∑ i ∈ range (M + 1), (deltaC P i * Real.log d + deltaD P Q i) / (d : ℝ) ^ (i + 3) =
      (α d - ∑ j ∈ range (K + 1), ((x ^ 2)⁻¹) ^ j * (P j * ℓ + Q j)) -
      (α (d + 1) - ∑ j ∈ range (K + 1), ((((d + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j *
        (P j * Real.log ((d + 1 : ℕ) : ℝ) + Q j)) +
      (t * (ℓ * ∑ x ∈ (range (K + 1) ×ˢ range (M + 3)) with M + 2 < 2 * x.1 + x.2,
          eL P x.1 x.2 * t ^ (2 * x.1 + x.2) +
        ∑ x ∈ (range (K + 1) ×ˢ range (M + 3)) with M + 2 < 2 * x.1 + x.2,
          eC P Q x.1 x.2 * t ^ (2 * x.1 + x.2)) - ∑ j ∈ range (K + 1), r j) := by
    have hsplit : ∑ j ∈ range (K + 1), (((x ^ 2)⁻¹) ^ j * (P j * ℓ + Q j) -
        ((((x + 1) ^ 2)⁻¹) ^ j * (P j * Real.log (x + 1) + Q j))) =
        t * (ℓ * ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3), eL P j k * t ^ (2 * j + k) +
          ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3), eC P Q j k * t ^ (2 * j + k)) -
        ∑ j ∈ range (K + 1), r j := by
      rw [sum_congr rfl hgj, sum_sub_distrib, ← mul_sum]
      congr 2
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      ring
    rw [box_regroup 2 (K + 1) (M + 3) (M + 2) (eL P) t,
      box_regroup 2 (K + 1) (M + 3) (M + 2) (eC P Q) t] at hsplit
    have hlow : ∀ (c : ℕ → ℕ → ℝ) (c' : ℕ → ℝ),
        boxFib 2 (K + 1) (M + 3) c 0 = 0 → boxFib 2 (K + 1) (M + 3) c 1 = 0 →
        (∀ i ≤ M, boxFib 2 (K + 1) (M + 3) c (i + 2) = c' i) →
        t * ∑ m ∈ range (M + 2 + 1), boxFib 2 (K + 1) (M + 3) c m * t ^ m =
          ∑ i ∈ range (M + 1), c' i * t ^ (i + 3) := by
      intro c c' h0 h1 h2
      rw [show M + 2 + 1 = M + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ', h0, h1]
      simp only [zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [show i + 1 + 1 = i + 2 by ring, h2 i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
      ring
    have hL := hlow (eL P) (deltaC P)
      (by rw [boxFib_two_eq _ (by omega) (by omega)]; simp [eL, hP0])
      (by rw [boxFib_two_eq _ (by omega) (by omega)]; simp [sum_range_succ, eL, hP0])
      (fun i hi ↦ by rw [boxFib_two_eq _ (by omega) (by omega), deltaC_def])
    have hC' := hlow (eC P Q) (deltaD P Q)
      (by rw [boxFib_two_eq _ (by omega) (by omega)]; simp [eC, hP0, fallF_def])
      (by rw [boxFib_two_eq _ (by omega) (by omega)]
          simp [sum_range_succ, eC, hP0, fallF_def, prod_range_succ])
      (fun i hi ↦ by rw [boxFib_two_eq _ (by omega) (by omega), deltaD_def])
    have hpow : ∀ i, 1 / x ^ (i + 3) = t ^ (i + 3) := fun i ↦ by rw [ht, inv_pow, one_div]
    have hlast : ∑ i ∈ range (M + 1), (deltaC P i * Real.log d + deltaD P Q i) /
        (d : ℝ) ^ (i + 3) =
        ℓ * ∑ i ∈ range (M + 1), deltaC P i * t ^ (i + 3) +
          ∑ i ∈ range (M + 1), deltaD P Q i * t ^ (i + 3) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← hpow]
      ring
    rw [sum_sub_distrib] at hsplit
    rw [hcast, hlast, ← hL, ← hC']
    linear_combination hsplit
  rw [hmain]
  have hE1 := hα d hd1
  have hE2 := hα (d + 1) (by omega)
  have hpos : (0 : ℝ) < x ^ (M + 4) := by positivity
  have hEd : A / x ^ (2 * K) ≤ A / x ^ (M + 4) :=
    div_le_div_of_nonneg_left hA0 hpos (pow_le_pow_right₀ (by linarith) (by omega))
  have hEd1 : A / ((d + 1 : ℕ) : ℝ) ^ (2 * K) ≤ A / x ^ (M + 4) := by
    rw [hcast]
    exact div_le_div_of_nonneg_left hA0 hpos
      ((pow_le_pow_right₀ (by linarith) (by omega)).trans (pow_le_pow_left₀ hd0.le (by linarith) _))
  have htL := abs_box_tail_le 2 (K + 1) (M + 3) (M + 2) (eL P) ht0 ht1
  have htC := abs_box_tail_le 2 (K + 1) (M + 3) (M + 2) (eC P Q) ht0 ht1
  rw [← hBL] at htL
  rw [← hBC] at htC
  set tL := ∑ x ∈ (range (K + 1) ×ˢ range (M + 3)) with M + 2 < 2 * x.1 + x.2,
    eL P x.1 x.2 * t ^ (2 * x.1 + x.2)
  set tC := ∑ x ∈ (range (K + 1) ×ˢ range (M + 3)) with M + 2 < 2 * x.1 + x.2,
    eC P Q x.1 x.2 * t ^ (2 * x.1 + x.2)
  have htt : t * t ^ (M + 2 + 1) = 1 / x ^ (M + 4) := by
    rw [← pow_succ', ht, inv_pow, one_div]
  have hT1 : |t * (ℓ * tL + tC)| ≤ (BL + BC) * ℓ * (1 / x ^ (M + 4)) := by
    rw [abs_mul, abs_of_nonneg ht0, ← htt]
    have h1 : |ℓ * tL + tC| ≤ (ℓ * BL + BC) * t ^ (M + 2 + 1) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith), add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left htL (by linarith)) htC
    calc t * |ℓ * tL + tC| ≤ t * ((ℓ * BL + BC) * t ^ (M + 2 + 1)) :=
          mul_le_mul_of_nonneg_left h1 ht0
      _ ≤ (BL + BC) * ℓ * (t * t ^ (M + 2 + 1)) := by
          have : 0 ≤ t * t ^ (M + 2 + 1) := by positivity
          rw [show t * ((ℓ * BL + BC) * t ^ (M + 2 + 1)) = (ℓ * BL + BC) * (t * t ^ (M + 2 + 1))
            by ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith) this
  have hT2 : |∑ j ∈ range (K + 1), r j| ≤ BR * (2 * ℓ) * (1 / x ^ (M + 4)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hBR, sum_mul, sum_mul]
    refine sum_le_sum fun j _ ↦ (hrb j).trans ?_
    have := hC0 j
    rw [div_eq_mul_one_div]
    gcongr
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) hpos.le : (0 : ℝ) ≤ ℓ / x ^ (M + 4))]
  have hlhs := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hE1 hE2))
    ((abs_sub _ _).trans (add_le_add hT1 hT2)))
  refine hlhs.trans ?_
  rw [← hx] at hE1
  have hAℓ : A / x ^ (M + 4) ≤ A * ℓ * (1 / x ^ (M + 4)) := by
    rw [div_eq_mul_one_div]
    have : 0 ≤ 1 / x ^ (M + 4) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hA0 (sub_nonneg.2 hℓ1)) this]
  have : 0 ≤ ℓ * (1 / x ^ (M + 4)) := mul_nonneg (by linarith) (by positivity)
  calc A / x ^ (2 * K) + A / ((d + 1 : ℕ) : ℝ) ^ (2 * K) +
        ((BL + BC) * ℓ * (1 / x ^ (M + 4)) + BR * (2 * ℓ) * (1 / x ^ (M + 4))) ≤
        A * ℓ * (1 / x ^ (M + 4)) + A * ℓ * (1 / x ^ (M + 4)) +
        ((BL + BC) * ℓ * (1 / x ^ (M + 4)) + BR * (2 * ℓ) * (1 / x ^ (M + 4))) := by
        linarith
    _ ≤ (2 * (BL + BC + BR) + 4 * A) * (ℓ / x ^ (M + 4)) := by
        rw [div_eq_mul_one_div ℓ]
        nlinarith [mul_nonneg hBL0 this, mul_nonneg hBC0 this, mul_nonneg hBR0 this,
          mul_nonneg hA0 this]

end Papers.arxiv_2609_07802
