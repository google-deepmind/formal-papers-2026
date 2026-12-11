/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.LogPowTaylor
public import Papers.arxiv_2609_07802.BoxSum
import Papers.arxiv_2609_07802.FormalSolution
import Mathlib.Analysis.Complex.ExponentialBounds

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
  rw [boxFib_def, ← sum_subset (range_subset_range.mpr (by omega : m + 1 ≤ J))]
  · refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : 2 * j ≤ m
    · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h h'.left), ite_eq_right h]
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

/-- An error bound `|f d| ≤ A / d^n` for all large `d` forces `0 ≤ A`. -/
private theorem const_nonneg {f : ℕ → ℝ} {A : ℝ} {d1 n : ℕ}
    (h : ∀ d ≥ d1, |f d| ≤ A / (d : ℝ) ^ n) : 0 ≤ A := by
  have hp : (0 : ℝ) < ((max d1 1 : ℕ) : ℝ) ^ n := by
    have : (1 : ℝ) ≤ ((max d1 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d1 1
    positivity
  have := (le_div_iff₀ hp).mp ((abs_nonneg _).trans (h (max d1 1) (le_max_left _ _)))
  linarith

/-- The Taylor remainder of `g_j(x) = x^{−2j}(P_j log x + Q_j)` at `x + 1`, to order `M + 3`. -/
private def tayRemD (P Q : ℕ → ℝ) (M j : ℕ) (x : ℝ) : ℝ :=
  logPowF (-2 * (j : ℝ)) (P j) (Q j) (x + 1) -
    ∑ k ∈ range (M + 3 + 1), (1 : ℝ) ^ k / (k.factorial : ℝ) *
      logPowF (-2 * (j : ℝ) - k) (P j * fallF (-2 * (j : ℝ)) k)
        (Q j * fallF (-2 * (j : ℝ)) k + P j * fallD (-2 * (j : ℝ)) k) x

/-- The Taylor-remainder bound at `x + 1`, rewritten as `C (1 + log x) / x^{M+4}`. -/
private theorem tayRemD_le (P Q : ℕ → ℝ) (M j : ℕ) {C x : ℝ} (hC0 : 0 ≤ C) (hx : 1 ≤ x)
    (h : |tayRemD P Q M j x| ≤
      C * x ^ (-2 * (j : ℝ) - ((M + 3 + 1 : ℕ) : ℝ)) * (1 + Real.log x)) :
    |tayRemD P Q M j x| ≤ C * (1 + Real.log x) / x ^ (M + 4) := by
  refine h.trans ?_
  have h1 : x ^ (-2 * (j : ℝ) - ((M + 3 + 1 : ℕ) : ℝ)) ≤ 1 / x ^ (M + 4) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hl : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  calc C * x ^ (-2 * (j : ℝ) - ((M + 3 + 1 : ℕ) : ℝ)) * (1 + Real.log x) ≤
        C * (1 / x ^ (M + 4)) * (1 + Real.log x) := by gcongr
    _ = C * (1 + Real.log x) / x ^ (M + 4) := by ring

/-- Per-term decomposition: `g_j(x) − g_j(x+1)` is its Taylor polynomial part minus the
remainder. -/
private theorem term_diff (P Q : ℕ → ℝ) (M j : ℕ) {x : ℝ} (hx : 0 < x) :
    ((x ^ 2)⁻¹) ^ j * (P j * Real.log x + Q j) -
        (((x + 1) ^ 2)⁻¹) ^ j * (P j * Real.log (x + 1) + Q j) =
      x⁻¹ * ∑ k ∈ range (M + 3), (eL P j k * Real.log x + eC P Q j k) * x⁻¹ ^ (2 * j + k) -
        tayRemD P Q M j x := by
  rw [← logPowF_neg_two hx, ← logPowF_neg_two (by linarith), tayRemD, sum_range_succ' _ (M + 3)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
    sub_zero, fallF_zero, fallD_zero, mul_one, mul_zero, add_zero, one_pow]
  rw [mul_sum]
  have hk : ∀ k ∈ range (M + 3), (1 : ℝ) / (((k + 1).factorial : ℕ) : ℝ) *
      logPowF (-2 * (j : ℝ) - ((k + 1 : ℕ) : ℝ)) (P j * fallF (-2 * (j : ℝ)) (k + 1))
        (Q j * fallF (-2 * (j : ℝ)) (k + 1) + P j * fallD (-2 * (j : ℝ)) (k + 1)) x =
      -(x⁻¹ * ((eL P j k * Real.log x + eC P Q j k) * x⁻¹ ^ (2 * j + k))) := by
    intro k _
    rw [logPowF_def, rpow_neg_two_sub hx, eL, eC]
    ring
  rw [sum_congr rfl hk, sum_neg_distrib]
  ring

/-- Dropping the vanishing box coefficients of orders `0, 1` and shifting the rest. -/
private theorem box_low_shift {K M : ℕ} (t : ℝ) (c : ℕ → ℕ → ℝ) (c' : ℕ → ℝ)
    (h0 : boxFib 2 (K + 1) (M + 3) c 0 = 0) (h1 : boxFib 2 (K + 1) (M + 3) c 1 = 0)
    (h2 : ∀ i ≤ M, boxFib 2 (K + 1) (M + 3) c (i + 2) = c' i) :
    t * ∑ m ∈ range (M + 2 + 1), boxFib 2 (K + 1) (M + 3) c m * t ^ m =
      ∑ i ∈ range (M + 1), c' i * t ^ (i + 3) := by
  rw [show M + 2 + 1 = M + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ', h0, h1]
  simp only [zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [show i + 1 + 1 = i + 2 by ring, h2 i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  ring

/-- The difference of the two truncated expansions at `x` and `x + 1`: the main terms
`Σ (C_i log x + D_i) x^{−(i+3)}`, the box tails, and the Taylor remainders. -/
private theorem delta_main_decomp (P Q : ℕ → ℝ) (hP0 : P 0 = 0) {K M : ℕ} (hKM : M + 2 ≤ K)
    {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ range (K + 1), ((x ^ 2)⁻¹) ^ j * (P j * Real.log x + Q j) -
        ∑ j ∈ range (K + 1), (((x + 1) ^ 2)⁻¹) ^ j * (P j * Real.log (x + 1) + Q j) =
      ∑ i ∈ range (M + 1), (deltaC P i * Real.log x + deltaD P Q i) / x ^ (i + 3) +
        (x⁻¹ * (Real.log x * ∑ y ∈ (range (K + 1) ×ˢ range (M + 3)) with
              M + 2 < 2 * y.fst + y.snd, eL P y.fst y.snd * x⁻¹ ^ (2 * y.fst + y.snd) +
            ∑ y ∈ (range (K + 1) ×ˢ range (M + 3)) with
              M + 2 < 2 * y.fst + y.snd, eC P Q y.fst y.snd * x⁻¹ ^ (2 * y.fst + y.snd)) -
          ∑ j ∈ range (K + 1), tayRemD P Q M j x) := by
  rw [← sum_sub_distrib, sum_congr rfl fun j _ ↦ term_diff P Q M j hx, sum_sub_distrib,
    ← mul_sum]
  have hsplit : ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3),
      (eL P j k * Real.log x + eC P Q j k) * x⁻¹ ^ (2 * j + k) =
      Real.log x * ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3), eL P j k * x⁻¹ ^ (2 * j + k) +
        ∑ j ∈ range (K + 1), ∑ k ∈ range (M + 3), eC P Q j k * x⁻¹ ^ (2 * j + k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit, box_regroup 2 (K + 1) (M + 3) (M + 2) (eL P) x⁻¹,
    box_regroup 2 (K + 1) (M + 3) (M + 2) (eC P Q) x⁻¹]
  have hL := box_low_shift (K := K) (M := M) x⁻¹ (eL P) (deltaC P)
    (by rw [boxFib_two_eq _ (by omega) (by omega)]; simp [eL, hP0])
    (by rw [boxFib_two_eq _ (by omega) (by omega)]; simp [sum_range_succ, eL, hP0])
    (fun i hi ↦ by rw [boxFib_two_eq _ (by omega) (by omega), deltaC_def])
  have hC' := box_low_shift (K := K) (M := M) x⁻¹ (eC P Q) (deltaD P Q)
    (by rw [boxFib_two_eq _ (by omega) (by omega)]; simp [eC, hP0, fallF_def])
    (by rw [boxFib_two_eq _ (by omega) (by omega)]
        simp [sum_range_succ, eC, hP0, fallF_def, prod_range_succ])
    (fun i hi ↦ by rw [boxFib_two_eq _ (by omega) (by omega), deltaD_def])
  have hlast : ∑ i ∈ range (M + 1), (deltaC P i * Real.log x + deltaD P Q i) / x ^ (i + 3) =
      Real.log x * ∑ i ∈ range (M + 1), deltaC P i * x⁻¹ ^ (i + 3) +
        ∑ i ∈ range (M + 1), deltaD P Q i * x⁻¹ ^ (i + 3) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inv_pow]
    ring
  rw [hlast, ← hL, ← hC']
  ring

/-- Bound on the box-tail part `t (ℓ t_L + t_C)` from the bounds on `t_L`, `t_C`. -/
private theorem tail_part_le {t ℓ tL tC BL BC X : ℝ} {n : ℕ} (ht0 : 0 ≤ t) (hℓ1 : 1 ≤ ℓ)
    (hBC0 : 0 ≤ BC) (htt : t * t ^ n = 1 / X) (htL : |tL| ≤ BL * t ^ n)
    (htC : |tC| ≤ BC * t ^ n) : |t * (ℓ * tL + tC)| ≤ (BL + BC) * ℓ * (1 / X) := by
  rw [abs_mul, abs_of_nonneg ht0, ← htt]
  have h1 : |ℓ * tL + tC| ≤ (ℓ * BL + BC) * t ^ n := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith), add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left htL (by linarith)) htC
  calc t * |ℓ * tL + tC| ≤ t * ((ℓ * BL + BC) * t ^ n) := mul_le_mul_of_nonneg_left h1 ht0
    _ = (ℓ * BL + BC) * (t * t ^ n) := by ring
    _ ≤ (BL + BC) * ℓ * (t * t ^ n) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Bound on the sum of the Taylor remainders from the per-term bounds. -/
private theorem rem_sum_le {K : ℕ} {r C : ℕ → ℝ} {ℓ X : ℝ} (hC0 : ∀ j, 0 ≤ C j) (hℓ1 : 1 ≤ ℓ)
    (hX : 0 < X) (hr : ∀ j, |r j| ≤ C j * (1 + ℓ) / X) :
    |∑ j ∈ range (K + 1), r j| ≤ (∑ j ∈ range (K + 1), C j) * (2 * ℓ) * (1 / X) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun j _ ↦ (hr j).trans ?_
  have := hC0 j
  rw [div_eq_mul_one_div]
  gcongr
  linarith

/-- If `|a − u| ≤ e₁`, `|b − v| ≤ e₂`, `u − v = S + T` and `|T| ≤ e₃`, then
`|a − b − S| ≤ e₁ + e₂ + e₃`. -/
private theorem abs_sub_sub_le {a b u v S T e₁ e₂ e₃ : ℝ} (ha : |a - u| ≤ e₁)
    (hb : |b - v| ≤ e₂) (h : u - v = S + T) (hT : |T| ≤ e₃) : |a - b - S| ≤ e₁ + e₂ + e₃ := by
  rw [show a - b - S = (a - u) - (b - v) + T by linear_combination h]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hT)

/-- The final collection of the error terms into `(2(B_L + B_C + B_R) + 4A) ℓ / X`. -/
private theorem final_le {A BL BC BR ℓ X : ℝ} (hA0 : 0 ≤ A) (hBL0 : 0 ≤ BL) (hBC0 : 0 ≤ BC)
    (hℓ1 : 1 ≤ ℓ) (hX : 0 < X) :
    A / X + A / X + ((BL + BC) * ℓ * (1 / X) + BR * (2 * ℓ) * (1 / X)) ≤
      (2 * (BL + BC + BR) + 4 * A) * (ℓ / X) := by
  have hu : 0 ≤ 1 / X := by positivity
  have hAℓ : A / X ≤ A * ℓ * (1 / X) := by
    rw [div_eq_mul_one_div]
    nlinarith [mul_nonneg (mul_nonneg hA0 (sub_nonneg.mpr hℓ1)) hu]
  have : 0 ≤ ℓ * (1 / X) := mul_nonneg (by linarith) hu
  rw [div_eq_mul_one_div ℓ]
  nlinarith [mul_nonneg hBL0 this, mul_nonneg hBC0 this, mul_nonneg hA0 this]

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
  have hA0 : 0 ≤ A := const_nonneg hα
  refine IsBigO.of_bound (2 * (BL + BC + BR) + 4 * A) ?_
  filter_upwards [eventually_ge_atTop d1, eventually_ge_atTop 3] with d hd1 hd3
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hd0 : (0 : ℝ) < d := by linarith
  have ht0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have ht1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hℓ1 : 1 ≤ Real.log d := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have hcast : ((d + 1 : ℕ) : ℝ) = d + 1 := by push_cast; ring
  have hpos : (0 : ℝ) < (d : ℝ) ^ (M + 4) := by positivity
  have hEd : A / (d : ℝ) ^ (2 * K) ≤ A / (d : ℝ) ^ (M + 4) :=
    div_le_div_of_nonneg_left hA0 hpos (pow_le_pow_right₀ (by linarith) (by omega))
  have hEd1 : A / ((d : ℝ) + 1) ^ (2 * K) ≤ A / (d : ℝ) ^ (M + 4) :=
    div_le_div_of_nonneg_left hA0 hpos
      ((pow_le_pow_right₀ (by linarith) (by omega)).trans (pow_le_pow_left₀ hd0.le (by linarith) _))
  have hE2 := hα (d + 1) (by omega)
  rw [hcast] at hE2
  have htL := abs_box_tail_le 2 (K + 1) (M + 3) (M + 2) (eL P) ht0 ht1
  have htC := abs_box_tail_le 2 (K + 1) (M + 3) (M + 2) (eC P Q) ht0 ht1
  rw [← hBL] at htL
  rw [← hBC] at htC
  have htt : (d : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ (M + 2 + 1) = 1 / (d : ℝ) ^ (M + 4) := by
    rw [← pow_succ', inv_pow, one_div]
  have hT1 := tail_part_le ht0 hℓ1 hBC0 htt htL htC
  have hT2 := rem_sum_le (K := K) hC0 hℓ1 hpos fun j ↦
    tayRemD_le P Q M j (hC0 j) (by linarith) (hC j d 1 (by linarith) (by norm_num))
  rw [← hBR] at hT2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hpos.le)]
  refine (abs_sub_sub_le ((hα d hd1).trans hEd) (hE2.trans hEd1)
    (delta_main_decomp P Q hP0 hKM hd0) ((abs_sub _ _).trans (add_le_add hT1 hT2))).trans ?_
  exact final_le hA0 hBL0 hBC0 hℓ1 hpos

end Papers.arxiv_2609_07802
