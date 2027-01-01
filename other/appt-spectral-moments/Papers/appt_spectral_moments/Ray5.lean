module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.Defs
public import Papers.appt_spectral_moments.Order2Master
public import Papers.appt_spectral_moments.AllRaysEngine2
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-!
# Ray5

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! ### Complete All-Real `p ≥ 2` Proof for Ray #129 `R₅ = (5, 1, 0, 0, 0, 0, 0, 0, 3)`

Ray `R₅` has spectrum `(9, 4, 3^{d-2}) / (3d + 7)`. It is the UNIQUE extreme ray of `C₆`
for which Order-2 excess-square dominance against `conv{RAY1, RAY2(k')}` fails at large `d`,
yet it is still strictly dominated by `max(firstMoment (3n) p, ratioMoment (3n) n p)` for
EVERY real `p ≥ 2` and EVERY `n ≥ 3`!

We prove this with ZERO derivatives and ZERO subinterval splitting via 5 clean convex-tangent cases:
1. `9 ≤ d ≤ 33`: Pure Two-Level Master Lemma vs `firstMoment d p` (`-d^2 + 34d + 52 > 0`).
2. `d ≥ 36, 2 ≤ p ≤ 5/2`: Bernoulli denominator reduction + convex tangent of `(1/2)^p` at `m =
5/2`.
3. `36 ≤ d ≤ 42, 5/2 ≤ p ≤ 3`: Bernoulli vs `firstMoment d p` + convex tangent of `p * 3^p`.
4. `d ≥ 45, 5/2 ≤ p ≤ 3`: Bernoulli denominator reduction + convex tangent of `(1/2)^p` at `m = 3`.
5. `d ≥ 36, p ≥ 3`: Either Bernoulli vs `firstMoment d p` holds, or `d^(p-1) m_p(R₅) <
(3/p)((4/3)^p - 1) ≤ (2/3)(3/4)^p + (1/3)(3/2)^p` (via convex tangents on `[3, 4]`, `[4, 5]`, and
`9*(8/9)^5 < 5` on `[5, ∞)`).
-/

/-- Ray #129 `R₅ = (5, 1, 0, 0, 0, 0, 0, 0, 3)` in `C₆`. -/
def rayR5 : Fin 9 → ℕ := ![5, 1, 0, 0, 0, 0, 0, 0, 3]

/-- Closed-form spectral moment of `R₅`:
`m_p(R₅; d, k) = (3^p + (4/3)^p + d - 2) / (d + 7/3)^p`. -/
theorem rayMoment_R5_eq (d k : ℕ) (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (p : ℝ) :
    rayMoment rayR5 d k p =
      ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) / ((d : ℝ) + 7 / 3) ^ p := by
  have htr : (rayTrace rayR5 d k : ℝ) = 3 * (d : ℝ) + 7 := by
    simp [rayTrace, rayR5, posVec, Fin.sum_univ_succ]
    ring
  have hsuf : ∀ r : Fin 9, raySuf rayR5 r = ![9, 4, 3, 3, 3, 3, 3, 3, 3] r := by decide
  have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk_cast : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hsum : rayMoment rayR5 d k p =
      (9 / (3 * (d : ℝ) + 7)) ^ p + (4 / (3 * (d : ℝ) + 7)) ^ p +
      ((d : ℝ) - 2) * (3 / (3 * (d : ℝ) + 7)) ^ p := by
    dsimp only [rayMoment]
    simp_rw [hsuf, htr]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]
    dsimp [blockMult]
    rw [hk_cast, hdk_cast]
    push_cast; ring
  rw [hsum]
  have hd_pos : (0 : ℝ) < (d : ℝ) + 7 / 3 := by positivity
  have h9 : (9 : ℝ) / (3 * (d : ℝ) + 7) = 3 / ((d : ℝ) + 7 / 3) := by
    field_simp [(by positivity : (3 : ℝ) * d + 7 ≠ 0), hd_pos.ne']; ring
  have h4 : (4 : ℝ) / (3 * (d : ℝ) + 7) = (4 / 3) / ((d : ℝ) + 7 / 3) := by
    field_simp [(by positivity : (3 : ℝ) * d + 7 ≠ 0), hd_pos.ne']
  have h3 : (3 : ℝ) / (3 * (d : ℝ) + 7) = 1 / ((d : ℝ) + 7 / 3) := by
    field_simp [(by positivity : (3 : ℝ) * d + 7 ≠ 0), hd_pos.ne']
  rw [h9, h4, h3,
      Real.div_rpow (by norm_num) hd_pos.le,
      Real.div_rpow (by norm_num) hd_pos.le,
      Real.div_rpow (by norm_num) hd_pos.le,
      Real.one_rpow]
  ring

/-- Helper: convex function `f` on `Set.univ` bounded by `0` at `a` and `b` satisfies `f p ≤ 0` on
    `[a, b]`. -/
private theorem convex_le_zero_on_Icc {f : ℝ → ℝ} {a b p : ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hab : a < b) (hap : a ≤ p) (hpb : p ≤ b) (ha : f a ≤ 0) (hb : f b ≤ 0) : f p ≤ 0 := by
  set t : ℝ := (p - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hap) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hpb a)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hcomb : (1 - t) • a + t • b = p := by
    simp only [smul_eq_mul, t]; field_simp [hba.ne']; ring
  have hle := hconv.2 (Set.mem_univ a) (Set.mem_univ b) h1t ht0 (by ring)
  rw [hcomb] at hle
  simp only [smul_eq_mul] at hle
  nlinarith

/-- Helper: `fun p => a ^ p` is convex on `Set.univ` for any `a > 0`. -/
private theorem convexOn_const_rpow {a : ℝ} (ha : 0 <
  a) : ConvexOn ℝ Set.univ (fun p : ℝ => a ^ p) := by
  have heq : (fun p : ℝ => a ^ p) = fun p => Real.exp (Real.log a * p) := by
    funext p; rw [Real.rpow_def_of_pos ha, mul_comm]
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  have harg : Real.log a * (u • x + v • y) = u • (Real.log a * x) + v • (Real.log a * y) := by
    simp only [smul_eq_mul]; ring
  dsimp only
  rw [harg]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv

/-- Helper: `fun p => c * p^2 + b * p + d` is convex on `Set.univ` for any `c ≥ 0`. -/
private theorem convexOn_quad {c b d : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun p : ℝ => c * p ^ 2 + b * p + d) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  have hid : (u * (c * x ^ 2 + b * x + d) + v * (c * y ^ 2 + b * y + d)) -
      (c * (u * x + v * y) ^ 2 + b * (u * x + v * y) + d) =
      c * u * v * (x - y) ^ 2 := by
    have hv1 : v = 1 - u := by linarith
    subst hv1; ring
  have hnn : 0 ≤ c * u * v * (x - y) ^ 2 := by positivity
  linarith

/-- Helper: tangent lower bound `a ^ p ≥ a ^ m * (1 + (p - m) * log a)` for all `a > 0`, `m, p :
    ℝ`. -/
private theorem const_rpow_ge_tangent {a : ℝ} (ha : 0 < a) (m p : ℝ) :
    a ^ m * (1 + (p - m) * Real.log a) ≤ a ^ p := by
  have hsplit : a ^ p = a ^ m * Real.exp (Real.log a * (p - m)) := by
    rw [← Real.rpow_def_of_pos ha, ← Real.rpow_add ha]; congr 1; ring
  rw [hsplit]
  have hexp : 1 + (p - m) * Real.log a ≤ Real.exp (Real.log a * (p - m)) := by
    linarith [Real.add_one_le_exp (Real.log a * (p - m))]
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ha.le m)

/-- Helper: `Real.log (3 / 2) < 41 / 100` (3-line Taylor bound!). -/
private theorem log_three_halves_lt : Real.log (3 / 2 : ℝ) < 41 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h4 := Real.sum_le_exp_of_nonneg (x := (41 / 100 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
  norm_num at h4
  linarith

/-- Helper: `1 < Real.log 3`. -/
private theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- Helper: exact evaluation of `a ^ (5/2 : ℝ) = a^2 * √a` for `a ≥ 0`. -/
private theorem rpow_five_halves {a : ℝ} (ha : 0 ≤ a) :
    a ^ (5 / 2 : ℝ) = a ^ 2 * Real.sqrt a := by
  by_cases h0 : a = 0
  · subst h0; simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hpos, Real.sqrt_eq_rpow]
    norm_cast

/-- Helper: Bernoulli reduction to `firstMoment d p` whenever `3*(d+2)*((4/3)^p - 1) ≤ p*(3^p + d
    - 1)`. -/
private theorem R5_le_firstMoment_of_bern {d k : ℕ} {p : ℝ}
    (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (hp : 2 ≤ p)
    (hbern : 3 * ((d : ℝ) + 2) * ((4 / 3 : ℝ) ^ p - 1) ≤ p * ((3 : ℝ) ^ p + (d : ℝ) - 1)) :
    rayMoment rayR5 d k p ≤ firstMoment d p := by
  rw [rayMoment_R5_eq d k hd hk1 hk2 p]
  dsimp only [firstMoment]
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hd7 : (0 : ℝ) < (d : ℝ) + 7 / 3 := by positivity
  have hnum1 : 0 < (3 : ℝ) ^ p + ((d : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  -- Bernoulli: `((d + 7/3) / (d + 2))^p = (1 + 1/(3(d+2)))^p ≥ 1 + p/(3(d+2))`.
  have hpow_lb : 1 + p / (3 * ((d : ℝ) + 2)) ≤ (((d : ℝ) + 7 / 3) / ((d : ℝ) + 2)) ^ p := by
    have hrew : ((d : ℝ) + 7 / 3) / ((d : ℝ) + 2) = 1 + 1 / (3 * ((d : ℝ) + 2)) := by
      field_simp [hd2.ne']; ring
    rw [hrew]
    have hb := bern_rpow (x := 1 / (3 * ((d : ℝ) + 2)))
      (by linarith [div_pos one_pos (by positivity : (0 : ℝ) <
        3 * ((d : ℝ) + 2))]) (by linarith : (1 : ℝ) ≤ p)
    linarith [hb, show p * (1 / (3 * ((d : ℝ) + 2))) = p / (3 * ((d : ℝ) + 2)) by ring]
  rw [Real.div_rpow hd7.le hd2.le, le_div_iff₀ (Real.rpow_pos_of_pos hd2 p)] at hpow_lb
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd7 p) (Real.rpow_pos_of_pos hd2 p)]
  -- Need `(3^p + (4/3)^p + d - 2) * (d + 2)^p ≤ (3^p + d - 1) * (d + 7/3)^p`.
  -- From `hbern`: `(3^p + (4/3)^p + d - 2) ≤ (3^p + d - 1) * (1 + p / (3*(d+2)))`.
  have hstep : (3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2) ≤
      ((3 : ℝ) ^ p + ((d : ℝ) - 1)) * (1 + p / (3 * ((d : ℝ) + 2))) := by
    have hmul : (3 * ((d : ℝ) + 2)) * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) ≤
        (3 * ((d : ℝ) + 2)) * (((3 : ℝ) ^ p + ((d : ℝ) - 1)) * (1 + p / (3 * ((d : ℝ) +
          2)))) := by
      have hR : (3 * ((d : ℝ) + 2)) * (((3 : ℝ) ^ p + ((d : ℝ) - 1)) * (1 + p / (3 * ((d : ℝ) +
        2)))) =
          (3 * ((d : ℝ) + 2)) * ((3 : ℝ) ^ p + ((d : ℝ) - 1)) + p * ((3 : ℝ) ^ p +
            (d : ℝ) - 1) := by
        field_simp [hd2.ne']; ring
      rw [hR]; linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  calc ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) * ((d : ℝ) + 2) ^ p
      ≤ ((3 : ℝ) ^ p + ((d : ℝ) - 1)) * (1 + p / (3 * ((d : ℝ) + 2))) * ((d : ℝ) + 2) ^ p :=
        mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hd2.le p)
    _ = ((3 : ℝ) ^ p + ((d : ℝ) - 1)) * ((1 + p / (3 * ((d : ℝ) + 2))) * ((d : ℝ) + 2) ^ p) :=
      by ring
    _ ≤ ((3 : ℝ) ^ p + ((d : ℝ) - 1)) * ((d : ℝ) + 7 / 3) ^ p :=
        mul_le_mul_of_nonneg_left hpow_lb hnum1.le

/-- Helper: exact expression for `d^(p-1) * ratioMoment (3*n) n p`. -/
private theorem ratioMoment_third_eq (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    ((3 * n : ℕ) : ℝ) ^ (p - 1) * ratioMoment (3 * n) n p =
      (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p := by
  dsimp only [ratioMoment]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  have hcast : ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) := by push_cast; ring
  rw [hcast]
  have hsum : 3 * (n : ℝ) + (n : ℝ) = 4 * (n : ℝ) := by ring
  have hsub : 3 * (n : ℝ) - (n : ℝ) = 2 * (n : ℝ) := by ring
  rw [hsum, hsub]
  have hpow3 : (3 * (n : ℝ)) ^ (p - 1) = (3 * (n : ℝ)) ^ p / (3 * (n : ℝ)) := by
    rw [Real.rpow_sub h3n_pos, Real.rpow_one]
  rw [hpow3]
  have hdiv1 : (3 * (n : ℝ)) ^ p / (4 * (n : ℝ)) ^ p = (3 / 4 : ℝ) ^ p := by
    rw [← Real.div_rpow h3n_pos.le h4n_pos.le]; congr 1; field_simp [hn_pos.ne']
  have hdiv2 : (3 * (n : ℝ)) ^ p * (2 : ℝ) ^ p / (4 * (n : ℝ)) ^ p = (3 / 2 : ℝ) ^ p := by
    rw [← Real.mul_rpow h3n_pos.le (by norm_num), ← Real.div_rpow (by positivity) h4n_pos.le]
    congr 1; field_simp [hn_pos.ne']; ring
  have h4p_ne : (4 * (n : ℝ)) ^ p ≠ 0 := (Real.rpow_pos_of_pos h4n_pos p).ne'
  calc (3 * (n : ℝ)) ^ p / (3 * (n : ℝ)) * (((n : ℝ) * (2 : ℝ) ^ p +
    2 * (n : ℝ)) / (4 * (n : ℝ)) ^ p)
      = (2 / 3) * ((3 * (n : ℝ)) ^ p / (4 * (n : ℝ)) ^ p) +
        (1 / 3) * ((3 * (n : ℝ)) ^ p * (2 : ℝ) ^ p / (4 * (n : ℝ)) ^ p) := by
          field_simp [hn_pos.ne', h4p_ne]; ring
    _ = (2 / 3) * (3 / 4 : ℝ) ^ p + (1 / 3) * (3 / 2 : ℝ) ^ p := by rw [hdiv1, hdiv2]

/-- Helper: Bernoulli denominator reduction for `R₅` against `ratioMoment (3*n) n p` for `d =
  3*n ≥ d0`:
if `(3*d0 - 6)*(2/3)^p + 3*2^p + 3*(8/9)^p ≤ (d0 + 7*p/3)*(1 + 2*(1/2)^p)`, then `rayMoment rayR5
(3*n) k p ≤ ratioMoment (3*n) n p`! -/
private theorem R5_le_ratio_of_scaled {n k d0 : ℕ} {p : ℝ}
    (hn : 3 ≤ n) (hd0 : d0 ≤ 3 * n) (hd0_pos : 1 ≤ d0)
    (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) (hp : 2 ≤ p)
    (hineq : (3 * (d0 : ℝ) - 6) * (2 / 3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p + 3 * (8 / 9 : ℝ) ^ p ≤
      ((d0 : ℝ) + 7 * p / 3) * (1 + 2 * (1 / 2 : ℝ) ^ p)) :
    rayMoment rayR5 (3 * n) k p ≤ ratioMoment (3 * n) n p := by
  set d : ℕ := 3 * n
  have hd9 : 9 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdp_pos : (0 : ℝ) < (d : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hd_pos _
  -- Show `d^(p-1) * rayMoment rayR5 d k p ≤ d^(p-1) * ratioMoment d n p`.
  rw [← mul_le_mul_iff_right₀ hdp_pos, ratioMoment_third_eq n (by omega) p,
      rayMoment_R5_eq d k hd9 hk1 hk2 p]
  -- Bernoulli: `(d + 7/3)^p = d^p * (1 + 7/(3d))^p ≥ d^(p-1) * (d + 7p/3)`.
  have hbern_den : (d : ℝ) ^ (p - 1) * ((d : ℝ) + 7 * p / 3) ≤ ((d : ℝ) + 7 / 3) ^ p := by
    have h1 : (d : ℝ) + 7 / 3 = (d : ℝ) * (1 + 7 / (3 * (d : ℝ))) := by field_simp [hd_pos.ne']
    rw [h1, Real.mul_rpow hd_pos.le (by positivity)]
    have hb := bern_rpow (x := 7 / (3 * (d : ℝ)))
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 7) (by positivity : (0 : ℝ) <
        3 * (d : ℝ))]) (by linarith : (1 : ℝ) ≤ p)
    have hsplit : (d : ℝ) ^ p = (d : ℝ) ^ (p - 1) * (d : ℝ) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one, div_mul_cancel₀ _ hd_pos.ne']
    rw [hsplit]
    have hR : (d : ℝ) ^ (p - 1) * ((d : ℝ) + 7 * p / 3) =
        (d : ℝ) ^ (p - 1) * (d : ℝ) * (1 + p * (7 / (3 * (d : ℝ)))) := by
      field_simp [hd_pos.ne']
    rw [hR]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hnum_pos : 0 < (3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2) := by
    have : (0 : ℝ) < (3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have : (0 : ℝ) < (4 / 3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd9
    linarith
  have hstep1 : (d : ℝ) ^ (p - 1) * (((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p +
    ((d : ℝ) - 2)) / ((d : ℝ) + 7 / 3) ^ p) ≤
      ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) / ((d : ℝ) + 7 * p / 3) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) p) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hbern_den hnum_pos.le
    linarith
  -- Monotonicity in `d ≥ d0`: since `3^p + (4/3)^p - 2 - 7p/3 > 0` for all `p ≥ 2`!
  have h3p_ge : 9 * (p - 1) ≤ (3 : ℝ) ^ p := by
    have ht := const_rpow_ge_tangent (a := (3 : ℝ)) (by norm_num) 2 p
    have h32 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    rw [h32] at ht
    have hlog := one_lt_log_three
    nlinarith
  have h43_ge : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
  have hdiff_pos : 0 ≤ (3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p - 2 - 7 * p / 3 := by linarith
  have hstep2 : ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) / ((d : ℝ) + 7 * p / 3) ≤
      ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d0 : ℝ) - 2)) / ((d0 : ℝ) + 7 * p / 3) := by
    have hd0_le : (d0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
    have hd0_p : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast (by omega : 0 < d0)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Multiply `hineq` by `(3/2)^p / (3 * (d0 + 7p/3))`!
  have hstep3 : ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d0 : ℝ) - 2)) / ((d0 : ℝ) + 7 * p / 3) ≤
      (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p := by
    have hd0_p : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast (by omega : 0 < d0)
    have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hineq h32_pos.le
    have h23 : (2 / 3 : ℝ) ^ p * (3 / 2 : ℝ) ^ p = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ^ p * (3 / 2 : ℝ) ^ p = (3 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
    have h89 : (8 / 9 : ℝ) ^ p * (3 / 2 : ℝ) ^ p = (4 / 3 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
    have h12 : (1 / 2 : ℝ) ^ p * (3 / 2 : ℝ) ^ p = (3 / 4 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
    have hL : ((3 * (d0 : ℝ) - 6) * (2 / 3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p +
      3 * (8 / 9 : ℝ) ^ p) * (3 / 2 : ℝ) ^ p =
        3 * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d0 : ℝ) - 2)) := by
      calc ((3 * (d0 : ℝ) - 6) * (2 / 3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p +
        3 * (8 / 9 : ℝ) ^ p) * (3 / 2 : ℝ) ^ p
          = (3 * (d0 : ℝ) - 6) * ((2 / 3 : ℝ) ^ p * (3 / 2 : ℝ) ^ p) +
            3 * ((2 : ℝ) ^ p * (3 / 2 : ℝ) ^ p) + 3 * ((8 / 9 : ℝ) ^ p * (3 / 2 : ℝ) ^ p) :=
              by ring
        _ = (3 * (d0 : ℝ) - 6) * 1 + 3 * (3 : ℝ) ^ p + 3 * (4 / 3 : ℝ) ^ p := by rw [h23, h2, h89]
        _ = 3 * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d0 : ℝ) - 2)) := by ring
    have hR : ((d0 : ℝ) + 7 * p / 3) * (1 + 2 * (1 / 2 : ℝ) ^ p) * (3 / 2 : ℝ) ^ p =
        3 * (((2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p) * ((d0 : ℝ) +
          7 * p / 3)) := by
      calc ((d0 : ℝ) + 7 * p / 3) * (1 + 2 * (1 / 2 : ℝ) ^ p) * (3 / 2 : ℝ) ^ p
          = ((d0 : ℝ) + 7 * p / 3) * ((3 / 2 : ℝ) ^ p +
            2 * ((1 / 2 : ℝ) ^ p * (3 / 2 : ℝ) ^ p)) := by ring
        _ = ((d0 : ℝ) + 7 * p / 3) * ((3 / 2 : ℝ) ^ p + 2 * (3 / 4 : ℝ) ^ p) := by rw [h12]
        _ = 3 * (((2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p) * ((d0 : ℝ) +
          7 * p / 3)) := by ring
    linarith
  exact hstep1.trans (hstep2.trans hstep3)

private theorem rayR5_case2 {n k : ℕ} {p : ℝ} (hn : 3 ≤ n) (hn12 : 12 ≤ n)
    (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) (hp : 2 ≤ p) (hp25 : p ≤ 5 / 2) :
    rayMoment rayR5 (3 * n) k p ≤ ratioMoment (3 * n) n p := by
  have hs2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (14143 / 10000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply R5_le_ratio_of_scaled (d0 := 36) hn (by omega) (by norm_num) hk1 hk2 hp
  have hhalf : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) * (1 + (5 / 2 - p) * (693 / 1000)) ≤
    (1 / 2 : ℝ) ^ p := by
    have ht := const_rpow_ge_tangent (a := (1 / 2 : ℝ)) (by norm_num) (5 / 2) p
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog] at ht
    have h1 : (5 / 2 - p) * (693 / 1000) ≤ (p - 5 / 2) * (-Real.log 2) := by nlinarith
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  set c : ℝ := (1 / 2 : ℝ) ^ (5 / 2 : ℝ)
  have hc_eq : c = Real.sqrt 2 / 8 := by
    dsimp only [c]; rw [rpow_five_halves (by norm_num), Real.sqrt_div (by norm_num),
      Real.sqrt_one]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; nlinarith
  have hphi_le : (3 * (36 : ℝ) - 6) * (2 / 3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p + 3 * (8 / 9 : ℝ) ^ p -
      ((36 : ℝ) + 7 * p / 3) * (1 + 2 * (1 / 2 : ℝ) ^ p) ≤
      (102 * (2 / 3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p + 3 * (8 / 9 : ℝ) ^ p) +
      ((14 / 3 * c * (693 / 1000)) * p ^ 2 +
        (-(7 / 3) * (1 + 2 * c + 5 * c * (693 / 1000)) + 72 * c * (693 / 1000)) * p +
        (-36 * (1 + 2 * c + 5 * c * (693 / 1000)))) := by
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (36 + 7 * p / 3))
    linarith
  let Φ : ℝ → ℝ := fun q =>
    (102 * (2 / 3 : ℝ) ^ q + 3 * (2 : ℝ) ^ q + 3 * (8 / 9 : ℝ) ^ q) +
    ((14 / 3 * c * (693 / 1000)) * q ^ 2 +
      (-(7 / 3) * (1 + 2 * c + 5 * c * (693 / 1000)) + 72 * c * (693 / 1000)) * q +
      (-36 * (1 + 2 * c + 5 * c * (693 / 1000))))
  have hconv : ConvexOn ℝ Set.univ Φ :=
    (((convexOn_const_rpow (by norm_num : (0 : ℝ) < 2 / 3)).smul (by norm_num : (0 : ℝ) ≤
      102)).add
      ((convexOn_const_rpow (by norm_num : (0 : ℝ) < 2)).smul (by norm_num : (0 : ℝ) ≤ 3))).add
      ((convexOn_const_rpow (by norm_num : (0 : ℝ) < 8 / 9)).smul (by norm_num : (0 : ℝ) ≤
        3)) |>.add
      (convexOn_quad (by dsimp only [c]; positivity))
  have hΦ2 : Φ 2 ≤ 0 := by
    dsimp only [Φ]; rw [hc_eq]; norm_num; linarith [hs2_lo, hs2_hi]
  have hΦ25 : Φ (5 / 2) ≤ 0 := by
    dsimp only [Φ]
    rw [rpow_five_halves (by norm_num), rpow_five_halves (by norm_num),
      rpow_five_halves (by norm_num),
        hc_eq, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hs9, hs8]
    have hr23 : Real.sqrt 2 / Real.sqrt 3 < 14143 / 17320 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hs2_hi, hs3_lo]
    linarith [hs2_lo, hs2_hi, hr23]
  have hle0 := convex_le_zero_on_Icc hconv (by norm_num) hp hp25 hΦ2 hΦ25
  dsimp only [Φ] at hle0
  linarith

private theorem rayR5_case3 {n k : ℕ} {p : ℝ} (hn : 3 ≤ n) (hn14 : n ≤ 14)
    (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) (hp25 : 5 / 2 ≤ p) (hp3 : p ≤ 3) :
    rayMoment rayR5 (3 * n) k p ≤ firstMoment (3 * n) p := by
  have hs3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  apply R5_le_firstMoment_of_bern (by omega) hk1 hk2 (by linarith)
  have hd_le : ((3 * n : ℕ) : ℝ) ≤ 42 := by exact_mod_cast (by omega : 3 * n ≤ 42)
  have h43_25 : (4 / 3 : ℝ) ^ (5 / 2 : ℝ) = (16 / 9 : ℝ) * (2 / Real.sqrt 3) := by
    rw [rpow_five_halves (by norm_num), Real.sqrt_div (by norm_num)]
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [hs4]; ring
  have h3_25 : (3 : ℝ) ^ (5 / 2 : ℝ) = 9 * Real.sqrt 3 := by
    rw [rpow_five_halves (by norm_num)]; ring
  have h43_gt2 : (2 : ℝ) < (4 / 3 : ℝ) ^ p := by
    have h1 : (4 / 3 : ℝ) ^ (5 / 2 : ℝ) ≤ (4 / 3 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hp25
    rw [h43_25] at h1
    have h2 : (2 : ℝ) < (16 / 9 : ℝ) * (2 / Real.sqrt 3) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; linarith [hs3_hi]
    linarith [h1, h2]
  have hreduce_d : 3 * (((3 * n : ℕ) : ℝ) + 2) * ((4 / 3 : ℝ) ^ p - 1) - p * ((3 : ℝ) ^ p +
    ((3 * n : ℕ) : ℝ) - 1) ≤
      132 * ((4 / 3 : ℝ) ^ p - 1) - p * ((3 : ℝ) ^ p + 41) := by
    have hcoeff : 0 < 3 * ((4 / 3 : ℝ) ^ p - 1) - p := by linarith [h43_gt2, hp3]
    nlinarith [hcoeff, hd_le]
  have hp3p : (9 * Real.sqrt 3) * (5 / 2 + 7 / 2 * (p - 5 / 2)) ≤ p * (3 : ℝ) ^ p := by
    have ht := const_rpow_ge_tangent (a := (3 : ℝ)) (by norm_num) (5 / 2) p
    rw [h3_25] at ht
    have h1 : (9 * Real.sqrt 3) * (1 + (p - 5 / 2)) ≤ (3 : ℝ) ^ p := by
      have hlog := one_lt_log_three
      have hstep : 1 + (p - 5 / 2) ≤ 1 + (p - 5 / 2) * Real.log 3 := by nlinarith [hlog, hp25]
      exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans ht
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ p)
    have hsq : 0 ≤ (9 * Real.sqrt 3) * (p - 5 / 2) ^ 2 := by positivity
    have hid : p * ((9 * Real.sqrt 3) * (1 + (p - 5 / 2))) -
        (9 * Real.sqrt 3) * (5 / 2 + 7 / 2 * (p - 5 / 2)) =
        (9 * Real.sqrt 3) * (p - 5 / 2) ^ 2 := by ring
    linarith [h2, hsq, hid]
  let B : ℝ → ℝ := fun q =>
    132 * (4 / 3 : ℝ) ^ q + (0 * q ^ 2 + (-41 - 7 / 2 * (9 * Real.sqrt 3)) * q +
      (-132 + 25 / 4 * (9 * Real.sqrt 3)))
  have hconvB : ConvexOn ℝ Set.univ B :=
    ((convexOn_const_rpow (by norm_num : (0 : ℝ) < 4 / 3)).smul (by norm_num : (0 : ℝ) ≤ 132)).add
      (convexOn_quad le_rfl)
  have hB25 : B (5 / 2) ≤ 0 := by
    dsimp only [B]; rw [h43_25]
    have h2s : 2 / Real.sqrt 3 < 2 / (17320 / 10000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_lo
    linarith [hs3_lo, h2s]
  have hB3 : B 3 ≤ 0 := by
    dsimp only [B]
    have h43 : (4 / 3 : ℝ) ^ (3 : ℝ) = 64 / 27 := by norm_num
    rw [h43]; linarith [hs3_lo]
  have hBle := convex_le_zero_on_Icc hconvB (by norm_num) hp25 hp3 hB25 hB3
  dsimp only [B] at hBle
  linarith [hreduce_d, hp3p, hBle]

private theorem rayR5_case4 {n k : ℕ} {p : ℝ} (hn : 3 ≤ n) (hn15 : 15 ≤ n)
    (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) (hp25 : 5 / 2 ≤ p) (hp3 : p ≤ 3) :
    rayMoment rayR5 (3 * n) k p ≤ ratioMoment (3 * n) n p := by
  have hs2_hi : Real.sqrt 2 < (14143 / 10000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply R5_le_ratio_of_scaled (d0 := 45) hn (by omega) (by norm_num) hk1 hk2 (by linarith)
  have hhalf : (1 / 8 : ℝ) * (1 + (3 - p) * (693 / 1000)) ≤ (1 / 2 : ℝ) ^ p := by
    have ht := const_rpow_ge_tangent (a := (1 / 2 : ℝ)) (by norm_num) 3 p
    have h18 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [h18, hlog] at ht
    nlinarith [ht, hp3, hlog2_lo]
  let Ψ : ℝ → ℝ := fun q =>
    (129 * (2 / 3 : ℝ) ^ q + 3 * (2 : ℝ) ^ q + 3 * (8 / 9 : ℝ) ^ q) +
    ((7 / 12 * (693 / 1000)) * q ^ 2 +
      (-(7 / 3) * (5 / 4 + 3 / 4 * (693 / 1000)) + 45 / 4 * (693 / 1000)) * q +
      (-45 * (5 / 4 + 3 / 4 * (693 / 1000))))
  have hconvΨ : ConvexOn ℝ Set.univ Ψ :=
    (((convexOn_const_rpow (by norm_num : (0 : ℝ) < 2 / 3)).smul (by norm_num : (0 : ℝ) ≤
      129)).add
      ((convexOn_const_rpow (by norm_num : (0 : ℝ) < 2)).smul (by norm_num : (0 : ℝ) ≤ 3))).add
      ((convexOn_const_rpow (by norm_num : (0 : ℝ) < 8 / 9)).smul (by norm_num : (0 : ℝ) ≤
        3)) |>.add
      (convexOn_quad (by norm_num))
  have hΨ25 : Ψ (5 / 2) ≤ 0 := by
    dsimp only [Ψ]
    rw [rpow_five_halves (by norm_num), rpow_five_halves (by norm_num),
      rpow_five_halves (by norm_num),
        Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hs9, hs8]
    have hr23 : Real.sqrt 2 / Real.sqrt 3 < 14143 / 17320 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hs2_hi, hs3_lo]
    linarith [hs2_hi, hr23]
  have hΨ3 : Ψ 3 ≤ 0 := by dsimp only [Ψ]; norm_num
  have hΨle := convex_le_zero_on_Icc hconvΨ (by norm_num) hp25 hp3 hΨ25 hΨ3
  dsimp only [Ψ] at hΨle
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (45 + 7 * p / 3))
  linarith

private theorem rayR5_case5 {n k : ℕ} {p : ℝ} (hn : 3 ≤ n)
    (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6) (hp3 : 3 < p) :
    rayMoment rayR5 (3 * n) k p ≤ max (firstMoment (3 * n) p) (ratioMoment (3 * n) n p) := by
  have hlog2_hi : Real.log 2 < (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog32_hi : Real.log (3 / 2 : ℝ) < 41 / 100 := log_three_halves_lt
  by_cases hbern : 3 * (((3 * n : ℕ) : ℝ) + 2) * ((4 / 3 : ℝ) ^ p - 1) ≤
      p * ((3 : ℝ) ^ p + ((3 * n : ℕ) : ℝ) - 1)
  · exact le_trans (R5_le_firstMoment_of_bern (by omega) hk1 hk2 (by linarith) hbern)
      (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hbern
    set d : ℕ := 3 * n
    have hd9 : 9 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdp_pos : (0 : ℝ) < (d : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hd_pos _
    rw [← mul_le_mul_iff_right₀ hdp_pos, ratioMoment_third_eq n (by omega) p,
        rayMoment_R5_eq d k hd9 hk1 hk2 p]
    have hstep5a : (d : ℝ) ^ (p - 1) * (((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p +
      ((d : ℝ) - 2)) / ((d : ℝ) + 7 / 3) ^ p) ≤
        (3 / p) * ((4 / 3 : ℝ) ^ p - 1) := by
      have hbern_den : (d : ℝ) ^ (p - 1) * ((d : ℝ) + 7 * p / 3) ≤ ((d : ℝ) + 7 / 3) ^ p := by
        have h1 : (d : ℝ) + 7 / 3 = (d : ℝ) * (1 + 7 / (3 * (d : ℝ))) := by
          field_simp [hd_pos.ne']
        rw [h1, Real.mul_rpow hd_pos.le (by positivity)]
        have hb := bern_rpow (x := 7 / (3 * (d : ℝ)))
          (by linarith [div_pos (by norm_num : (0 : ℝ) < 7) (by positivity : (0 : ℝ) <
            3 * (d : ℝ))]) (by linarith : (1 : ℝ) ≤ p)
        have hsplit : (d : ℝ) ^ p = (d : ℝ) ^ (p - 1) * (d : ℝ) := by
          rw [Real.rpow_sub hd_pos, Real.rpow_one, div_mul_cancel₀ _ hd_pos.ne']
        rw [hsplit]
        have hR : (d : ℝ) ^ (p - 1) * ((d : ℝ) + 7 * p / 3) =
            (d : ℝ) ^ (p - 1) * (d : ℝ) * (1 + p * (7 / (3 * (d : ℝ)))) := by
          field_simp [hd_pos.ne']
        rw [hR]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      have h43_gt1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
      have hnum_ub : p * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) ≤
          (3 * (d : ℝ) + 6 + p) * ((4 / 3 : ℝ) ^ p - 1) := by linarith
      have hnum_ub2 : p * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2)) ≤
          3 * ((d : ℝ) + 7 * p / 3) * ((4 / 3 : ℝ) ^ p - 1) := by nlinarith
      have hden_pos : (0 : ℝ) < ((d : ℝ) + 7 / 3) ^ p := Real.rpow_pos_of_pos (by positivity) p
      rw [← mul_div_assoc, div_le_iff₀ hden_pos]
      have hmul1 : p * ((d : ℝ) ^ (p - 1) * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2))) ≤
          3 * ((d : ℝ) ^ (p - 1) * ((d : ℝ) + 7 * p / 3)) * ((4 / 3 : ℝ) ^ p - 1) := by
        have h := mul_le_mul_of_nonneg_left hnum_ub2 hdp_pos.le; linarith
      have hmul2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern_den (by norm_num : (0 : ℝ) ≤
        3))
        (sub_nonneg.mpr h43_gt1)
      have hcomb : p * ((d : ℝ) ^ (p - 1) * ((3 : ℝ) ^ p + (4 / 3 : ℝ) ^ p + ((d : ℝ) - 2))) ≤
          3 * ((d : ℝ) + 7 / 3) ^ p * ((4 / 3 : ℝ) ^ p - 1) := hmul1.trans hmul2
      have hp0 : 0 < p := by linarith
      have hrew : p * ((3 / p) * ((4 / 3 : ℝ) ^ p - 1) * ((d : ℝ) + 7 / 3) ^ p) =
          3 * ((d : ℝ) + 7 / 3) ^ p * ((4 / 3 : ℝ) ^ p - 1) := by field_simp [hp0.ne']
      exact le_of_mul_le_mul_left (hrew.symm ▸ hcomb) hp0
    have hstep5b : (3 / p) * ((4 / 3 : ℝ) ^ p - 1) ≤
        (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p := by
      have hkey : 9 * (8 / 9 : ℝ) ^ p - 9 * (2 / 3 : ℝ) ^ p - p - 2 * p * (1 / 2 : ℝ) ^ p ≤
        0 := by
        by_cases hp4 : p ≤ 4
        · have h23 : (8 / 27 : ℝ) * (1 - (p - 3) * (41 / 100)) ≤ (2 / 3 : ℝ) ^ p := by
            have ht := const_rpow_ge_tangent (a := (2 / 3 : ℝ)) (by norm_num) 3 p
            have h827 : (2 / 3 : ℝ) ^ (3 : ℝ) = 8 / 27 := by norm_num
            have hlog : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
              rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
            rw [h827, hlog] at ht; nlinarith
          have h12 : (1 / 8 : ℝ) * (1 - (p - 3) * (694 / 1000)) ≤ (1 / 2 : ℝ) ^ p := by
            have ht := const_rpow_ge_tangent (a := (1 / 2 : ℝ)) (by norm_num) 3 p
            have h18 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
            have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
            rw [h18, hlog] at ht; nlinarith
          have hp12 : 6 * ((1 / 8 : ℝ) * (1 - (p - 3) * (694 / 1000))) ≤
            2 * p * (1 / 2 : ℝ) ^ p := by
            have hnn : 0 ≤ (1 / 8 : ℝ) * (1 - (p - 3) * (694 / 1000)) := by nlinarith
            have h1 : 6 * ((1 / 8 : ℝ) * (1 - (p - 3) * (694 / 1000))) ≤ 6 * (1 / 2 : ℝ) ^ p :=
              by nlinarith
            have h2 : 6 * (1 / 2 : ℝ) ^ p ≤ 2 * p * (1 / 2 : ℝ) ^ p :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by norm_num) p)
            linarith
          let G1 : ℝ → ℝ := fun q =>
            9 * (8 / 9 : ℝ) ^ q + (0 * q ^ 2 + (8 / 3 * (41 / 100) +
              3 / 4 * (694 / 1000) - 1) * q +
              (-8 / 3 * (1 + 3 * (41 / 100)) - 3 / 4 * (1 + 3 * (694 / 1000))))
          have hconvG1 : ConvexOn ℝ Set.univ G1 :=
            ((convexOn_const_rpow (by norm_num : (0 : ℝ) < 8 / 9)).smul (by norm_num : (0 : ℝ) ≤
              9)).add
              (convexOn_quad le_rfl)
          have hG1_3 : G1 3 ≤ 0 := by dsimp only [G1]; norm_num
          have hG1_4 : G1 4 ≤ 0 := by dsimp only [G1]; norm_num
          have hG1_le := convex_le_zero_on_Icc hconvG1 (by norm_num) hp3.le hp4 hG1_3 hG1_4
          dsimp only [G1] at hG1_le
          linarith
        · push Not at hp4
          by_cases hp5 : p ≤ 5
          · have h23 : (16 / 81 : ℝ) * (1 - (p - 4) * (41 / 100)) ≤ (2 / 3 : ℝ) ^ p := by
              have ht := const_rpow_ge_tangent (a := (2 / 3 : ℝ)) (by norm_num) 4 p
              have h16 : (2 / 3 : ℝ) ^ (4 : ℝ) = 16 / 81 := by norm_num
              have hlog : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
                rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
              rw [h16, hlog] at ht; nlinarith
            let G2 : ℝ → ℝ := fun q =>
              9 * (8 / 9 : ℝ) ^ q + (0 * q ^ 2 + (16 / 9 * (41 / 100) - 1) * q +
                (-16 / 9 * (1 + 4 * (41 / 100))))
            have hconvG2 : ConvexOn ℝ Set.univ G2 :=
              ((convexOn_const_rpow (by norm_num : (0 : ℝ) <
                8 / 9)).smul (by norm_num : (0 : ℝ) ≤ 9)).add
                (convexOn_quad le_rfl)
            have hG2_4 : G2 4 ≤ 0 := by dsimp only [G2]; norm_num
            have hG2_5 : G2 5 ≤ 0 := by dsimp only [G2]; norm_num
            have hG2_le := convex_le_zero_on_Icc hconvG2 (by norm_num) hp4.le hp5 hG2_4 hG2_5
            dsimp only [G2] at hG2_le
            have hnn : 0 ≤ 2 * p * (1 / 2 : ℝ) ^ p := by positivity
            linarith
          · push Not at hp5
            have h89 : (8 / 9 : ℝ) ^ p ≤ (8 / 9 : ℝ) ^ (5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp5.le
            have h5 : (9 : ℝ) * (8 / 9 : ℝ) ^ (5 : ℝ) < 5 := by norm_num
            have hnn1 : 0 ≤ 9 * (2 / 3 : ℝ) ^ p := by positivity
            have hnn2 : 0 ≤ 2 * p * (1 / 2 : ℝ) ^ p := by positivity
            linarith
      have hfac_pos : 0 < 3 * p * (2 / 3 : ℝ) ^ p := by positivity
      have hL : 3 * p * (2 / 3 : ℝ) ^ p * ((3 / p) * ((4 / 3 : ℝ) ^ p - 1)) =
          9 * (8 / 9 : ℝ) ^ p - 9 * (2 / 3 : ℝ) ^ p := by
        have h43 : (2 / 3 : ℝ) ^ p * (4 / 3 : ℝ) ^ p = (8 / 9 : ℝ) ^ p := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
        have hpne : p ≠ 0 := by linarith
        calc 3 * p * (2 / 3 : ℝ) ^ p * ((3 / p) * ((4 / 3 : ℝ) ^ p - 1))
            = 9 * ((2 / 3 : ℝ) ^ p * (4 / 3 : ℝ) ^ p) - 9 * (2 / 3 : ℝ) ^ p := by
              field_simp [hpne]; ring
          _ = 9 * (8 / 9 : ℝ) ^ p - 9 * (2 / 3 : ℝ) ^ p := by rw [h43]
      have hR : 3 * p * (2 / 3 : ℝ) ^ p * ((2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p +
        (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p) =
          p + 2 * p * (1 / 2 : ℝ) ^ p := by
        have h34 : (2 / 3 : ℝ) ^ p * (3 / 4 : ℝ) ^ p = (1 / 2 : ℝ) ^ p := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
        have h32 : (2 / 3 : ℝ) ^ p * (3 / 2 : ℝ) ^ p = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        calc 3 * p * (2 / 3 : ℝ) ^ p * ((2 / 3 : ℝ) * (3 / 4 : ℝ) ^ p +
          (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ p)
            = 2 * p * ((2 / 3 : ℝ) ^ p * (3 / 4 : ℝ) ^ p) +
              p * ((2 / 3 : ℝ) ^ p * (3 / 2 : ℝ) ^ p) := by ring
          _ = p + 2 * p * (1 / 2 : ℝ) ^ p := by rw [h34, h32]; ring
      exact le_of_mul_le_mul_left (by linarith) hfac_pos
    exact hstep5a.trans hstep5b

/-- **Universal All-Real `p ≥ 2` Domination Theorem for Ray #129 `R₅ = (5, 1, 0, 0, 0, 0, 0, 0,
  3)`:**
For EVERY integer `n ≥ 3`, EVERY admissible `3 ≤ k ≤ 3n - 6`, and EVERY real `p ≥ 2`,
`rayMoment rayR5 (3n) k p ≤ max (firstMoment (3n) p) (ratioMoment (3n) n p)`! -/
theorem rayR5_dominated_all_p (n k : ℕ) (hn : 3 ≤ n) (hk1 : 3 ≤ k) (hk2 : k ≤ 3 * n - 6)
    (p : ℝ) (hp : 2 ≤ p) :
    rayMoment rayR5 (3 * n) k p ≤ max (firstMoment (3 * n) p) (ratioMoment (3 * n) n p) := by
  by_cases hn11 : n ≤ 11
  · -- Case 1: `n ≤ 11` (`9 ≤ d ≤ 33`): Pure Two-Level Master Lemma vs `firstMoment (3*n) p`!
    refine le_trans ?_ (le_max_left _ _)
    set d : ℕ := 3 * n
    have hd9 : 9 ≤ d := by omega
    have hd33 : d ≤ 33 := by omega
    have hdR9 : (9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd9
    have hdR33 : (d : ℝ) ≤ 33 := by exact_mod_cast hd33
    let w : Fin 3 → ℝ := ![1, 1, (d : ℝ) - 2]
    let x : Fin 3 → ℝ := ![9 / (3 * (d : ℝ) + 7), 4 / (3 * (d : ℝ) + 7), 3 / (3 * (d : ℝ) + 7)]
    let w1 : Fin 2 → ℝ := ![1, (d : ℝ) - 1]
    let x1 : Fin 2 → ℝ := ![3 / ((d : ℝ) + 2), 1 / ((d : ℝ) + 2)]
    have hL_eq : rayMoment rayR5 d k p = ∑ i : Fin 3, w i * (x i) ^ p := by
      rw [rayMoment_R5_eq d k hd9 hk1 hk2 p, Fin.sum_univ_three]
      dsimp [w, x]
      have hd7 : (0 : ℝ) < (d : ℝ) + 7 / 3 := by positivity
      have h9 : (9 : ℝ) / (3 * (d : ℝ) + 7) = 3 / ((d : ℝ) + 7 / 3) := by
        field_simp [(by positivity : 3*(d:ℝ)+7 ≠ 0), hd7.ne']; ring
      have h4 : (4 : ℝ) / (3 * (d : ℝ) + 7) = (4 / 3) / ((d : ℝ) + 7 / 3) := by
        field_simp [(by positivity : 3*(d:ℝ)+7 ≠ 0), hd7.ne']
      have h3 : (3 : ℝ) / (3 * (d : ℝ) + 7) = 1 / ((d : ℝ) + 7 / 3) := by
        field_simp [(by positivity : 3*(d:ℝ)+7 ≠ 0), hd7.ne']
      rw [h9, h4, h3, Real.div_rpow (by norm_num) hd7.le, Real.div_rpow (by norm_num) hd7.le,
          Real.div_rpow (by norm_num) hd7.le, Real.one_rpow]
      ring
    have hR_eq : firstMoment d p = ∑ i : Fin 2, w1 i * (x1 i) ^ p := by
      dsimp only [firstMoment]
      rw [Fin.sum_univ_two]
      dsimp [w1, x1]
      have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      rw [Real.div_rpow (by norm_num) hd2.le, Real.div_rpow (by norm_num) hd2.le, Real.one_rpow]
      ring
    rw [hL_eq, hR_eq]
    have hx_bnd : ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 3 / ((d : ℝ) + 2) := fun i => by
      fin_cases i <;> dsimp [x] <;> refine ⟨by positivity, ?_⟩ <;>
        rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith
    have hx1_bnd : ∀ i : Fin 2, 0 ≤ x1 i ∧ x1 i ≤ 3 / ((d : ℝ) + 2) := fun i => by
      fin_cases i
      · exact ⟨by dsimp [x1]; positivity, le_rfl⟩
      · dsimp [x1]; refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hdom : ∀ t : ℝ, 0 ≤ t → t ≤ 3 / ((d : ℝ) + 2) →
        ∑ i : Fin 3, w i * (max (x i - t) 0) ^ 2 ≤
          (1 - 0) * (∑ i : Fin 2, w1 i * (max (x1 i - t) 0) ^ 2) +
            0 * (∑ i : Fin 2, w1 i * (max (x1 i - t) 0) ^ 2) := by
      intro t ht _
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      have hmaster :=
        excessSq_le_two_level w x 1 ((d : ℝ) - 1) (3 / ((d : ℝ) + 2)) (1 / ((d : ℝ) + 2)) (d : ℝ)
        (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
        (by positivity) (by norm_num) (by linarith)
        (fun i => by fin_cases i <;> dsimp [w] <;> linarith)
        (by rw [Fin.sum_univ_three]; dsimp [w]; ring)
        (by rw [Fin.sum_univ_three]; dsimp [w,
          x]; field_simp [(by positivity : 3*(d:ℝ)+7 ≠ 0)]; ring)
        hx_bnd
        (by ring)
        (by field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring)
        (by
          rw [Fin.sum_univ_three]; dsimp [w, x]
          have hL : 1 * (9 / (3 * (d : ℝ) + 7)) ^ 2 + 1 * (4 / (3 * (d : ℝ) + 7)) ^ 2 +
              ((d : ℝ) - 2) * (3 / (3 * (d : ℝ) + 7)) ^ 2 =
                (9 * (d : ℝ) + 79) / (3 * (d : ℝ) + 7) ^ 2 := by
            field_simp [(by positivity : 3 * (d : ℝ) + 7 ≠ 0)]; ring
          have hR : 1 * (3 / ((d : ℝ) + 2)) ^ 2 + ((d : ℝ) - 1) * (1 / ((d : ℝ) + 2)) ^ 2 =
              ((d : ℝ) + 8) / ((d : ℝ) + 2) ^ 2 := by
            field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
          rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpoly : ((d : ℝ) + 8) * (3 * (d : ℝ) + 7) ^ 2 - (9 * (d : ℝ) + 79) * ((d : ℝ) +
            2) ^ 2 =
              (d : ℝ) * (33 - (d : ℝ)) + 76 := by ring
          nlinarith [hpoly, hdR9, hdR33])
        t ht
      rw [Fin.sum_univ_two]; dsimp [w1, x1]; exact hmaster
    have hmain := rpow_sum_le_of_excessSq_le w x w1 x1 w1 x1 (3 / ((d : ℝ) + 2)) 0
      (by positivity) hx_bnd hx1_bnd hx1_bnd hdom p hp
    linarith
  · push Not at hn11
    by_cases hp25 : p ≤ 5 / 2
    · exact le_trans (rayR5_case2 hn (by omega) hk1 hk2 hp hp25) (le_max_right _ _)
    · push Not at hp25
      by_cases hp3 : p ≤ 3
      · by_cases hn14 : n ≤ 14
        · exact le_trans (rayR5_case3 hn hn14 hk1 hk2 hp25.le hp3) (le_max_left _ _)
        · exact le_trans (rayR5_case4 hn (by omega) hk1 hk2 hp25.le hp3) (le_max_right _ _)
      · exact rayR5_case5 hn hk1 hk2 (not_le.mp hp3)

end APPTAllP

end

end Papers.appt_spectral_moments
