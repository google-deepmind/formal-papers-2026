module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib
public import Papers.circle_search.CircleMultiRound
public import Papers.circle_search.RotationSearch

/-!
# RotationRationalLimit

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Asymptotic Cost Approaching a Rational Slope (`RotationRationalLimit.lean`)

Formalization of Equation `(rat)` from the manuscript:
for fixed `r ≥ 2`, `0 < p`, `2 * p < q`, `gcd(p, q) = 1`, `m = ⌈q/2⌉`, `A = m / q`,
and a sequence of (eventually) irrational slopes `α_N` satisfying
`N^(1/r) * |α_N - p/q| → 0` as `N → ∞`,
`D_r(N, α_N) / N^(1/r) → r * A^(1/r)`.

Uses only the unmodified declarations from `CircleMultiRound` (`capF_pow_le`, `r_round_am_gm_real`,
`pow_le_pow_nn`, `le_of_pow_le_pow_nn`) and `RotationSearch`
(`rotCost_lower_bound`, `rotCost_grid_upper`, `fract_add_int`, `fract_eq_self_of_mem`).
-/

open Filter
open CircleMultiRound
open RotationSearch

namespace RotationRationalLimit

/-! ## Elementary Power, Division, Floor & Congruence Helpers -/

private lemma rpow_inv_nat_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hn0, Real.rpow_one]

private lemma rpow_inv_nat_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < x ^ (1 / (n : ℝ)) := by
  have hnn : 0 ≤ x ^ (1 / (n : ℝ)) := Real.rpow_nonneg (le_of_lt hx) _
  by_contra hle
  have h0 : x ^ (1 / (n : ℝ)) = 0 := le_antisymm (not_lt.mp hle) hnn
  have hpow := rpow_inv_nat_pow hn (le_of_lt hx)
  rw [h0, zero_pow (by omega)] at hpow
  linarith

private lemma rpow_inv_nat_mul {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y) ^ (1 / (n : ℝ)) = x ^ (1 / (n : ℝ)) * y ^ (1 / (n : ℝ)) := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have h1 : ((x * y) ^ (1 / (n : ℝ))) ^ n = (x ^ (1 / (n : ℝ)) * y ^ (1 / (n : ℝ))) ^ n := by
    rw [mul_pow, rpow_inv_nat_pow hn hxy, rpow_inv_nat_pow hn hx, rpow_inv_nat_pow hn hy]
  have hlhs_nn : 0 ≤ (x * y) ^ (1 / (n : ℝ)) := Real.rpow_nonneg hxy _
  have hrhs_nn : 0 ≤ x ^ (1 / (n : ℝ)) * y ^ (1 / (n : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  exact le_antisymm
    (le_of_pow_le_pow_nn hn hlhs_nn hrhs_nn (le_of_eq h1))
    (le_of_pow_le_pow_nn hn hrhs_nn hlhs_nn (le_of_eq h1.symm))

private lemma le_pow_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : ∀ {u : ℕ}, 1 ≤ u → x ≤ x ^ u
  | 0, hu => by omega
  | 1, _ => by simp
  | u + 2, _ => by
      have ih := le_pow_self_of_one_le hx (u := u + 1) (by omega)
      rw [pow_succ]
      calc
        x = 1 * x := (one_mul x).symm
        _ ≤ x ^ (u + 1) * x := mul_le_mul_of_nonneg_right (le_trans hx ih) (by linarith)

private lemma pow_le_self_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ {n : ℕ}, 1 ≤ n → x ^ n ≤ x
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := pow_le_self_of_mem_Icc hx0 hx1 (n := n + 1) (by omega)
      rw [pow_succ]
      calc
        x ^ (n + 1) * x ≤ x ^ (n + 1) * 1 :=
          mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 (n + 1))
        _ = x ^ (n + 1) := mul_one _
        _ ≤ x := ih

private lemma self_le_rpow_inv_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ x ^ (1 / (n : ℝ)) := by
  apply le_of_pow_le_pow_nn hn hx0 (Real.rpow_nonneg hx0 _)
  rw [rpow_inv_nat_pow hn hx0]
  exact pow_le_self_of_mem_Icc hx0 hx1 hn

private lemma one_le_nat_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Nat.floor x := by
  by_contra hlt
  have h0 : Nat.floor x = 0 := by omega
  have hfl := Nat.lt_floor_add_one x
  rw [h0] at hfl
  simp at hfl
  linarith

private lemma rpow_ge_of_nat_ge {r : ℕ} (hr : 1 ≤ r) (B_min : ℝ) {N : ℕ}
    (hN : (Nat.ceil B_min) ^ r ≤ N) :
    B_min ≤ (N : ℝ) ^ (1 / (r : ℝ)) := by
  set M₀ : ℕ := Nat.ceil B_min
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow : (M₀ : ℝ) ^ r ≤ ((N : ℝ) ^ (1 / (r : ℝ))) ^ r := by
    rw [rpow_inv_nat_pow hr hN_nn]
    have hnat : ((M₀ ^ r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at hnat
    exact hnat
  have hM₀_le : (M₀ : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ)) :=
    le_of_pow_le_pow_nn hr (Nat.cast_nonneg M₀) (Real.rpow_nonneg hN_nn _) hpow
  exact le_trans (Nat.le_ceil B_min) hM₀_le

private lemma div_lt_of_lt_mul_right {a b c : ℝ} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have hmul : b * (a / b) < b * c := by
    have h1 : b * (a / b) = a := by field_simp [ne_of_gt hb]
    have h2 : b * c = c * b := by ring
    linarith
  exact lt_of_mul_lt_mul_left hmul (le_of_lt hb)

private lemma lt_div_of_mul_lt_right {a b c : ℝ} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  have hmul : b * c < b * (a / b) := by
    have h1 : b * (a / b) = a := by field_simp [ne_of_gt hb]
    have h2 : b * c = c * b := by ring
    linarith
  exact lt_of_mul_lt_mul_left hmul (le_of_lt hb)

private lemma lt_mul_of_div_lt_right {a b c : ℝ} (hb : 0 < b) (h : a / b < c) : a < c * b := by
  have hmul := mul_lt_mul_of_pos_left h hb
  have h1 : b * (a / b) = a := by field_simp [ne_of_gt hb]
  have h2 : b * c = c * b := by ring
  linarith

/-- For `gcd(p, q) = 1` and any `M`, `target < q`, there exists `b ∈ [M, M + q)`
    with `(b * p) % q = target`. -/
private lemma exists_cong_in_window {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (M target : ℕ) (htarget : target < q) :
    ∃ b : ℕ, M ≤ b ∧ b < M + q ∧ (b * p) % q = target := by
  let f : Fin q → Fin q := fun j => ⟨((M + j.val) * p) % q, Nat.mod_lt _ hq⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hmod : ((M + j₁.val) * p) % q = ((M + j₂.val) * p) % q := congrArg Fin.val hfeq
    have step : ∀ a b : Fin q, a.val ≤ b.val →
        ((M + a.val) * p) % q = ((M + b.val) * p) % q → a.val = b.val := by
      intro a b hab hAB
      set X : ℕ := (M + b.val) * p
      set Y : ℕ := (M + a.val) * p
      have hYX : Y ≤ X := Nat.mul_le_mul_right p (by omega)
      have hdivX := Nat.div_add_mod X q
      have hdivY := Nat.div_add_mod Y q
      have hdiv_le : Y / q ≤ X / q := by
        by_contra hlt
        have h1 : X / q + 1 ≤ Y / q := by omega
        have hmul : q * (X / q + 1) ≤ q * (Y / q) := Nat.mul_le_mul_left q h1
        have hexp : q * (X / q + 1) = q * (X / q) + q := by ring
        omega
      have hdvd_sub : q ∣ X - Y := by
        refine ⟨X / q - Y / q, ?_⟩
        have hsum : q * (X / q - Y / q) + q * (Y / q) = q * (X / q) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega
      have hXY_eq : X - Y = (b.val - a.val) * p := by
        have hadd : (b.val - a.val) * p + Y = X := by
          dsimp only [X, Y]
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      rw [hXY_eq] at hdvd_sub
      have hdvd_ba : q ∣ b.val - a.val := hcop.symm.dvd_of_dvd_mul_right hdvd_sub
      rcases hdvd_ba with ⟨t, ht⟩
      cases t with
      | zero =>
        simp at ht
        omega
      | succ t' =>
        have h1 : q ≤ q * (t' + 1) := Nat.le_mul_of_pos_right q (by omega)
        have hb_lt : b.val < q := b.isLt
        omega
    rcases le_total j₁.val j₂.val with h12 | h21
    · exact Fin.ext (step j₁ j₂ h12 hmod)
    · exact Fin.ext (step j₂ j₁ h21 hmod.symm).symm
  have himg : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective Finset.univ hf_inj]
  have hmem : (⟨target, htarget⟩ : Fin q) ∈ Finset.univ.image f := by
    rw [himg]
    exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  refine ⟨M + j.val, by omega, by have := j.isLt; omega, ?_⟩
  exact congrArg Fin.val hj

private lemma eventually_slope_err_lt {r p q : ℕ} {α : ℕ → ℝ}
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)| < ξ := by
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim ξ hξ with ⟨N₁, hN₁⟩
  refine ⟨N₁, fun N hN => ?_⟩
  have hd := hN₁ N hN
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (abs_nonneg _))] at hd
  exact hd

/-! ## Upper Bound for Equation `(rat)` -/

private lemma rational_upper_cov_step {u N b : ℕ} {αN B cA α_lo : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hb_pos : (0 : ℝ) < (b : ℝ))
    (hB_split : B * B ^ u = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ u)
    (hcA_pos : 0 < cA) (hcA_le1 : cA ≤ 1)
    (hα_lo_pos : 0 < α_lo) (hα_gt_lo : α_lo < αN)
    (hB_ge_cov : 3 / (α_lo * cA) ≤ B) (hcAB_le_b : cA * B ≤ (b : ℝ)) :
    1 ≤ Nat.floor ((N : ℝ) * αN) ∧
      (N : ℝ) / (b : ℝ) ≤ B ^ u / cA ∧
      (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * αN) := by
  have hαB_ge3c : 3 / cA ≤ α_lo * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_cov (le_of_lt hα_lo_pos)
    have hαc0 : α_lo * cA ≠ 0 := ne_of_gt (mul_pos hα_lo_pos hcA_pos)
    have heq : α_lo * (3 / (α_lo * cA)) = 3 / cA := by
      field_simp [ne_of_gt hα_lo_pos, ne_of_gt hcA_pos, hαc0]
    linarith
  have h3_le_3c : 3 ≤ 3 / cA := by
    have hmul : cA * 3 ≤ cA * (3 / cA) := by
      have heq : cA * (3 / cA) = 3 := by field_simp [ne_of_gt hcA_pos]
      linarith
    exact le_of_mul_le_mul_left hmul hcA_pos
  have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * αN := by
    have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * αN :=
      mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
    have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
    linarith
  have ha_pos : 1 ≤ Nat.floor ((N : ℝ) * αN) := by
    apply one_le_nat_floor_of_one_le
    have hαB3 : 3 ≤ α_lo * B := le_trans h3_le_3c hαB_ge3c
    have h1 : 1 ≤ (α_lo * B) * B ^ u := by
      calc (1 : ℝ) ≤ 3 * 1 := by norm_num
        _ ≤ 3 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α_lo * B) * B ^ u := mul_le_mul_of_nonneg_right hαB3 (by linarith)
    linarith
  have hNb_le : (N : ℝ) / (b : ℝ) ≤ B ^ u / cA := by
    have hmul : (cA * (b : ℝ)) * ((N : ℝ) / (b : ℝ)) ≤ (cA * (b : ℝ)) * (B ^ u / cA) := by
      have h1 : (cA * (b : ℝ)) * ((N : ℝ) / (b : ℝ)) = (cA * B) * B ^ u := by
        rw [← hB_split]; field_simp [ne_of_gt hb_pos]
      have h2 : (cA * (b : ℝ)) * (B ^ u / cA) = (b : ℝ) * B ^ u := by
        field_simp [ne_of_gt hcA_pos]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hcAB_le_b (by linarith)
    exact le_of_mul_le_mul_left hmul (mul_pos hcA_pos hb_pos)
  have hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * αN) := by
    have hdiv : b * ((N + b - 1) / b) ≤ N + b := by
      have := Nat.div_add_mod (N + b - 1) b; omega
    have hdivR : (b : ℝ) * (((N + b - 1) / b : ℕ) : ℝ) ≤ (N : ℝ) + (b : ℝ) := by
      exact_mod_cast hdiv
    have hq_le : (((N + b - 1) / b : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) + 1 := by
      have hmul : (b : ℝ) * (((N + b - 1) / b : ℕ) : ℝ) ≤ (b : ℝ) * ((N : ℝ) / (b : ℝ) + 1) := by
        have heq : (b : ℝ) * ((N : ℝ) / (b : ℝ) + 1) = (N : ℝ) + (b : ℝ) := by
          field_simp [ne_of_gt hb_pos]
        linarith
      exact le_of_mul_le_mul_left hmul hb_pos
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * αN)
    have hdiff_ge2 : 2 ≤ α_lo * B - 1 / cA := by
      have h1c : 1 ≤ 1 / cA := by
        have hmul : cA * 1 ≤ cA * (1 / cA) := by
          have heq : cA * (1 / cA) = 1 := by field_simp [ne_of_gt hcA_pos]
          linarith
        exact le_of_mul_le_mul_left hmul hcA_pos
      have : 3 / cA - 1 / cA = 2 * (1 / cA) := by ring
      linarith
    have hBu_c : B ^ u / cA = (1 / cA) * B ^ u := by ring
    have h2_le : 2 ≤ (α_lo * B - 1 / cA) * B ^ u := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α_lo * B - 1 / cA) * B ^ u := mul_le_mul_of_nonneg_right hdiff_ge2 (by linarith)
    have hdist : (α_lo * B - 1 / cA) * B ^ u = (α_lo * B) * B ^ u - (1 / cA) * B ^ u := by ring
    have hstrict : (((N + b - 1) / b : ℕ) : ℝ) < (Nat.floor ((N : ℝ) * αN) : ℝ) + 1 := by linarith
    have hlt_nat : (N + b - 1) / b < Nat.floor ((N : ℝ) * αN) + 1 := by exact_mod_cast hstrict
    omega
  exact ⟨ha_pos, hNb_le, hcov_step⟩

private lemma rational_upper_fract_max {p q b : ℕ} {αN B δ ξ : ℝ}
    (hq3 : 3 ≤ q) (hb_pos : (0 : ℝ) < (b : ℝ)) (hb_le_2B : (b : ℝ) ≤ 2 * B)
    (hb_cong : (b * p) % q = q / 2)
    (hBerr : B * |αN - (p : ℝ) / (q : ℝ)| < ξ)
    (hξq : ξ ≤ 1 / (2 * (q : ℝ)))
    (hξA : ξ ≤ (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) * δ / 2) :
    max (Int.fract ((b : ℝ) * αN)) (1 - Int.fract ((b : ℝ) * αN)) ≤
      (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) * (1 + δ) := by
  set m : ℕ := (q + 1) / 2
  set A : ℝ := (m : ℝ) / (q : ℝ)
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set f : ℝ := Int.fract ((b : ℝ) * αN)
  set err_b : ℝ := (b : ℝ) * (αN - pq)
  have herr_b_lt_2ξ : |err_b| < 2 * ξ := by
    have habs : |err_b| = (b : ℝ) * |αN - pq| := by
      dsimp only [err_b]; rw [abs_mul, abs_of_pos hb_pos]
    have h1 : (b : ℝ) * |αN - pq| ≤ (2 * B) * |αN - pq| :=
      mul_le_mul_of_nonneg_right hb_le_2B (abs_nonneg _)
    have h2 : (2 * B) * |αN - pq| = 2 * (B * |αN - pq|) := by ring
    linarith
  have herr_b_lt_q : |err_b| < 1 / (q : ℝ) := by
    have h2q : 2 * (1 / (2 * (q : ℝ))) = 1 / (q : ℝ) := by
      have h2q0 : (2 : ℝ) * (q : ℝ) ≠ 0 := by linarith
      field_simp [ne_of_gt hqpos, h2q0]
    linarith
  have herr_b_le_Aδ : |err_b| ≤ A * δ := by linarith
  have hf_eq : f = ((q / 2 : ℕ) : ℝ) / (q : ℝ) + err_b := by
    have hdiv := Nat.div_add_mod (b * p) q
    rw [hb_cong] at hdiv
    set z : ℤ := ((b * p / q : ℕ) : ℤ)
    have hdecomp : (b : ℝ) * αN = (((q / 2 : ℕ) : ℝ) / (q : ℝ) + err_b) + (z : ℝ) := by
      have hbpR : (q : ℝ) * ((b * p / q : ℕ) : ℝ) + ((q / 2 : ℕ) : ℝ) = (b : ℝ) * (p : ℝ) := by
        exact_mod_cast hdiv
      have hbpq : (b : ℝ) * pq = ((q / 2 : ℕ) : ℝ) / (q : ℝ) + (z : ℝ) := by
        dsimp only [pq, z]
        have hmul : (q : ℝ) * ((b : ℝ) * ((p : ℝ) / (q : ℝ))) =
            (q : ℝ) * (((q / 2 : ℕ) : ℝ) / (q : ℝ) + ((b * p / q : ℕ) : ℝ)) := by
          have hl : (q : ℝ) * ((b : ℝ) * ((p : ℝ) / (q : ℝ))) = (b : ℝ) * (p : ℝ) := by
            field_simp [ne_of_gt hqpos]
          have hr' : (q : ℝ) * (((q / 2 : ℕ) : ℝ) / (q : ℝ) + ((b * p / q : ℕ) : ℝ)) =
              (q : ℝ) * ((b * p / q : ℕ) : ℝ) + ((q / 2 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hqpos]; ring
          linarith
        exact mul_left_cancel₀ (ne_of_gt hqpos) (by rw [Int.cast_natCast]; exact hmul)
      have hdist : (b : ℝ) * (αN - pq) = (b : ℝ) * αN - (b : ℝ) * pq := by ring
      dsimp only [err_b]; linarith
    have hq2_ge1 : (1 : ℝ) / (q : ℝ) ≤ ((q / 2 : ℕ) : ℝ) / (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q / 2 by omega)
      exact div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
    have hq2_le : ((q / 2 : ℕ) : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have h1 : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
        have hR : ((q / 2 : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show q / 2 + 1 ≤ q by omega)
        linarith
      have hdiv_le := div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
      have heq : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by field_simp [ne_of_gt hqpos]
      linarith
    rcases abs_lt.mp herr_b_lt_q with ⟨hl, hr_lt⟩
    dsimp only [f]
    rw [hdecomp, fract_add_int]
    exact fract_eq_self_of_mem (by linarith) (by linarith)
  have hq2_le_A : ((q / 2 : ℕ) : ℝ) / (q : ℝ) ≤ A := by
    have h1 : ((q / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show q / 2 ≤ m by dsimp only [m]; omega)
    exact div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
  have h1_sub_q2 : 1 - ((q / 2 : ℕ) : ℝ) / (q : ℝ) = A := by
    have hsum : (m : ℝ) + ((q / 2 : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast (show m + q / 2 = q by dsimp only [m]; omega)
    dsimp only [A]
    have hmul : (q : ℝ) * (1 - ((q / 2 : ℕ) : ℝ) / (q : ℝ)) = (q : ℝ) * ((m : ℝ) / (q : ℝ)) := by
      have hl : (q : ℝ) * (1 - ((q / 2 : ℕ) : ℝ) / (q : ℝ)) = (q : ℝ) - ((q / 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hqpos]
      have hr' : (q : ℝ) * ((m : ℝ) / (q : ℝ)) = (m : ℝ) := by field_simp [ne_of_gt hqpos]
      linarith
    exact mul_left_cancel₀ (ne_of_gt hqpos) hmul
  rcases abs_le.mp herr_b_le_Aδ with ⟨hl, hr_le⟩
  have hdist : A + A * δ = A * (1 + δ) := by ring
  exact max_le (by linarith) (by linarith)

private lemma rational_upper_grid_finish {r q N b : ℕ} {αN ε B A cA α_lo δ : ℝ}
    (hr : 2 ≤ r) (hN2 : 2 ≤ N) (hb1 : 1 ≤ b) (hbN : b < N)
    (hirrN : Irrational αN) (hα0 : 0 < αN) (hα1 : αN < 1 / 2) (hε : 0 < ε)
    (ha_pos : 1 ≤ Nat.floor ((N : ℝ) * αN))
    (hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * αN))
    (hB_pos : 0 < B) (hB_split : B * B ^ (r - 1) = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ (r - 1))
    (hcA_pos : 0 < cA) (hcA_le1 : cA ≤ 1) (hcA_split : cA * cA ^ (r - 1) = A)
    (hα_lo_pos : 0 < α_lo) (hα_gt_lo : α_lo < αN)
    (hδ_def : δ = ε / (6 * (r : ℝ))) (hδ_pos : 0 < δ)
    (hB_ge_eps : 2 * ((q : ℝ) + 1) / ε + 1 ≤ B) (hB_ge_a : (2 + 2 * δ) / α_lo ≤ B)
    (hcAB_ge_delta : 4 / δ + 1 ≤ cA * B) (hcAB_ge1 : 1 ≤ cA * B)
    (hb_lt : (b : ℝ) < cA * B + (q : ℝ) + 1)
    (hNb_le : (N : ℝ) / (b : ℝ) ≤ B ^ (r - 1) / cA)
    (hmax_le : max (Int.fract ((b : ℝ) * αN)) (1 - Int.fract ((b : ℝ) * αN)) ≤ A * (1 + δ)) :
    (rotCost r N αN : ℝ) / B < (r : ℝ) * cA + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  set f : ℝ := Int.fract ((b : ℝ) * αN)
  set M_ideal : ℝ := ((N : ℝ) / (b : ℝ)) * max f (1 - f)
  have hmax_nn : 0 ≤ max f (1 - f) := le_trans (Int.fract_nonneg _) (le_max_left _ _)
  have hM_nn : 0 ≤ M_ideal :=
    mul_nonneg (div_nonneg (le_of_lt hN_pos) (le_of_lt hb_pos)) hmax_nn
  have hM_le : M_ideal ≤ (cA * B) ^ u * (1 + δ) := by
    have hstep1 : M_ideal ≤ (B ^ u / cA) * (A * (1 + δ)) := by
      calc M_ideal = ((N : ℝ) / (b : ℝ)) * max f (1 - f) := rfl
        _ ≤ (B ^ u / cA) * max f (1 - f) := mul_le_mul_of_nonneg_right hNb_le hmax_nn
        _ ≤ (B ^ u / cA) * (A * (1 + δ)) :=
            mul_le_mul_of_nonneg_left hmax_le (div_nonneg (by linarith) (le_of_lt hcA_pos))
    have hident : (B ^ u / cA) * (A * (1 + δ)) = (cA * B) ^ u * (1 + δ) := by
      rw [mul_pow]
      have hmul : cA * ((B ^ u / cA) * (A * (1 + δ))) = cA * (cA ^ u * B ^ u * (1 + δ)) := by
        have hlhs : cA * ((B ^ u / cA) * (A * (1 + δ))) = B ^ u * A * (1 + δ) := by
          field_simp [ne_of_gt hcA_pos]
        have hrhs : cA * (cA ^ u * B ^ u * (1 + δ)) = (cA * cA ^ u) * B ^ u * (1 + δ) := by ring
        rw [hlhs, hrhs, hcA_split]; ring
      exact mul_left_cancel₀ (ne_of_gt hcA_pos) hmul
    linarith
  set G : ℕ := Nat.floor M_ideal + 4
  have h4_le : 4 ≤ δ * (cA * B) ^ u := by
    have hcABu_ge : cA * B ≤ (cA * B) ^ u := le_pow_self_of_one_le hcAB_ge1 hu
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 4 / δ ≤ (cA * B) ^ u) (le_of_lt hδ_pos)
    have heq : δ * (4 / δ) = 4 := by field_simp [ne_of_gt hδ_pos]
    linarith
  have hG_le_real : (G : ℝ) ≤ (cA * B) ^ u * (1 + 2 * δ) := by
    have hfl : (Nat.floor M_ideal : ℝ) ≤ M_ideal := Nat.floor_le hM_nn
    have hGR : (G : ℝ) = (Nat.floor M_ideal : ℝ) + 4 := by dsimp only [G]; push_cast; ring
    have hcomb : (cA * B) ^ u * (1 + δ) + δ * (cA * B) ^ u = (cA * B) ^ u * (1 + 2 * δ) := by ring
    linarith
  have hG_le_a : G ≤ Nat.floor ((N : ℝ) * αN) := by
    have hcAu_le1 : cA ^ u ≤ 1 := by simpa using pow_le_pow_nn (le_of_lt hcA_pos) hcA_le1 u
    have hcABu_le_Bu : (cA * B) ^ u ≤ B ^ u := by
      rw [mul_pow]
      calc cA ^ u * B ^ u ≤ 1 * B ^ u := mul_le_mul_of_nonneg_right hcAu_le1 (by linarith)
        _ = B ^ u := one_mul _
    have hG_le_Bu : (G : ℝ) ≤ B ^ u * (1 + 2 * δ) :=
      le_trans hG_le_real (mul_le_mul_of_nonneg_right hcABu_le_Bu (by linarith))
    have hαB_ge : 2 + 2 * δ ≤ α_lo * B := by
      have hmul := mul_le_mul_of_nonneg_left hB_ge_a (le_of_lt hα_lo_pos)
      have heq : α_lo * ((2 + 2 * δ) / α_lo) = 2 + 2 * δ := by field_simp [ne_of_gt hα_lo_pos]
      linarith
    have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * αN := by
      have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * αN :=
        mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
      have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
      linarith
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * αN)
    have h1 : (2 + 2 * δ) * B ^ u ≤ (α_lo * B) * B ^ u :=
      mul_le_mul_of_nonneg_right hαB_ge (by linarith)
    have hsplit : B ^ u * (1 + 2 * δ) + B ^ u = (2 + 2 * δ) * B ^ u := by ring
    have hstrict : (G : ℝ) < (Nat.floor ((N : ℝ) * αN) : ℝ) + 1 := by linarith
    have hlt_nat : G < Nat.floor ((N : ℝ) * αN) + 1 := by exact_mod_cast hstrict
    omega
  set K : ℕ := Nat.floor (cA * B * (1 + 2 * δ))
  have hK_nn : 0 ≤ cA * B * (1 + 2 * δ) :=
    mul_nonneg (mul_nonneg (le_of_lt hcA_pos) (le_of_lt hB_pos)) (by linarith)
  have hK_le : (K : ℝ) ≤ cA * B * (1 + 2 * δ) := Nat.floor_le hK_nn
  have hK1_gt : cA * B * (1 + 2 * δ) < ((K + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (cA * B * (1 + 2 * δ)); push_cast; exact this
  have hG_pow : G ≤ (K + 1) ^ u := by
    have h12_le : 1 + 2 * δ ≤ (1 + 2 * δ) ^ u := le_pow_self_of_one_le (by linarith) hu
    have hR : (G : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ u := by
      calc (G : ℝ) ≤ (cA * B) ^ u * (1 + 2 * δ) := hG_le_real
        _ ≤ (cA * B) ^ u * (1 + 2 * δ) ^ u :=
            mul_le_mul_of_nonneg_left h12_le (pow_nonneg (by linarith) u)
        _ = (cA * B * (1 + 2 * δ)) ^ u := (mul_pow _ _ u).symm
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ u := pow_le_pow_nn hK_nn (le_of_lt hK1_gt) u
    exact_mod_cast hR
  have hcost_le : rotCost r N αN ≤ b + u * K :=
    rotCost_grid_upper (N := N) (r := r) (b := b) (K := K) (α := αN)
      hN2 hr hb1 hbN hirrN hα0 hα1 ha_pos hcov_step hG_le_a hG_pow
  have hcost_R : (rotCost r N αN : ℝ) ≤ (b : ℝ) + (u : ℝ) * (K : ℝ) := by exact_mod_cast hcost_le
  have huR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hru
  have huK : (u : ℝ) * (K : ℝ) ≤ (u : ℝ) * (cA * B * (1 + 2 * δ)) :=
    mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg u)
  have h2uδ : 2 * (u : ℝ) * cA * δ ≤ ε / 2 := by
    have huc : (u : ℝ) * cA ≤ (r : ℝ) * 1 := by
      calc (u : ℝ) * cA ≤ (r : ℝ) * cA :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hcA_pos)
        _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hcA_le1 (le_of_lt hrpos)
    have h1 : 2 * (u : ℝ) * cA * δ ≤ 2 * (r : ℝ) * 1 * δ := by
      calc 2 * (u : ℝ) * cA * δ = (2 * δ) * ((u : ℝ) * cA) := by ring
        _ ≤ (2 * δ) * ((r : ℝ) * 1) := mul_le_mul_of_nonneg_left huc (by linarith)
        _ = 2 * (r : ℝ) * 1 * δ := by ring
    have h6r0 : (6 : ℝ) * (r : ℝ) ≠ 0 := by linarith
    have h2 : 2 * (r : ℝ) * 1 * δ = ε / 3 := by
      rw [hδ_def]; field_simp [ne_of_gt hrpos, h6r0]; ring
    linarith
  have hq_lt : (q : ℝ) + 1 < (ε / 2) * B := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : 2 * ((q : ℝ) + 1) / ε < B)
      (show 0 < ε / 2 by linarith)
    have heq : (ε / 2) * (2 * ((q : ℝ) + 1) / ε) = (q : ℝ) + 1 := by field_simp [ne_of_gt hε]
    linarith
  have hnum : (rotCost r N αN : ℝ) < ((r : ℝ) * cA + ε) * B := by
    have hcomb : cA * B + (u : ℝ) * (cA * B * (1 + 2 * δ)) =
        (r : ℝ) * cA * B + (2 * (u : ℝ) * cA * δ) * B := by
      have : 1 + (u : ℝ) = (r : ℝ) := by linarith
      calc cA * B + (u : ℝ) * (cA * B * (1 + 2 * δ))
          = (1 + (u : ℝ)) * cA * B + (2 * (u : ℝ) * cA * δ) * B := by ring
        _ = (r : ℝ) * cA * B + (2 * (u : ℝ) * cA * δ) * B := by rw [this]
    have h2uB : (2 * (u : ℝ) * cA * δ) * B ≤ (ε / 2) * B :=
      mul_le_mul_of_nonneg_right h2uδ (le_of_lt hB_pos)
    have hrhs : (r : ℝ) * cA * B + (ε / 2) * B + (ε / 2) * B = ((r : ℝ) * cA + ε) * B := by ring
    linarith
  exact div_lt_of_lt_mul_right hB_pos hnum

/-- Asymptotic upper bound for Equation `(rat)`: for `r ≥ 2`, `0 < p`, `2 * p < q`,
    `gcd(p, q) = 1`, `A = ⌈q/2⌉ / q`, if `α_N` is eventually irrational and
    `N^(1/r) * |α_N - p/q| → 0`, then for any `ε > 0`, eventually
    `D_r(N, α_N) / N^(1/r) < r * A^(1/r) + ε`. -/
theorem rotCost_rational_upper_eventually {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q)
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    let m : ℕ := (q + 1) / 2
    let A : ℝ := (m : ℝ) / (q : ℝ)
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) <
        (r : ℝ) * A ^ (1 / (r : ℝ)) + ε := by
  intro m A
  have hq3 : 3 ≤ q := by omega
  have hq : 0 < q := by omega
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hA_pos : 0 < A := div_pos hmpos hqpos
  have hA_le1 : A ≤ 1 := by
    have h1 : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show m ≤ q by omega)
    have hmul : (q : ℝ) * A ≤ (q : ℝ) * 1 := by
      have heq : (q : ℝ) * A = (m : ℝ) := by dsimp only [A]; field_simp [ne_of_gt hqpos]
      linarith
    exact le_of_mul_le_mul_left hmul hqpos
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  set cA : ℝ := A ^ (1 / (r : ℝ))
  have hcA_pos : 0 < cA := rpow_inv_nat_pos (by omega) hA_pos
  have hcA_pow : cA ^ r = A := rpow_inv_nat_pow (by omega) (le_of_lt hA_pos)
  have hcA_le1 : cA ≤ 1 := by
    apply le_of_pow_le_pow_nn (by omega : 1 ≤ r) (le_of_lt hcA_pos) (by norm_num)
    rw [hcA_pow, one_pow]; exact hA_le1
  have hcA_split : cA * cA ^ u = A := by rw [← pow_succ', hru, hcA_pow]
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  have hpq_pos : 0 < pq := div_pos hppos hqpos
  have hpq_lt_half : pq < 1 / 2 := by
    have h2pR : 2 * (p : ℝ) < (q : ℝ) := by exact_mod_cast h2p
    have hmul : (q : ℝ) * pq < (q : ℝ) * (1 / 2) := by
      have heq : (q : ℝ) * pq = (p : ℝ) := by dsimp only [pq]; field_simp [ne_of_gt hqpos]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hqpos)
  set α_lo : ℝ := pq / 2
  have hα_lo_pos : 0 < α_lo := by dsimp only [α_lo]; linarith
  set δ_slope : ℝ := min (pq / 2) ((1 / 2 - pq) / 2)
  have hδ_slope_pos : 0 < δ_slope := lt_min (by linarith) (by linarith)
  set δ : ℝ := ε / (6 * (r : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  set ξ : ℝ := min δ_slope (min (1 / (2 * (q : ℝ))) (A * δ / 2))
  have hξ_pos : 0 < ξ :=
    lt_min hδ_slope_pos
      (lt_min (div_pos (by norm_num) (by linarith)) (div_pos (mul_pos hA_pos hδ_pos) (by norm_num)))
  rcases eventually_atTop.mp hirr with ⟨N_irr, hN_irr⟩
  rcases eventually_slope_err_lt hlim hξ_pos with ⟨N_lim, hN_lim⟩
  set B₁ : ℝ := max 3 ((q : ℝ) + 3)
  set B₂ : ℝ := max (2 * ((q : ℝ) + 1) / ε + 1) ((4 / δ + 1) / cA)
  set B₃ : ℝ := max (3 / (α_lo * cA)) ((2 + 2 * δ) / α_lo)
  set B_min : ℝ := max B₁ (max B₂ B₃)
  refine ⟨max (max N_irr N_lim) ((Nat.ceil B_min) ^ r + 2), ?_⟩
  intro N hN
  have hN_ge_irr : N_irr ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_lim : N_lim ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ge_pow : (Nat.ceil B_min) ^ r + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hirrN : Irrational (α N) := hN_irr N hN_ge_irr
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_ge_min : B_min ≤ B := rpow_ge_of_nat_ge (by omega) B_min (by omega)
  have hB_ge_B1 : B₁ ≤ B := le_trans (le_max_left _ _) hB_ge_min
  have hB_ge_B23 : max B₂ B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_min
  have hB_ge_B2 : B₂ ≤ B := le_trans (le_max_left _ _) hB_ge_B23
  have hB_ge_B3 : B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_B23
  have hB_ge3 : 3 ≤ B := le_trans (le_max_left _ _) hB_ge_B1
  have hB_geq : (q : ℝ) + 3 ≤ B := le_trans (le_max_right _ _) hB_ge_B1
  have hB_ge_eps : 2 * ((q : ℝ) + 1) / ε + 1 ≤ B := le_trans (le_max_left _ _) hB_ge_B2
  have hB_ge_delta : (4 / δ + 1) / cA ≤ B := le_trans (le_max_right _ _) hB_ge_B2
  have hB_ge_cov : 3 / (α_lo * cA) ≤ B := le_trans (le_max_left _ _) hB_ge_B3
  have hB_ge_a : (2 + 2 * δ) / α_lo ≤ B := le_trans (le_max_right _ _) hB_ge_B3
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ r = (N : ℝ) := rpow_inv_nat_pow (by omega) (le_of_lt hN_pos)
  have hB_split : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hru, hB_pow]
  have hBu_ge_B : B ≤ B ^ u := le_pow_self_of_one_le (by linarith) hu
  have hBu_ge1 : 1 ≤ B ^ u := by linarith
  have hBerr : B * |α N - pq| < ξ := hN_lim N hN_ge_lim
  have herr_lt_ξ : |α N - pq| < ξ := by
    have h1 : 1 * |α N - pq| ≤ B * |α N - pq| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hα_gt_lo : α_lo < α N := by
    have h3 : |α N - pq| < pq / 2 :=
      lt_of_lt_of_le herr_lt_ξ (le_trans (min_le_left _ _) (min_le_left _ _))
    rcases abs_lt.mp h3 with ⟨hl, _⟩; dsimp only [α_lo]; linarith
  have hα0 : 0 < α N := lt_trans hα_lo_pos hα_gt_lo
  have hα1 : α N < 1 / 2 := by
    have h3 : |α N - pq| < (1 / 2 - pq) / 2 :=
      lt_of_lt_of_le herr_lt_ξ (le_trans (min_le_left _ _) (min_le_right _ _))
    rcases abs_lt.mp h3 with ⟨_, hr_lt⟩; linarith
  set M : ℕ := Nat.ceil (cA * B)
  rcases exists_cong_in_window hq hcop M (q / 2) (by omega) with ⟨b, hMb, hbM, hb_cong⟩
  have hcAB_le_M : cA * B ≤ (M : ℝ) := Nat.le_ceil (cA * B)
  have hM_lt : (M : ℝ) < cA * B + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hcA_pos) (le_of_lt hB_pos))
  have hcAB_le_b : cA * B ≤ (b : ℝ) := le_trans hcAB_le_M (by exact_mod_cast hMb)
  have hb_lt : (b : ℝ) < cA * B + (q : ℝ) + 1 := by
    have hbR : (b : ℝ) < (M : ℝ) + (q : ℝ) := by exact_mod_cast hbM
    linarith
  have hb_le_2B : (b : ℝ) ≤ 2 * B := by
    have h1 : cA * B ≤ B := by
      calc cA * B ≤ 1 * B := mul_le_mul_of_nonneg_right hcA_le1 (le_of_lt hB_pos)
        _ = B := one_mul B
    linarith
  have hcAB_ge_delta : 4 / δ + 1 ≤ cA * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_delta (le_of_lt hcA_pos)
    have heq : cA * ((4 / δ + 1) / cA) = 4 / δ + 1 := by field_simp [ne_of_gt hcA_pos]
    linarith
  have hcAB_ge1 : 1 ≤ cA * B := by have : 0 < 4 / δ := div_pos (by norm_num) hδ_pos; linarith
  have hb1 : 1 ≤ b := by exact_mod_cast (le_trans hcAB_ge1 hcAB_le_b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbN : b < N := by
    have hlt : (b : ℝ) < (N : ℝ) := by
      have h1 : 2 * B < B * B := by
        have hsq : 0 ≤ (B - 3) * (B - 3) := mul_nonneg (by linarith) (by linarith)
        have hident : B * B - 2 * B = (B - 3) * (B - 3) + 4 * (B - 3) + 3 := by ring
        linarith
      have h2 : B * B ≤ B * B ^ u := mul_le_mul_of_nonneg_left hBu_ge_B (le_of_lt hB_pos)
      linarith
    exact_mod_cast hlt
  rcases rational_upper_cov_step hN_pos hb_pos hB_split hBu_ge1 hcA_pos hcA_le1
      hα_lo_pos hα_gt_lo hB_ge_cov hcAB_le_b with ⟨ha_pos, hNb_le, hcov_step⟩
  have hmax_le := rational_upper_fract_max hq3 hb_pos hb_le_2B hb_cong hBerr
    (le_trans (min_le_right _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  exact rational_upper_grid_finish hr hN2 hb1 hbN hirrN hα0 hα1 hε ha_pos hcov_step
    hB_pos hB_split hBu_ge1 hcA_pos hcA_le1 hcA_split hα_lo_pos hα_gt_lo rfl hδ_pos
    hB_ge_eps hB_ge_a hcAB_ge_delta hcAB_ge1 hb_lt hNb_le hmax_le

/-! ## Lower Bound for Equation `(rat)` -/

private lemma rational_lower_cap_bounds {r q N s : ℕ} {αN B α_lo C_cap : ℝ}
    (hr : 2 ≤ r) (hq : 0 < q) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hB_ge2 : 2 ≤ B) (hB_split : B * B ^ (r - 1) = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ (r - 1))
    (hα0 : 0 < αN) (hα1 : αN < 1 / 2) (hα_gt_lo : α_lo < αN)
    (hαB_ge : C_cap + 1 ≤ α_lo * B) (hB_geqC : (q : ℝ) * C_cap ≤ B)
    (hC_cap_def : C_cap = (2 * (r : ℝ) + 1) ^ (r - 1))
    (hs_le : (s : ℝ) ≤ ((r : ℝ) + 1) * B) :
    capF (r - 1) s ≤ Nat.floor ((N : ℝ) * αN) ∧
      capF (r - 1) s ≤ N - (Nat.floor ((N : ℝ) * αN) + 1) ∧
      q * capF (r - 1) s ≤ N := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcap_R : (capF u s : ℝ) ≤ C_cap * B ^ u := by
    have hcap_pow : (u : ℝ) ^ u * (capF u s : ℝ) ≤ ((u + s : ℕ) : ℝ) ^ u := by
      exact_mod_cast capF_pow_le hu s
    have hu_pow_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ u := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      simpa using pow_le_pow_nn (by norm_num : (0 : ℝ) ≤ 1) h1 u
    have hus_le : ((u + s : ℕ) : ℝ) ≤ (2 * (r : ℝ) + 1) * B := by
      have hu_le_rB : (u : ℝ) ≤ (r : ℝ) * B := by
        have h1 : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show u ≤ r by omega)
        calc (u : ℝ) ≤ (r : ℝ) := h1
          _ = (r : ℝ) * 1 := (mul_one _).symm
          _ ≤ (r : ℝ) * B := mul_le_mul_of_nonneg_left (by linarith) hr_nn
      have hcomb : (r : ℝ) * B + ((r : ℝ) + 1) * B = (2 * (r : ℝ) + 1) * B := by ring
      push_cast; linarith
    calc (capF u s : ℝ) = 1 * (capF u s : ℝ) := (one_mul _).symm
      _ ≤ (u : ℝ) ^ u * (capF u s : ℝ) :=
          mul_le_mul_of_nonneg_right hu_pow_ge1 (Nat.cast_nonneg _)
      _ ≤ ((u + s : ℕ) : ℝ) ^ u := hcap_pow
      _ ≤ ((2 * (r : ℝ) + 1) * B) ^ u := pow_le_pow_nn (Nat.cast_nonneg _) hus_le u
      _ = C_cap * B ^ u := by rw [hC_cap_def, mul_pow]
  have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * αN := by
    have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * αN :=
      mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
    have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
    linarith
  have hcap_le_a : capF u s ≤ Nat.floor ((N : ℝ) * αN) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * αN)
    have h1 : (C_cap + 1) * B ^ u ≤ (α_lo * B) * B ^ u :=
      mul_le_mul_of_nonneg_right hαB_ge (by linarith)
    have hdist : C_cap * B ^ u + B ^ u = (C_cap + 1) * B ^ u := by ring
    have hstrict : (capF u s : ℝ) < (Nat.floor ((N : ℝ) * αN) : ℝ) + 1 := by linarith
    have hlt_nat : capF u s < Nat.floor ((N : ℝ) * αN) + 1 := by exact_mod_cast hstrict
    omega
  have h2a1 : 2 * Nat.floor ((N : ℝ) * αN) + 1 ≤ N := by
    have hfl := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hα0))
    have hhalf : (N : ℝ) * αN < (N : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left hα1 hN_pos
    have hlt : 2 * (Nat.floor ((N : ℝ) * αN) : ℝ) < (N : ℝ) := by linarith
    have hltN : 2 * Nat.floor ((N : ℝ) * αN) < N := by exact_mod_cast hlt
    omega
  have hqcap_le_N : q * capF u s ≤ N := by
    have hR : ((q * capF u s : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (q : ℝ) * (capF u s : ℝ) ≤ (q : ℝ) * (C_cap * B ^ u) :=
            mul_le_mul_of_nonneg_left hcap_R (le_of_lt hqpos)
        _ = ((q : ℝ) * C_cap) * B ^ u := by ring
        _ ≤ B * B ^ u := mul_le_mul_of_nonneg_right hB_geqC (by linarith)
        _ = (N : ℝ) := hB_split
    exact_mod_cast hR
  exact ⟨hcap_le_a, by omega, hqcap_le_N⟩

private lemma rational_lower_bE_bound {r p q m N b : ℕ} {αN B θ : ℝ}
    (hr : 2 ≤ r) (hq : 0 < q) (hm1 : 1 ≤ m)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hB_pos : 0 < B)
    (hB_split : B * B ^ (r - 1) = (N : ℝ)) (hBu_ge_B : B ≤ B ^ (r - 1))
    (hθ_pos : 0 < θ)
    (hBerr_lt_err : B * |αN - (p : ℝ) / (q : ℝ)| <
      (m : ℝ) * θ / (2 * ((r : ℝ) + 1) * (q : ℝ)))
    (hB_ge_B3 : 2 * ((r : ℝ) + 1) * (1 + (q : ℝ)) / ((m : ℝ) * θ) ≤ B)
    (hb_le_B : (b : ℝ) ≤ ((r : ℝ) + 1) * B) :
    (b : ℝ) * ((Nat.ceil ((q : ℝ) * (N : ℝ) * |αN - (p : ℝ) / (q : ℝ)|) + q : ℕ) : ℝ) ≤
      (m : ℝ) * θ * (N : ℝ) := by
  set u : ℕ := r - 1
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  set E : ℕ := Nat.ceil ((q : ℝ) * (N : ℝ) * |αN - pq|) + q
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hE_lt : (E : ℝ) < (q : ℝ) * (N : ℝ) * |αN - pq| + (1 + (q : ℝ)) := by
    have hnn : 0 ≤ (q : ℝ) * (N : ℝ) * |αN - pq| :=
      mul_nonneg (mul_nonneg (le_of_lt hqpos) (le_of_lt hN_pos)) (abs_nonneg _)
    have hceil := Nat.ceil_lt_add_one hnn
    have hER : (E : ℝ) = (Nat.ceil ((q : ℝ) * (N : ℝ) * |αN - pq|) : ℝ) + (q : ℝ) := by
      dsimp only [E]; push_cast; ring
    linarith
  have hterm1 : (((r : ℝ) + 1) * B) * ((q : ℝ) * (N : ℝ) * |αN - pq|) ≤
      (m : ℝ) * θ / 2 * (N : ℝ) := by
    have hrearr : (((r : ℝ) + 1) * B) * ((q : ℝ) * (N : ℝ) * |αN - pq|) =
        (((r : ℝ) + 1) * (q : ℝ) * (B * |αN - pq|)) * (N : ℝ) := by ring
    rw [hrearr]
    have hcoeff : ((r : ℝ) + 1) * (q : ℝ) * (B * |αN - pq|) ≤ (m : ℝ) * θ / 2 := by
      have hpos_rq : 0 < ((r : ℝ) + 1) * (q : ℝ) := mul_pos (by linarith) hqpos
      have hmul := mul_lt_mul_of_pos_left hBerr_lt_err hpos_rq
      have hden0 : 2 * ((r : ℝ) + 1) * (q : ℝ) ≠ 0 :=
        ne_of_gt (mul_pos (by linarith) hqpos)
      have hr10 : (r : ℝ) + 1 ≠ 0 := by linarith
      have heq : (((r : ℝ) + 1) * (q : ℝ)) *
          ((m : ℝ) * θ / (2 * ((r : ℝ) + 1) * (q : ℝ))) = (m : ℝ) * θ / 2 := by
        field_simp [ne_of_gt hqpos, hr10, hden0]
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt hN_pos)
  have hterm2 : (((r : ℝ) + 1) * B) * (1 + (q : ℝ)) ≤ (m : ℝ) * θ / 2 * (N : ℝ) := by
    have hmθ_pos : 0 < (m : ℝ) * θ := mul_pos hmpos hθ_pos
    have h1 : 2 * ((r : ℝ) + 1) * (1 + (q : ℝ)) ≤ ((m : ℝ) * θ) * B ^ u := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans hB_ge_B3 hBu_ge_B) (le_of_lt hmθ_pos)
      have heq : ((m : ℝ) * θ) * (2 * ((r : ℝ) + 1) * (1 + (q : ℝ)) / ((m : ℝ) * θ)) =
          2 * ((r : ℝ) + 1) * (1 + (q : ℝ)) := by
        field_simp [ne_of_gt hmpos, ne_of_gt hθ_pos, ne_of_gt hmθ_pos]
      linarith
    have h2 : ((r : ℝ) + 1) * (1 + (q : ℝ)) ≤ (m : ℝ) * θ / 2 * B ^ u := by
      have hl2 : 2 * ((r : ℝ) + 1) * (1 + (q : ℝ)) = 2 * (((r : ℝ) + 1) * (1 + (q : ℝ))) := by
        ring
      have hr2 : ((m : ℝ) * θ) * B ^ u = 2 * ((m : ℝ) * θ / 2 * B ^ u) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hB_pos)
    have hl : B * (((r : ℝ) + 1) * (1 + (q : ℝ))) = (((r : ℝ) + 1) * B) * (1 + (q : ℝ)) := by
      ring
    have hr' : B * ((m : ℝ) * θ / 2 * B ^ u) = (m : ℝ) * θ / 2 * (B * B ^ u) := by ring
    rw [hl, hr', hB_split] at h3
    exact h3
  have hstep1 : (b : ℝ) * (E : ℝ) ≤ (((r : ℝ) + 1) * B) * (E : ℝ) :=
    mul_le_mul_of_nonneg_right hb_le_B (Nat.cast_nonneg E)
  have hstep2 : (((r : ℝ) + 1) * B) * (E : ℝ) ≤
      (((r : ℝ) + 1) * B) * ((q : ℝ) * (N : ℝ) * |αN - pq| + (1 + (q : ℝ))) :=
    mul_le_mul_of_nonneg_left (le_of_lt hE_lt) (mul_nonneg (by linarith) (le_of_lt hB_pos))
  have hdist_l : (((r : ℝ) + 1) * B) * ((q : ℝ) * (N : ℝ) * |αN - pq| + (1 + (q : ℝ))) =
      (((r : ℝ) + 1) * B) * ((q : ℝ) * (N : ℝ) * |αN - pq|) +
      (((r : ℝ) + 1) * B) * (1 + (q : ℝ)) := by ring
  have hdist_r : (m : ℝ) * θ / 2 * (N : ℝ) + (m : ℝ) * θ / 2 * (N : ℝ) =
      (m : ℝ) * θ * (N : ℝ) := by ring
  linarith

private lemma rational_lower_amgm_finish {r q m N b s E : ℕ} {αN ε B A cA θ : ℝ}
    (hr : 2 ≤ r) (hq : 0 < q) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hB_def : B = (N : ℝ) ^ (1 / (r : ℝ))) (hB_pos : 0 < B) (hε : 0 < ε)
    (hA_def : A = (m : ℝ) / (q : ℝ)) (hA_pos : 0 < A)
    (hcA_def : cA = A ^ (1 / (r : ℝ))) (hcA_pos : 0 < cA) (hcA_le1 : cA ≤ 1)
    (hθ_pos : 0 < θ) (hθ_le_half : θ ≤ 1 / 2) (hθ_le_eps : θ ≤ ε / (2 * (r : ℝ)))
    (hB_ge_eps : 2 * (r : ℝ) / ε + 1 ≤ B)
    (hbs : b + s = rotCost r N αN)
    (hproj : N * m ≤ b * (q * capF (r - 1) s + E))
    (hbE_le : (b : ℝ) * (E : ℝ) ≤ (m : ℝ) * θ * (N : ℝ)) :
    (r : ℝ) * cA - ε < (rotCost r N αN : ℝ) / B := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := le_of_lt hrpos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hX_le : (A * (1 - θ)) * (N : ℝ) ≤ (b : ℝ) * (capF (r - 1) s : ℝ) := by
    have hprojR : (N : ℝ) * (m : ℝ) ≤ (b : ℝ) * ((q : ℝ) * (capF (r - 1) s : ℝ) + (E : ℝ)) := by
      exact_mod_cast hproj
    have hdist_p : (b : ℝ) * ((q : ℝ) * (capF (r - 1) s : ℝ) + (E : ℝ)) =
        (q : ℝ) * ((b : ℝ) * (capF (r - 1) s : ℝ)) + (b : ℝ) * (E : ℝ) := by ring
    have hqX : (q : ℝ) * ((A * (1 - θ)) * (N : ℝ)) =
        (N : ℝ) * (m : ℝ) - (m : ℝ) * θ * (N : ℝ) := by
      rw [hA_def]; field_simp [ne_of_gt hqpos]
    have hmul : (q : ℝ) * ((A * (1 - θ)) * (N : ℝ)) ≤
        (q : ℝ) * ((b : ℝ) * (capF (r - 1) s : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hmul hqpos
  have h1θ_nn : 0 ≤ 1 - θ := by linarith
  have hA1θ_nn : 0 ≤ A * (1 - θ) := mul_nonneg (le_of_lt hA_pos) h1θ_nn
  have hamgm := r_round_am_gm_real hr (X := (A * (1 - θ)) * (N : ℝ))
    (mul_nonneg hA1θ_nn (le_of_lt hN_pos)) hX_le
  have hXrpow : ((A * (1 - θ)) * (N : ℝ)) ^ (1 / (r : ℝ)) =
      (cA * (1 - θ) ^ (1 / (r : ℝ))) * B := by
    rw [rpow_inv_nat_mul (by omega) hA1θ_nn (le_of_lt hN_pos),
        rpow_inv_nat_mul (by omega) (le_of_lt hA_pos) h1θ_nn, ← hcA_def, ← hB_def]
  have h1θ_rpow : 1 - θ ≤ (1 - θ) ^ (1 / (r : ℝ)) :=
    self_le_rpow_inv_of_mem_Icc (by omega) h1θ_nn (by linarith)
  have hbsR : (b + s : ℝ) = (rotCost r N αN : ℝ) := by exact_mod_cast hbs
  rw [hXrpow, hbsR] at hamgm
  have hmain_lb : ((r : ℝ) * cA - ε / 2) * B ≤
      (r : ℝ) * ((cA * (1 - θ) ^ (1 / (r : ℝ))) * B) := by
    have h1 : cA * (1 - θ) ≤ cA * (1 - θ) ^ (1 / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left h1θ_rpow (le_of_lt hcA_pos)
    have h2 : (r : ℝ) * ((cA * (1 - θ)) * B) ≤
        (r : ℝ) * ((cA * (1 - θ) ^ (1 / (r : ℝ))) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (le_of_lt hB_pos)) hr_nn
    have h3 : (r : ℝ) * (cA * θ) ≤ ε / 2 := by
      have hcθ : cA * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hcA_le1 (le_of_lt hθ_pos)
      have hrθ : (r : ℝ) * θ ≤ ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hθ_le_eps hr_nn
        have h2r0 : 2 * (r : ℝ) ≠ 0 := by linarith
        have heq : (r : ℝ) * (ε / (2 * (r : ℝ))) = ε / 2 := by
          field_simp [ne_of_gt hrpos, h2r0]
        linarith
      have hrcθ : (r : ℝ) * (cA * θ) ≤ (r : ℝ) * θ := by
        simpa using mul_le_mul_of_nonneg_left hcθ hr_nn
      linarith
    have h4 : ((r : ℝ) * (cA * θ)) * B ≤ (ε / 2) * B :=
      mul_le_mul_of_nonneg_right h3 (le_of_lt hB_pos)
    have hident : (r : ℝ) * ((cA * (1 - θ)) * B) =
        (r : ℝ) * cA * B - ((r : ℝ) * (cA * θ)) * B := by ring
    have hlhs : ((r : ℝ) * cA - ε / 2) * B = (r : ℝ) * cA * B - (ε / 2) * B := by ring
    linarith
  have hu_lt : ((r - 1 : ℕ) : ℝ) < (ε / 2) * B := by
    have hu_le_r : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r - 1 ≤ r by omega)
    have hmul := mul_lt_mul_of_pos_left (by linarith : 2 * (r : ℝ) / ε < B)
      (show 0 < ε / 2 by linarith)
    have heq : (ε / 2) * (2 * (r : ℝ) / ε) = (r : ℝ) := by field_simp [ne_of_gt hε]
    linarith
  have hnum : ((r : ℝ) * cA - ε) * B < (rotCost r N αN : ℝ) := by
    have hdist : ((r : ℝ) * cA - ε) * B = ((r : ℝ) * cA - ε / 2) * B - (ε / 2) * B := by ring
    linarith
  exact lt_div_of_mul_lt_right hB_pos hnum

/-- Asymptotic lower bound for Equation `(rat)`: for `r ≥ 2`, `0 < p`, `2 * p < q`,
    `gcd(p, q) = 1`, `A = ⌈q/2⌉ / q`, if `α_N` is eventually irrational and
    `N^(1/r) * |α_N - p/q| → 0`, then for any `ε > 0`, eventually
    `r * A^(1/r) - ε < D_r(N, α_N) / N^(1/r)`. -/
theorem rotCost_rational_lower_eventually {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q)
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    let m : ℕ := (q + 1) / 2
    let A : ℝ := (m : ℝ) / (q : ℝ)
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (r : ℝ) * A ^ (1 / (r : ℝ)) - ε <
        (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
  intro m A
  have hq3 : 3 ≤ q := by omega
  have hq : 0 < q := by omega
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hA_pos : 0 < A := div_pos hmpos hqpos
  have hA_le1 : A ≤ 1 := by
    have h1 : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show m ≤ q by omega)
    have hmul : (q : ℝ) * A ≤ (q : ℝ) * 1 := by
      have heq : (q : ℝ) * A = (m : ℝ) := by dsimp only [A]; field_simp [ne_of_gt hqpos]
      linarith
    exact le_of_mul_le_mul_left hmul hqpos
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := le_of_lt hrpos
  set cA : ℝ := A ^ (1 / (r : ℝ))
  have hcA_pos : 0 < cA := rpow_inv_nat_pos (by omega) hA_pos
  have hcA_pow : cA ^ r = A := rpow_inv_nat_pow (by omega) (le_of_lt hA_pos)
  have hcA_le1 : cA ≤ 1 := by
    apply le_of_pow_le_pow_nn (by omega : 1 ≤ r) (le_of_lt hcA_pos) (by norm_num)
    rw [hcA_pow, one_pow]; exact hA_le1
  rcases rotCost_rational_upper_eventually hr hp h2p hcop hirr hlim
    (show (0 : ℝ) < 1 by norm_num) with ⟨N_up, hN_up⟩
  set θ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (r : ℝ)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le_eps : θ ≤ ε / (2 * (r : ℝ)) := min_le_right _ _
  set pq : ℝ := (p : ℝ) / (q : ℝ)
  have hpq_pos : 0 < pq := div_pos hppos hqpos
  have hpq_lt_half : pq < 1 / 2 := by
    have h2pR : 2 * (p : ℝ) < (q : ℝ) := by exact_mod_cast h2p
    have hmul : (q : ℝ) * pq < (q : ℝ) * (1 / 2) := by
      have heq : (q : ℝ) * pq = (p : ℝ) := by dsimp only [pq]; field_simp [ne_of_gt hqpos]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hqpos)
  set α_lo : ℝ := pq / 2
  have hα_lo_pos : 0 < α_lo := by dsimp only [α_lo]; linarith
  set δ_slope : ℝ := min (pq / 2) ((1 / 2 - pq) / 2)
  have hδ_slope_pos : 0 < δ_slope := lt_min (by linarith) (by linarith)
  set ξ_err : ℝ := (m : ℝ) * θ / (2 * ((r : ℝ) + 1) * (q : ℝ))
  have hξ_err_pos : 0 < ξ_err :=
    div_pos (mul_pos hmpos hθ_pos) (mul_pos (by linarith) hqpos)
  set ξ : ℝ := min δ_slope ξ_err
  have hξ_pos : 0 < ξ := lt_min hδ_slope_pos hξ_err_pos
  rcases eventually_atTop.mp hirr with ⟨N_irr, hN_irr⟩
  rcases eventually_slope_err_lt hlim hξ_pos with ⟨N_lim, hN_lim⟩
  set C_cap : ℝ := (2 * (r : ℝ) + 1) ^ u
  have hC_cap_nn : 0 ≤ C_cap := pow_nonneg (by linarith) u
  set B₁ : ℝ := max 2 ((q : ℝ) * C_cap)
  set B₂ : ℝ := max ((C_cap + 1) / α_lo) (2 * (r : ℝ) / ε + 1)
  set B₃ : ℝ := 2 * ((r : ℝ) + 1) * (1 + (q : ℝ)) / ((m : ℝ) * θ)
  set B_min : ℝ := max B₁ (max B₂ B₃)
  refine ⟨max (max N_up (max N_irr N_lim)) ((Nat.ceil B_min) ^ r + 2), ?_⟩
  intro N hN
  have hN_left : max N_up (max N_irr N_lim) ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_up : N_up ≤ N := le_trans (le_max_left _ _) hN_left
  have hN_ge_irr : N_irr ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_left
  have hN_ge_lim : N_lim ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_left
  have hN_ge_pow : (Nat.ceil B_min) ^ r + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hirrN : Irrational (α N) := hN_irr N hN_ge_irr
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_ge_min : B_min ≤ B := rpow_ge_of_nat_ge (by omega) B_min (by omega)
  have hB_ge_B1 : B₁ ≤ B := le_trans (le_max_left _ _) hB_ge_min
  have hB_ge_B23 : max B₂ B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_min
  have hB_ge_B2 : B₂ ≤ B := le_trans (le_max_left _ _) hB_ge_B23
  have hB_ge_B3 : B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_B23
  have hB_ge2 : 2 ≤ B := le_trans (le_max_left _ _) hB_ge_B1
  have hB_geqC : (q : ℝ) * C_cap ≤ B := le_trans (le_max_right _ _) hB_ge_B1
  have hB_ge_cap : (C_cap + 1) / α_lo ≤ B := le_trans (le_max_left _ _) hB_ge_B2
  have hB_ge_eps : 2 * (r : ℝ) / ε + 1 ≤ B := le_trans (le_max_right _ _) hB_ge_B2
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ r = (N : ℝ) := rpow_inv_nat_pow (by omega) (le_of_lt hN_pos)
  have hB_split : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hru, hB_pow]
  have hBu_ge_B : B ≤ B ^ u := le_pow_self_of_one_le (by linarith) hu
  have hBu_ge1 : 1 ≤ B ^ u := by linarith
  have hBerr : B * |α N - pq| < ξ := hN_lim N hN_ge_lim
  have herr_lt_ξ : |α N - pq| < ξ := by
    have h1 : 1 * |α N - pq| ≤ B * |α N - pq| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hα_gt_lo : α_lo < α N := by
    have h3 : |α N - pq| < pq / 2 :=
      lt_of_lt_of_le herr_lt_ξ (le_trans (min_le_left _ _) (min_le_left _ _))
    rcases abs_lt.mp h3 with ⟨hl, _⟩; dsimp only [α_lo]; linarith
  have hα0 : 0 < α N := lt_trans hα_lo_pos hα_gt_lo
  have hα1 : α N < 1 / 2 := by
    have h3 : |α N - pq| < (1 / 2 - pq) / 2 :=
      lt_of_lt_of_le herr_lt_ξ (le_trans (min_le_left _ _) (min_le_right _ _))
    rcases abs_lt.mp h3 with ⟨_, hr_lt⟩; linarith
  have hBerr_lt_err : B * |α N - pq| < ξ_err := lt_of_lt_of_le hBerr (min_le_right _ _)
  have hαB_ge : C_cap + 1 ≤ α_lo * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_cap (le_of_lt hα_lo_pos)
    have heq : α_lo * ((C_cap + 1) / α_lo) = C_cap + 1 := by field_simp [ne_of_gt hα_lo_pos]
    linarith
  have ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α N) := by
    apply one_le_nat_floor_of_one_le
    have hNα_ge_lo : (α_lo * B) * B ^ u ≤ (N : ℝ) * α N := by
      have h1 : (N : ℝ) * α_lo ≤ (N : ℝ) * α N :=
        mul_le_mul_of_nonneg_left (le_of_lt hα_gt_lo) (le_of_lt hN_pos)
      have h2 : (N : ℝ) * α_lo = (α_lo * B) * B ^ u := by rw [← hB_split]; ring
      linarith
    have h1 : 1 ≤ (α_lo * B) * B ^ u := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 1 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α_lo * B) * B ^ u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  rcases rotCost_lower_bound (N := N) (r := r) (q := q) (p := p) (α := α N)
    hN2 (by omega) hq hirrN hα0 hα1 ha_pos with ⟨b, s, _, hbs, hlb⟩
  have hup : (rotCost r N (α N) : ℝ) / B < (r : ℝ) * cA + 1 := hN_up N hN_ge_up
  have hcost_ub : (rotCost r N (α N) : ℝ) ≤ ((r : ℝ) + 1) * B := by
    have hrc : (r : ℝ) * cA ≤ (r : ℝ) := by simpa using mul_le_mul_of_nonneg_left hcA_le1 hr_nn
    exact le_of_lt (lt_mul_of_div_lt_right hB_pos (by linarith))
  have hs_le : (s : ℝ) ≤ ((r : ℝ) + 1) * B := by
    have : (s : ℝ) ≤ (rotCost r N (α N) : ℝ) := by
      exact_mod_cast (show s ≤ rotCost r N (α N) by omega)
    linarith
  have hb_le_B : (b : ℝ) ≤ ((r : ℝ) + 1) * B := by
    have : (b : ℝ) ≤ (rotCost r N (α N) : ℝ) := by
      exact_mod_cast (show b ≤ rotCost r N (α N) by omega)
    linarith
  rcases rational_lower_cap_bounds hr hq hN_pos hB_ge2 hB_split hBu_ge1 hα0 hα1 hα_gt_lo
      hαB_ge hB_geqC rfl hs_le with ⟨hcap_le_a, hcap_le_Na, hqcap_le_N⟩
  have hproj := (hlb hcap_le_a hcap_le_Na).2 hqcap_le_N
  have hbE_le := rational_lower_bE_bound hr hq hm1 hN_pos hB_pos hB_split hBu_ge_B hθ_pos
    hBerr_lt_err hB_ge_B3 hb_le_B
  exact rational_lower_amgm_finish hr hq hN_pos rfl hB_pos hε rfl hA_pos rfl hcA_pos hcA_le1
    hθ_pos hθ_le_half hθ_le_eps hB_ge_eps hbs hproj hbE_le

/-! ## Main Theorem: Equation `(rat)` -/

/-- **Equation `(rat)` from the manuscript**:
    For fixed `r ≥ 2`, `0 < p`, `2 * p < q`, `gcd(p, q) = 1`, `m = ⌈q/2⌉`, `A = m / q`,
    if `α_N` is eventually irrational and `N^(1/r) * |α_N - p/q| → 0`, then
    `D_r(N, α_N) / N^(1/r) → r * A^(1/r)` as `N → ∞`. -/
theorem rotCost_rational_approach {r p q : ℕ}
    (hr : 2 ≤ r) (hp : 0 < p) (h2p : 2 * p < q) (hcop : Nat.Coprime p q)
    {α : ℕ → ℝ}
    (hirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0)) :
    let m : ℕ := (q + 1) / 2
    let A : ℝ := (m : ℝ) / (q : ℝ)
    Tendsto
      (fun N : ℕ => (rotCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
      atTop
      (nhds ((r : ℝ) * A ^ (1 / (r : ℝ)))) := by
  intro m A
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases rotCost_rational_upper_eventually hr hp h2p hcop hirr hlim hε with ⟨N_up, hN_up⟩
  rcases rotCost_rational_lower_eventually hr hp h2p hcop hirr hlim hε with ⟨N_lo, hN_lo⟩
  refine ⟨max N_up N_lo, ?_⟩
  intro N hN
  rw [Real.dist_eq, abs_lt]
  have h1 := hN_up N (le_trans (le_max_left _ _) hN)
  have h2 := hN_lo N (le_trans (le_max_right _ _) hN)
  constructor <;> linarith

end RotationRationalLimit


end

end Papers.circle_search
