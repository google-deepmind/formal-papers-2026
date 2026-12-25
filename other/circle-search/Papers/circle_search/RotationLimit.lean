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
# RotationLimit

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Asymptotic Cost of Rotation-Word Search at Fixed Irrational Slope (`RotationLimit.lean`)

Formalization of Equation `(irr)` from the manuscript:
for fixed `r ≥ 2` and fixed irrational `α ∈ (0, 1/2)`,
`D_r(N, α) / N^(1/r) → r * (1/2)^(1/r)` as `N → ∞`.

Uses only the unmodified declarations from `CircleMultiRound` (`capF_pow_le`, `r_round_am_gm_real`,
`pow_le_pow_nn`, `le_of_pow_le_pow_nn`) and `RotationSearch`
(`rotCost_lower_bound` with `q = 1, p = 0`, `rotCost_grid_upper`, `irrational_fract_half_dense`).
-/

open Filter
open CircleMultiRound
open RotationSearch

namespace RotationLimit

/-! ## Elementary Power, Division & Floor Helpers -/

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

/-! ## Upper Bound for Equation `(irr)` -/

private lemma rotCost_irrational_upper_grid_bound {r N b L_δ : ℕ} {α ε : ℝ}
    (hr : 2 ≤ r) (hN2 : 2 ≤ N) (hb1 : 1 ≤ b) (hbN : b < N)
    (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hε : 0 < ε)
    (ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α)) (hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * α))
    {B c₀ δ : ℝ} (hB_pos : 0 < B)
    (hB_split : B * B ^ (r - 1) = (N : ℝ)) (hBu_ge1 : 1 ≤ B ^ (r - 1))
    (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1) (hc₀_split : c₀ * c₀ ^ (r - 1) = 1 / 2)
    (hδ_def : δ = ε / (6 * (r : ℝ))) (hδ_pos : 0 < δ)
    (hB_ge_eps : 2 * ((L_δ : ℝ) + 1) / ε + 1 ≤ B) (hB_ge_a : (2 + 3 * δ) / α ≤ B)
    (hcB_ge_delta : 4 / δ + 1 ≤ c₀ * B) (hcB_ge1 : 1 ≤ c₀ * B)
    (hb_lt : (b : ℝ) < c₀ * B + (L_δ : ℝ) + 1)
    (hNb_le : (N : ℝ) / (b : ℝ) ≤ B ^ (r - 1) / c₀)
    (hfract_close : |Int.fract ((b : ℝ) * α) - 1 / 2| < δ) :
    (rotCost r N α : ℝ) / B < (r : ℝ) * c₀ + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  set f : ℝ := Int.fract ((b : ℝ) * α)
  set M_ideal : ℝ := ((N : ℝ) / (b : ℝ)) * max f (1 - f)
  have hmax_le : max f (1 - f) ≤ 1 / 2 + δ := by
    rcases abs_lt.mp hfract_close with ⟨h1, h2⟩
    exact max_le (by linarith) (by linarith)
  have hmax_nn : 0 ≤ max f (1 - f) := le_trans (Int.fract_nonneg _) (le_max_left _ _)
  have hM_nn : 0 ≤ M_ideal :=
    mul_nonneg (div_nonneg (le_of_lt hN_pos) (le_of_lt hb_pos)) hmax_nn
  have hM_le : M_ideal ≤ (c₀ * B) ^ u * (1 + 2 * δ) := by
    have hstep1 : M_ideal ≤ (B ^ u / c₀) * (1 / 2 + δ) := by
      calc M_ideal = ((N : ℝ) / (b : ℝ)) * max f (1 - f) := rfl
        _ ≤ (B ^ u / c₀) * max f (1 - f) := mul_le_mul_of_nonneg_right hNb_le hmax_nn
        _ ≤ (B ^ u / c₀) * (1 / 2 + δ) :=
            mul_le_mul_of_nonneg_left hmax_le (div_nonneg (by linarith) (le_of_lt hc₀_pos))
    have hident : (B ^ u / c₀) * (1 / 2 + δ) = (c₀ * B) ^ u * (1 + 2 * δ) := by
      rw [mul_pow]
      have hmul : c₀ * ((B ^ u / c₀) * (1 / 2 + δ)) = c₀ * (c₀ ^ u * B ^ u * (1 + 2 * δ)) := by
        have hlhs : c₀ * ((B ^ u / c₀) * (1 / 2 + δ)) = B ^ u * (1 / 2 + δ) := by
          field_simp [ne_of_gt hc₀_pos]
        have hrhs : c₀ * (c₀ ^ u * B ^ u * (1 + 2 * δ)) = (c₀ * c₀ ^ u) * B ^ u * (1 + 2 * δ) := by
          ring
        rw [hlhs, hrhs, hc₀_split]; ring
      exact mul_left_cancel₀ (ne_of_gt hc₀_pos) hmul
    linarith
  set G : ℕ := Nat.floor M_ideal + 4
  have h4_le : 4 ≤ δ * (c₀ * B) ^ u := by
    have hcBu_ge : c₀ * B ≤ (c₀ * B) ^ u := le_pow_self_of_one_le hcB_ge1 hu
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 4 / δ ≤ (c₀ * B) ^ u) (le_of_lt hδ_pos)
    have heq : δ * (4 / δ) = 4 := by field_simp [ne_of_gt hδ_pos]
    linarith
  have hG_le_real : (G : ℝ) ≤ (c₀ * B) ^ u * (1 + 3 * δ) := by
    have hfl : (Nat.floor M_ideal : ℝ) ≤ M_ideal := Nat.floor_le hM_nn
    have hGR : (G : ℝ) = (Nat.floor M_ideal : ℝ) + 4 := by dsimp only [G]; push_cast; ring
    have hcomb : (c₀ * B) ^ u * (1 + 2 * δ) + δ * (c₀ * B) ^ u = (c₀ * B) ^ u * (1 + 3 * δ) := by
      ring
    linarith
  have hG_le_a : G ≤ Nat.floor ((N : ℝ) * α) := by
    have hc₀u_le1 : c₀ ^ u ≤ 1 := by simpa using pow_le_pow_nn (le_of_lt hc₀_pos) hc₀_le1 u
    have hcBu_le_Bu : (c₀ * B) ^ u ≤ B ^ u := by
      rw [mul_pow]
      calc c₀ ^ u * B ^ u ≤ 1 * B ^ u := mul_le_mul_of_nonneg_right hc₀u_le1 (by linarith)
        _ = B ^ u := one_mul _
    have hG_le_Bu : (G : ℝ) ≤ B ^ u * (1 + 3 * δ) :=
      le_trans hG_le_real (mul_le_mul_of_nonneg_right hcBu_le_Bu (by linarith))
    have hαB_ge : 2 + 3 * δ ≤ α * B := by
      have hmul := mul_le_mul_of_nonneg_left hB_ge_a (le_of_lt hα0)
      have heq : α * ((2 + 3 * δ) / α) = 2 + 3 * δ := by field_simp [ne_of_gt hα0]
      linarith
    have hNα_eq : (N : ℝ) * α = (α * B) * B ^ u := by rw [← hB_split]; ring
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * α)
    have h1 : (2 + 3 * δ) * B ^ u ≤ (N : ℝ) * α := by
      rw [hNα_eq]; exact mul_le_mul_of_nonneg_right hαB_ge (by linarith)
    have hsplit : B ^ u * (1 + 3 * δ) + B ^ u = (2 + 3 * δ) * B ^ u := by ring
    have hstrict : (G : ℝ) < (Nat.floor ((N : ℝ) * α) : ℝ) + 1 := by linarith
    have hlt_nat : G < Nat.floor ((N : ℝ) * α) + 1 := by exact_mod_cast hstrict
    omega
  set K : ℕ := Nat.floor (c₀ * B * (1 + 3 * δ))
  have hK_nn : 0 ≤ c₀ * B * (1 + 3 * δ) :=
    mul_nonneg (mul_nonneg (le_of_lt hc₀_pos) (le_of_lt hB_pos)) (by linarith)
  have hK_le : (K : ℝ) ≤ c₀ * B * (1 + 3 * δ) := Nat.floor_le hK_nn
  have hK1_gt : c₀ * B * (1 + 3 * δ) < ((K + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (c₀ * B * (1 + 3 * δ)); push_cast; exact this
  have hG_pow : G ≤ (K + 1) ^ u := by
    have h13_le : 1 + 3 * δ ≤ (1 + 3 * δ) ^ u := le_pow_self_of_one_le (by linarith) hu
    have hR : (G : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ u := by
      calc (G : ℝ) ≤ (c₀ * B) ^ u * (1 + 3 * δ) := hG_le_real
        _ ≤ (c₀ * B) ^ u * (1 + 3 * δ) ^ u :=
            mul_le_mul_of_nonneg_left h13_le (pow_nonneg (by linarith) u)
        _ = (c₀ * B * (1 + 3 * δ)) ^ u := (mul_pow _ _ u).symm
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ u := pow_le_pow_nn hK_nn (le_of_lt hK1_gt) u
    exact_mod_cast hR
  have hcost_le : rotCost r N α ≤ b + u * K :=
    rotCost_grid_upper (N := N) (r := r) (b := b) (K := K) (α := α)
      hN2 hr hb1 hbN hirr hα0 hα1 ha_pos hcov_step hG_le_a hG_pow
  have hcost_R : (rotCost r N α : ℝ) ≤ (b : ℝ) + (u : ℝ) * (K : ℝ) := by exact_mod_cast hcost_le
  have huR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hru
  have huK : (u : ℝ) * (K : ℝ) ≤ (u : ℝ) * (c₀ * B * (1 + 3 * δ)) :=
    mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg u)
  have h3uδ : 3 * (u : ℝ) * c₀ * δ ≤ ε / 2 := by
    have huc : (u : ℝ) * c₀ ≤ (r : ℝ) * 1 := by
      calc (u : ℝ) * c₀ ≤ (r : ℝ) * c₀ :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hc₀_pos)
        _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hc₀_le1 (le_of_lt hrpos)
    have h1 : 3 * (u : ℝ) * c₀ * δ ≤ 3 * (r : ℝ) * 1 * δ := by
      calc 3 * (u : ℝ) * c₀ * δ = (3 * δ) * ((u : ℝ) * c₀) := by ring
        _ ≤ (3 * δ) * ((r : ℝ) * 1) := mul_le_mul_of_nonneg_left huc (by linarith)
        _ = 3 * (r : ℝ) * 1 * δ := by ring
    have h6r0 : (6 : ℝ) * (r : ℝ) ≠ 0 := by linarith
    have h2 : 3 * (r : ℝ) * 1 * δ = ε / 2 := by
      rw [hδ_def]; field_simp [ne_of_gt hrpos, h6r0]; norm_num
    linarith
  have hL_lt : (L_δ : ℝ) + 1 < (ε / 2) * B := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : 2 * ((L_δ : ℝ) + 1) / ε < B)
      (show 0 < ε / 2 by linarith)
    have heq : (ε / 2) * (2 * ((L_δ : ℝ) + 1) / ε) = (L_δ : ℝ) + 1 := by field_simp [ne_of_gt hε]
    linarith
  have hnum : (rotCost r N α : ℝ) < ((r : ℝ) * c₀ + ε) * B := by
    have hcomb : c₀ * B + (u : ℝ) * (c₀ * B * (1 + 3 * δ)) =
        (r : ℝ) * c₀ * B + (3 * (u : ℝ) * c₀ * δ) * B := by
      have : 1 + (u : ℝ) = (r : ℝ) := by linarith
      calc c₀ * B + (u : ℝ) * (c₀ * B * (1 + 3 * δ))
          = (1 + (u : ℝ)) * c₀ * B + (3 * (u : ℝ) * c₀ * δ) * B := by ring
        _ = (r : ℝ) * c₀ * B + (3 * (u : ℝ) * c₀ * δ) * B := by rw [this]
    have h3uB : (3 * (u : ℝ) * c₀ * δ) * B ≤ (ε / 2) * B :=
      mul_le_mul_of_nonneg_right h3uδ (le_of_lt hB_pos)
    have hrhs : (r : ℝ) * c₀ * B + (ε / 2) * B + (ε / 2) * B = ((r : ℝ) * c₀ + ε) * B := by ring
    linarith
  exact div_lt_of_lt_mul_right hB_pos hnum

/-- Asymptotic upper bound for Equation `(irr)`: for fixed `r ≥ 2`, irrational `α ∈ (0, 1/2)`,
    and any `ε > 0`, eventually `D_r(N, α) / N^(1/r) < r * (1/2)^(1/r) + ε`. -/
theorem rotCost_irrational_upper_eventually {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (rotCost r N α : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) <
        (r : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ)) + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  set c₀ : ℝ := (1 / 2 : ℝ) ^ (1 / (r : ℝ))
  have hc₀_pos : 0 < c₀ := rpow_inv_nat_pos (by omega) (by norm_num)
  have hc₀_pow : c₀ ^ r = 1 / 2 := rpow_inv_nat_pow (by omega) (by norm_num)
  have hc₀_le1 : c₀ ≤ 1 := by
    apply le_of_pow_le_pow_nn (by omega : 1 ≤ r) (le_of_lt hc₀_pos) (by norm_num)
    rw [hc₀_pow, one_pow]; norm_num
  have hc₀_split : c₀ * c₀ ^ u = 1 / 2 := by rw [← pow_succ', hru, hc₀_pow]
  set δ : ℝ := ε / (6 * (r : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  rcases irrational_fract_half_dense hirr hδ_pos with ⟨L_δ, hL_δ⟩
  set B₁ : ℝ := max 3 ((L_δ : ℝ) + 3)
  set B₂ : ℝ := max (2 * ((L_δ : ℝ) + 1) / ε + 1) ((4 / δ + 1) / c₀)
  set B₃ : ℝ := max (3 / (α * c₀)) ((2 + 3 * δ) / α)
  set B_min : ℝ := max B₁ (max B₂ B₃)
  refine ⟨(Nat.ceil B_min) ^ r + 2, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_ge_min : B_min ≤ B := rpow_ge_of_nat_ge (by omega) B_min (by omega)
  have hB_ge_B1 : B₁ ≤ B := le_trans (le_max_left _ _) hB_ge_min
  have hB_ge_B23 : max B₂ B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_min
  have hB_ge_B2 : B₂ ≤ B := le_trans (le_max_left _ _) hB_ge_B23
  have hB_ge_B3 : B₃ ≤ B := le_trans (le_max_right _ _) hB_ge_B23
  have hB_ge3 : 3 ≤ B := le_trans (le_max_left _ _) hB_ge_B1
  have hB_geL : (L_δ : ℝ) + 3 ≤ B := le_trans (le_max_right _ _) hB_ge_B1
  have hB_ge_eps : 2 * ((L_δ : ℝ) + 1) / ε + 1 ≤ B := le_trans (le_max_left _ _) hB_ge_B2
  have hB_ge_delta : (4 / δ + 1) / c₀ ≤ B := le_trans (le_max_right _ _) hB_ge_B2
  have hB_ge_cov : 3 / (α * c₀) ≤ B := le_trans (le_max_left _ _) hB_ge_B3
  have hB_ge_a : (2 + 3 * δ) / α ≤ B := le_trans (le_max_right _ _) hB_ge_B3
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ r = (N : ℝ) := rpow_inv_nat_pow (by omega) (le_of_lt hN_pos)
  have hB_split : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hru, hB_pow]
  have hBu_ge_B : B ≤ B ^ u := le_pow_self_of_one_le (by linarith) hu
  have hBu_ge1 : 1 ≤ B ^ u := by linarith
  set M : ℕ := Nat.ceil (c₀ * B)
  rcases hL_δ M with ⟨b, hMb, hbM, hfract_close⟩
  have hcB_le_M : c₀ * B ≤ (M : ℝ) := Nat.le_ceil (c₀ * B)
  have hM_lt : (M : ℝ) < c₀ * B + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hc₀_pos) (le_of_lt hB_pos))
  have hcB_le_b : c₀ * B ≤ (b : ℝ) := le_trans hcB_le_M (by exact_mod_cast hMb)
  have hb_lt : (b : ℝ) < c₀ * B + (L_δ : ℝ) + 1 := by
    have hbR : (b : ℝ) ≤ (M : ℝ) + (L_δ : ℝ) := by exact_mod_cast hbM
    linarith
  have hcB_ge_delta : 4 / δ + 1 ≤ c₀ * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_delta (le_of_lt hc₀_pos)
    have heq : c₀ * ((4 / δ + 1) / c₀) = 4 / δ + 1 := by field_simp [ne_of_gt hc₀_pos]
    linarith
  have hcB_ge1 : 1 ≤ c₀ * B := by have : 0 < 4 / δ := div_pos (by norm_num) hδ_pos; linarith
  have hb1 : 1 ≤ b := by exact_mod_cast (le_trans hcB_ge1 hcB_le_b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hbN : b < N := by
    have hlt : (b : ℝ) < (N : ℝ) := by
      have h1 : c₀ * B ≤ B := by
        calc c₀ * B ≤ 1 * B := mul_le_mul_of_nonneg_right hc₀_le1 (le_of_lt hB_pos)
          _ = B := one_mul B
      have h2 : B + (L_δ : ℝ) + 1 < B * B := by
        have hsq : 0 ≤ (B - 3) * (B - 3) := mul_nonneg (by linarith) (by linarith)
        have hident : B * B - (B + (L_δ : ℝ) + 1) =
            (B - 3) * (B - 3) + 4 * (B - 3) + (B - ((L_δ : ℝ) + 3)) + 5 := by ring
        linarith
      have h3 : B * B ≤ B * B ^ u := mul_le_mul_of_nonneg_left hBu_ge_B (le_of_lt hB_pos)
      linarith
    exact_mod_cast hlt
  have hαB_ge3c : 3 / c₀ ≤ α * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_cov (le_of_lt hα0)
    have hαc0 : α * c₀ ≠ 0 := ne_of_gt (mul_pos hα0 hc₀_pos)
    have heq : α * (3 / (α * c₀)) = 3 / c₀ := by field_simp [ne_of_gt hα0, ne_of_gt hc₀_pos, hαc0]
    linarith
  have h3_le_3c : 3 ≤ 3 / c₀ := by
    have hmul : c₀ * 3 ≤ c₀ * (3 / c₀) := by
      have heq : c₀ * (3 / c₀) = 3 := by field_simp [ne_of_gt hc₀_pos]
      linarith
    exact le_of_mul_le_mul_left hmul hc₀_pos
  have ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α) := by
    apply one_le_nat_floor_of_one_le
    have hNα : (N : ℝ) * α = (α * B) * B ^ u := by rw [← hB_split]; ring
    rw [hNα]
    calc (1 : ℝ) ≤ 3 * 1 := by norm_num
      _ ≤ 3 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
      _ ≤ (α * B) * B ^ u := mul_le_mul_of_nonneg_right (le_trans h3_le_3c hαB_ge3c) (by linarith)
  have hNb_le : (N : ℝ) / (b : ℝ) ≤ B ^ u / c₀ := by
    have hmul : (c₀ * (b : ℝ)) * ((N : ℝ) / (b : ℝ)) ≤ (c₀ * (b : ℝ)) * (B ^ u / c₀) := by
      have h1 : (c₀ * (b : ℝ)) * ((N : ℝ) / (b : ℝ)) = (c₀ * B) * B ^ u := by
        rw [← hB_split]; field_simp [ne_of_gt hb_pos]
      have h2 : (c₀ * (b : ℝ)) * (B ^ u / c₀) = (b : ℝ) * B ^ u := by
        field_simp [ne_of_gt hc₀_pos]
      rw [h1, h2]; exact mul_le_mul_of_nonneg_right hcB_le_b (by linarith)
    exact le_of_mul_le_mul_left hmul (mul_pos hc₀_pos hb_pos)
  have hcov_step : (N + b - 1) / b ≤ Nat.floor ((N : ℝ) * α) := by
    have hdivR : (b : ℝ) * (((N + b - 1) / b : ℕ) : ℝ) ≤ (N : ℝ) + (b : ℝ) := by
      exact_mod_cast (show b * ((N + b - 1) / b) ≤ N + b by
        have := Nat.div_add_mod (N + b - 1) b; omega)
    have hq_le : (((N + b - 1) / b : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) + 1 := by
      have hmul : (b : ℝ) * (((N + b - 1) / b : ℕ) : ℝ) ≤ (b : ℝ) * ((N : ℝ) / (b : ℝ) + 1) := by
        have heq : (b : ℝ) * ((N : ℝ) / (b : ℝ) + 1) = (N : ℝ) + (b : ℝ) := by
          field_simp [ne_of_gt hb_pos]
        linarith
      exact le_of_mul_le_mul_left hmul hb_pos
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * α)
    have hdiff_ge2 : 2 ≤ α * B - 1 / c₀ := by
      have h1c : 1 ≤ 1 / c₀ := by
        have hmul : c₀ * 1 ≤ c₀ * (1 / c₀) := by
          have heq : c₀ * (1 / c₀) = 1 := by field_simp [ne_of_gt hc₀_pos]
          linarith
        exact le_of_mul_le_mul_left hmul hc₀_pos
      have : 3 / c₀ - 1 / c₀ = 2 * (1 / c₀) := by ring
      linarith
    have hNα_eq : (N : ℝ) * α = (α * B) * B ^ u := by rw [← hB_split]; ring
    have hBu_c : B ^ u / c₀ = (1 / c₀) * B ^ u := by ring
    have h2_le : 2 ≤ (α * B - 1 / c₀) * B ^ u := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
        _ ≤ (α * B - 1 / c₀) * B ^ u := mul_le_mul_of_nonneg_right hdiff_ge2 (by linarith)
    have hdist : (α * B - 1 / c₀) * B ^ u = (α * B) * B ^ u - (1 / c₀) * B ^ u := by ring
    have hstrict : (((N + b - 1) / b : ℕ) : ℝ) < (Nat.floor ((N : ℝ) * α) : ℝ) + 1 := by linarith
    have hlt_nat : (N + b - 1) / b < Nat.floor ((N : ℝ) * α) + 1 := by exact_mod_cast hstrict
    omega
  exact rotCost_irrational_upper_grid_bound hr hN2 hb1 hbN hirr hα0 hα1 hε ha_pos hcov_step
    hB_pos hB_split hBu_ge1 hc₀_pos hc₀_le1 hc₀_split rfl hδ_pos hB_ge_eps hB_ge_a
    hcB_ge_delta hcB_ge1 hb_lt hNb_le hfract_close

/-! ## Lower Bound for Equation `(irr)` -/

/-- Asymptotic lower bound for Equation `(irr)`: for fixed `r ≥ 2`, irrational `α ∈ (0, 1/2)`,
    and any `ε > 0`, eventually `r * (1/2)^(1/r) - ε < D_r(N, α) / N^(1/r)`. -/
theorem rotCost_irrational_lower_eventually {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (r : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ)) - ε <
        (rotCost r N α : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  set c₀ : ℝ := (1 / 2 : ℝ) ^ (1 / (r : ℝ))
  have hc₀_pos : 0 < c₀ := rpow_inv_nat_pos (by omega) (by norm_num)
  have hc₀_pow : c₀ ^ r = 1 / 2 := rpow_inv_nat_pow (by omega) (by norm_num)
  have hc₀_le1 : c₀ ≤ 1 := by
    apply le_of_pow_le_pow_nn (by omega : 1 ≤ r) (le_of_lt hc₀_pos) (by norm_num)
    rw [hc₀_pow, one_pow]
    norm_num
  -- Obtain an `O(N^(1/r))` upper bound from `rotCost_irrational_upper_eventually` at `ε = 1`.
  rcases rotCost_irrational_upper_eventually hr hirr hα0 hα1 (show (0 : ℝ) < 1 by norm_num) with
    ⟨N₁, hN₁⟩
  set C_cap : ℝ := (2 * (r : ℝ) + 1) ^ u
  have hC_cap_nn : 0 ≤ C_cap := pow_nonneg (by linarith) u
  set B_min : ℝ := max 2 (max ((C_cap + 1) / α) ((r : ℝ) / ε + 1))
  refine ⟨max N₁ ((Nat.ceil B_min) ^ r + 2), ?_⟩
  intro N hN
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_pow : (Nat.ceil B_min) ^ r + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_ge_min : B_min ≤ B := rpow_ge_of_nat_ge (by omega) B_min (by omega)
  have hB_ge2 : 2 ≤ B := le_trans (le_max_left _ _) hB_ge_min
  have hB_ge_rest : max ((C_cap + 1) / α) ((r : ℝ) / ε + 1) ≤ B :=
    le_trans (le_max_right _ _) hB_ge_min
  have hB_ge_cap : (C_cap + 1) / α ≤ B := le_trans (le_max_left _ _) hB_ge_rest
  have hB_ge_eps : (r : ℝ) / ε + 1 ≤ B := le_trans (le_max_right _ _) hB_ge_rest
  have hB_pos : 0 < B := by linarith
  have hB_pow : B ^ r = (N : ℝ) := rpow_inv_nat_pow (by omega) (le_of_lt hN_pos)
  have hB_split : B * B ^ u = (N : ℝ) := by
    rw [← pow_succ', hru, hB_pow]
  have hBu_ge1 : 1 ≤ B ^ u := le_trans (by linarith) (le_pow_self_of_one_le (by linarith) hu)
  have hαB_ge : C_cap + 1 ≤ α * B := by
    have hmul := mul_le_mul_of_nonneg_left hB_ge_cap (le_of_lt hα0)
    have heq : α * ((C_cap + 1) / α) = C_cap + 1 := by field_simp [ne_of_gt hα0]
    linarith
  have ha_pos : 1 ≤ Nat.floor ((N : ℝ) * α) := by
    apply one_le_nat_floor_of_one_le
    have hNα : (N : ℝ) * α = (α * B) * B ^ u := by rw [← hB_split]; ring
    rw [hNα]
    have hαB1 : 1 ≤ α * B := by linarith
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 1 * B ^ u := mul_le_mul_of_nonneg_left hBu_ge1 (by norm_num)
      _ ≤ (α * B) * B ^ u := mul_le_mul_of_nonneg_right hαB1 (by linarith)
  -- Apply `rotCost_lower_bound` with `q = 1, p = 0`.
  rcases rotCost_lower_bound (N := N) (r := r) (q := 1) (p := 0) (α := α)
    hN2 (by omega) (by omega) hirr hα0 hα1 ha_pos with
    ⟨b, s, _, hbs, hlb⟩
  -- Deduce `capF u s ≤ ⌊N * α⌋` from `rotCost r N α ≤ (r + 1) * B` and `capF_pow_le`.
  have hup : (rotCost r N α : ℝ) / B < (r : ℝ) * c₀ + 1 := hN₁ N hN_ge_N1
  have hcost_ub : (rotCost r N α : ℝ) ≤ ((r : ℝ) + 1) * B := by
    have hrc : (r : ℝ) * c₀ ≤ (r : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hc₀_le1 hr_nn
    have h1 : (rotCost r N α : ℝ) / B < (r : ℝ) + 1 := by linarith
    exact le_of_lt (lt_mul_of_div_lt_right hB_pos h1)
  have hcap_le_a : capF u s ≤ Nat.floor ((N : ℝ) * α) := by
    have hcap_pow : (u : ℝ) ^ u * (capF u s : ℝ) ≤ ((u + s : ℕ) : ℝ) ^ u := by
      exact_mod_cast capF_pow_le hu s
    have hu_pow_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ u := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have := pow_le_pow_nn (by norm_num : (0 : ℝ) ≤ 1) h1 u
      simpa using this
    have hus_le : ((u + s : ℕ) : ℝ) ≤ (2 * (r : ℝ) + 1) * B := by
      have hs_le : (s : ℝ) ≤ (rotCost r N α : ℝ) := by
        have : s ≤ rotCost r N α := by omega
        exact_mod_cast this
      have hu_le_rB : (u : ℝ) ≤ (r : ℝ) * B := by
        have h1 : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show u ≤ r by omega)
        calc
          (u : ℝ) ≤ (r : ℝ) := h1
          _ = (r : ℝ) * 1 := (mul_one _).symm
          _ ≤ (r : ℝ) * B := mul_le_mul_of_nonneg_left (by linarith) hr_nn
      have hcomb : (r : ℝ) * B + ((r : ℝ) + 1) * B = (2 * (r : ℝ) + 1) * B := by ring
      push_cast
      linarith
    have hcap_R : (capF u s : ℝ) ≤ C_cap * B ^ u := by
      calc
        (capF u s : ℝ) = 1 * (capF u s : ℝ) := (one_mul _).symm
        _ ≤ (u : ℝ) ^ u * (capF u s : ℝ) :=
            mul_le_mul_of_nonneg_right hu_pow_ge1 (Nat.cast_nonneg _)
        _ ≤ ((u + s : ℕ) : ℝ) ^ u := hcap_pow
        _ ≤ ((2 * (r : ℝ) + 1) * B) ^ u := pow_le_pow_nn (Nat.cast_nonneg _) hus_le u
        _ = C_cap * B ^ u := mul_pow _ _ u
    have hNα_eq : (N : ℝ) * α = (α * B) * B ^ u := by rw [← hB_split]; ring
    have hfl := Nat.lt_floor_add_one ((N : ℝ) * α)
    have h1 : (C_cap + 1) * B ^ u ≤ (N : ℝ) * α := by
      rw [hNα_eq]
      exact mul_le_mul_of_nonneg_right hαB_ge (by linarith)
    have hdist : C_cap * B ^ u + B ^ u = (C_cap + 1) * B ^ u := by ring
    have hstrict : (capF u s : ℝ) < (Nat.floor ((N : ℝ) * α) : ℝ) + 1 := by
      linarith
    have hlt_nat : capF u s < Nat.floor ((N : ℝ) * α) + 1 := by exact_mod_cast hstrict
    omega
  have h2a1 : 2 * Nat.floor ((N : ℝ) * α) + 1 ≤ N := by
    have hfl := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hα0))
    have hhalf : (N : ℝ) * α < (N : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left hα1 hN_pos
    have hlt : 2 * (Nat.floor ((N : ℝ) * α) : ℝ) < (N : ℝ) := by linarith
    have hltN : 2 * Nat.floor ((N : ℝ) * α) < N := by exact_mod_cast hlt
    omega
  have hcap_le_Na : capF u s ≤ N - (Nat.floor ((N : ℝ) * α) + 1) := by omega
  have hbasic : N ≤ 2 * b * capF u s := (hlb hcap_le_a hcap_le_Na).1
  -- Apply `r_round_am_gm_real` with `X = (1 / 2) * N`.
  have hX_le : (1 / 2 : ℝ) * (N : ℝ) ≤ (b : ℝ) * (capF u s : ℝ) := by
    have hR : (N : ℝ) ≤ 2 * (b : ℝ) * (capF u s : ℝ) := by exact_mod_cast hbasic
    have hassoc : 2 * (b : ℝ) * (capF u s : ℝ) = 2 * ((b : ℝ) * (capF u s : ℝ)) := by ring
    linarith
  have hamgm := r_round_am_gm_real hr (X := (1 / 2 : ℝ) * (N : ℝ))
    (by linarith) hX_le
  have hXrpow : ((1 / 2 : ℝ) * (N : ℝ)) ^ (1 / (r : ℝ)) = c₀ * B :=
    rpow_inv_nat_mul (by omega) (by norm_num) (le_of_lt hN_pos)
  have hbsR : (b + s : ℝ) = (rotCost r N α : ℝ) := by exact_mod_cast hbs
  rw [hXrpow, hbsR] at hamgm
  have hu_lt_εB : ((r - 1 : ℕ) : ℝ) < ε * B := by
    have hu_le_r : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r - 1 ≤ r by omega)
    have h1 : (r : ℝ) / ε < B := by linarith
    have hmul := mul_lt_mul_of_pos_left h1 hε
    have heq : ε * ((r : ℝ) / ε) = (r : ℝ) := by field_simp [ne_of_gt hε]
    linarith
  have hnum : ((r : ℝ) * c₀ - ε) * B < (rotCost r N α : ℝ) := by
    have hdist : ((r : ℝ) * c₀ - ε) * B = (r : ℝ) * (c₀ * B) - ε * B := by ring
    linarith
  exact lt_div_of_mul_lt_right hB_pos hnum

/-! ## Main Theorem: Equation `(irr)` -/

/-- **Equation `(irr)` from the manuscript**:
    For fixed `r ≥ 2` and fixed irrational `α ∈ (0, 1/2)`,
    `D_r(N, α) / N^(1/r) → r * (1/2)^(1/r)` as `N → ∞`. -/
theorem rotCost_irrational_limit {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto
      (fun N : ℕ => (rotCost r N α : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
      atTop
      (nhds ((r : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases rotCost_irrational_upper_eventually hr hirr hα0 hα1 hε with ⟨N_up, hN_up⟩
  rcases rotCost_irrational_lower_eventually hr hirr hα0 hα1 hε with ⟨N_lo, hN_lo⟩
  refine ⟨max N_up N_lo, ?_⟩
  intro N hN
  rw [Real.dist_eq, abs_lt]
  have h1 := hN_up N (le_trans (le_max_left _ _) hN)
  have h2 := hN_lo N (le_trans (le_max_right _ _) hN)
  constructor <;> linarith

end RotationLimit


end

end Papers.circle_search
