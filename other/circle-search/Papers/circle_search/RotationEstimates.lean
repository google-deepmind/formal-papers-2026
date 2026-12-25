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
public import Papers.circle_search.RotationRanks
public import Papers.circle_search.BatchCapacity
public import Papers.circle_search.RotationCost
public import Papers.circle_search.RotationProjectedBounds
public import Papers.circle_search.RotationGrid

/-!
# RotationEstimates

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Estimates for Rotation-Word Search
The first three sections establish the arithmetic and capacity estimates used in
the limiting arguments. The limits themselves are in the companion module.
-/

namespace RotationLimits

open Filter Topology RotationRanks BatchCapacity RotationCost RotationProjectedBounds RotationGrid

/-! ## Section 1: Elementary Real Inequalities and Capacity Upper Bound -/

private lemma pow_le_one_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) : u ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith

private lemma one_lt_pow_of_one_lt {u : ℝ} (h1 : 1 < u) {n : ℕ} (hn : 1 ≤ n) : 1 < u ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h1
    | succ m =>
      rw [pow_succ]
      have hk := ih (Nat.succ_pos m)
      nlinarith

private lemma one_add_mul_le_pow_self {z : ℝ} (hz : -1 ≤ z) (n : ℕ) :
    1 + (n : ℝ) * z ≤ (1 + z) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1z : 0 ≤ 1 + z := by linarith
    have hsq : 0 ≤ (k : ℝ) * z ^ 2 := by positivity
    calc 1 + ((k + 1 : ℕ) : ℝ) * z
        = 1 + (k : ℝ) * z + z := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * z) * (1 + z) := by nlinarith
      _ ≤ (1 + z) ^ k * (1 + z) := mul_le_mul_of_nonneg_right ih h1z
      _ = (1 + z) ^ (k + 1) := by rw [pow_succ]

/-- Two-term weighted AM-GM for natural exponents:
`x * y^n ≤ ((x + n * y) / (n + 1))^(n + 1)`. -/
theorem mul_pow_le_arith_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x * y ^ n ≤ ((x + (n : ℝ) * y) / ((n : ℝ) + 1)) ^ (n + 1) := by
  set A : ℝ := (x + (n : ℝ) * y) / ((n : ℝ) + 1)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA0 : 0 ≤ A := div_nonneg (by positivity) (le_of_lt hden)
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hsum : x + (n : ℝ) * y = 0 := by
      have : A * ((n : ℝ) + 1) = x + (n : ℝ) * y := div_mul_cancel₀ _ (ne_of_gt hden)
      rw [← hAeq, zero_mul] at this
      exact this.symm
    have hx0 : x = 0 := by
      have hny : 0 ≤ (n : ℝ) * y := by positivity
      linarith
    rw [hx0, zero_mul, ← hAeq, zero_pow (Nat.succ_ne_zero n)]
  · set t : ℝ := (A - y) / A
    have hAne : A ≠ 0 := ne_of_gt hApos
    have hy_eq : y = A * (1 - t) := by
      dsimp only [t]; field_simp [hAne]; ring
    have hx_eq : x = A * (1 + (n : ℝ) * t) := by
      have hsum : x + (n : ℝ) * y = ((n : ℝ) + 1) * A := by
        dsimp only [A]; field_simp [ne_of_gt hden]
      dsimp only [t]; field_simp [hAne]; linarith
    have h1mt : 0 ≤ 1 - t := by nlinarith
    have h1nt : 0 ≤ 1 + (n : ℝ) * t := by nlinarith
    have hcore : (1 + (n : ℝ) * t) * (1 - t) ^ n ≤ 1 := by
      cases n with
      | zero => simp
      | succ k =>
        have ht_ge : -1 ≤ t := by
          rcases le_or_gt 0 t with ht0 | htneg
          · linarith
          · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            nlinarith
        have hbern : 1 + ((k + 1 : ℕ) : ℝ) * t ≤ (1 + t) ^ (k + 1) :=
          one_add_mul_le_pow_self ht_ge (k + 1)
        have hpow_nonneg : 0 ≤ (1 - t) ^ (k + 1) := pow_nonneg h1mt _
        have hprod : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
        calc (1 + ((k + 1 : ℕ) : ℝ) * t) * (1 - t) ^ (k + 1)
            ≤ (1 + t) ^ (k + 1) * (1 - t) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hbern hpow_nonneg
          _ = ((1 + t) * (1 - t)) ^ (k + 1) := (mul_pow _ _ _).symm
          _ = (1 - t ^ 2) ^ (k + 1) := by rw [hprod]
          _ ≤ 1 := pow_le_one_of_mem (by nlinarith) (by nlinarith) (k + 1)
    have hfact : x * y ^ n = A ^ (n + 1) * ((1 + (n : ℝ) * t) * (1 - t) ^ n) := by
      rw [hx_eq, hy_eq, mul_pow, pow_succ]
      ring
    rw [hfact]
    have hApow : 0 ≤ A ^ (n + 1) := pow_nonneg (le_of_lt hApos) _
    nlinarith

theorem prod_le_mean_pow : ∀ (u : ℕ), 1 ≤ u → ∀ (f : Fin u → ℝ), (∀ j, 0 ≤ f j) →
    ∏ j : Fin u, f j ≤ ((∑ j : Fin u, f j) / (u : ℝ)) ^ u := by
  intro u
  induction u with
  | zero => intro hu; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ f _
      simp
    | succ k =>
      intro _ f hf
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      set S : ℝ := ∑ j : Fin (k + 1), f j.succ
      have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hf j.succ)
      have hih := ih (Nat.succ_pos k) (fun j => f j.succ) (fun j => hf j.succ)
      have hmul : f 0 * ∏ j : Fin (k + 1), f j.succ ≤
          f 0 * (S / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hih (hf 0)
      have ham := mul_pow_le_arith_pow (hf 0)
        (div_nonneg hS0 (Nat.cast_nonneg (k + 1))) (k + 1)
      have hmean : (f 0 + ((k + 1 : ℕ) : ℝ) * (S / ((k + 1 : ℕ) : ℝ))) /
          (((k + 1 : ℕ) : ℝ) + 1) = (f 0 + S) / ((k + 2 : ℕ) : ℝ) := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [mul_div_cancel₀ _ hkpos]
        push_cast
        ring
      rw [hmean] at ham
      exact le_trans hmul ham

/-- Manuscript's capacity upper bound `F_u(s) ≤ (1 + s / u)^u`. -/
theorem capacity_cast_le_pow {u : ℕ} (hu : 1 ≤ u) (s : ℕ) :
    (BatchCapacity.capacity u s : ℝ) ≤ (1 + (s : ℝ) / (u : ℝ)) ^ u := by
  rcases BatchCapacity.exists_attaining_batches u s with ⟨k, hsum, hprod⟩
  have hprodR : (BatchCapacity.capacity u s : ℝ) = ∏ j : Fin u, ((k j : ℝ) + 1) := by
    rw [← hprod]; push_cast; rfl
  rw [hprodR]
  have ham := prod_le_mean_pow u hu (fun j => (k j : ℝ) + 1) (fun j => by positivity)
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hsumR : (∑ j : Fin u, (k j : ℝ)) ≤ (s : ℝ) := by exact_mod_cast hsum
  have hmean : (∑ j : Fin u, ((k j : ℝ) + 1)) / (u : ℝ) ≤ 1 + (s : ℝ) / (u : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, add_div, div_self (ne_of_gt hu_pos)]
    have : (∑ j : Fin u, (k j : ℝ)) / (u : ℝ) ≤ (s : ℝ) / (u : ℝ) :=
      div_le_div_of_nonneg_right hsumR (le_of_lt hu_pos)
    linarith
  have hnonneg : 0 ≤ (∑ j : Fin u, ((k j : ℝ) + 1)) / (u : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun j _ => by positivity)) (le_of_lt hu_pos)
  exact le_trans ham (pow_le_pow_left₀ hnonneg hmean u)

lemma rpow_inv_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hn0, Real.rpow_one]

lemma pow_rpow_inv {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ (1 / (n : ℝ)) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hn0, Real.rpow_one]

lemma capacity_rpow_lower_bound {u : ℕ} (hu : 1 ≤ u) (s : ℕ) {B : ℝ} (hB : 0 < B) :
    (u : ℝ) * ((BatchCapacity.capacity u s : ℝ) / B ^ u) ^ (1 / (u : ℝ)) - (u : ℝ) / B ≤
      (s : ℝ) / B := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hcap := capacity_cast_le_pow hu s
  have hdiv : (BatchCapacity.capacity u s : ℝ) / B ^ u ≤ ((1 + (s : ℝ) / (u : ℝ)) / B) ^ u := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hcap (pow_nonneg (le_of_lt hB) u)
  have hbase0 : 0 ≤ (1 + (s : ℝ) / (u : ℝ)) / B := by positivity
  have hrp := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))
  rw [pow_rpow_inv hbase0 hu] at hrp
  have hmul : (u : ℝ) * ((BatchCapacity.capacity u s : ℝ) / B ^ u) ^ (1 / (u : ℝ)) ≤
      (u : ℝ) * ((1 + (s : ℝ) / (u : ℝ)) / B) :=
    mul_le_mul_of_nonneg_left hrp (le_of_lt hu_pos)
  have hsimp : (u : ℝ) * ((1 + (s : ℝ) / (u : ℝ)) / B) = (u : ℝ) / B + (s : ℝ) / B := by
    field_simp [ne_of_gt hu_pos, ne_of_gt hB]
  linarith

lemma rpow_add_le_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (ne_of_gt hθ0)]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow (ne_of_gt hθ0)]
  set S := a + b
  have hS : 0 < S := by linarith
  have haS_pos : 0 < a / S := div_pos ha_pos hS
  have hbS_pos : 0 < b / S := div_pos hb_pos hS
  have haS_le : a / S ≤ 1 := (div_le_one hS).mpr (by linarith)
  have hbS_le : b / S ≤ 1 := (div_le_one hS).mpr (by linarith)
  have h1 : a / S ≤ (a / S) ^ θ := by
    have := Real.rpow_le_rpow_of_exponent_ge haS_pos haS_le hθ1
    simpa [Real.rpow_one] using this
  have h2 : b / S ≤ (b / S) ^ θ := by
    have := Real.rpow_le_rpow_of_exponent_ge hbS_pos hbS_le hθ1
    simpa [Real.rpow_one] using this
  rw [Real.div_rpow (le_of_lt ha_pos) (le_of_lt hS)] at h1
  rw [Real.div_rpow (le_of_lt hb_pos) (le_of_lt hS)] at h2
  have hsum : (1 : ℝ) ≤ (a ^ θ + b ^ θ) / S ^ θ := by
    have h1eq : a / S + b / S = 1 := by dsimp only [S]; field_simp [ne_of_gt hS]
    rw [add_div]
    linarith
  have hSpow : 0 < S ^ θ := Real.rpow_pos_of_pos hS θ
  have := mul_le_mul_of_nonneg_right hsum (le_of_lt hSpow)
  rwa [one_mul, div_mul_cancel₀ _ (ne_of_gt hSpow)] at this

private lemma sub_pow_eq_mul_sum (a b : ℝ) : ∀ n : ℕ,
    b ^ n - a ^ n = (b - a) * ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k + 1 - i) =
          a * ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have hexp : k + 1 - i = (k - i) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have h1 : k + 1 - 1 = k := by omega
      simp only [h1] at ih
      have h0 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [h0, Nat.sub_self, pow_zero, mul_one, hsplit, mul_add, ← mul_assoc,
        mul_comm (b - a) a, mul_assoc, ← ih, pow_succ b (k + 1), pow_succ a (k + 1)]
      ring

/-- Algebraic monotonicity of `t + (r - 1) * (1 / (2 t))^(1 / (r - 1))` on `[2^(-1/r), ∞)`. -/
theorem baseObj_mono_on_Ici {r : ℕ} (hr : 2 ≤ r) {t₁ t₂ : ℝ}
    (ht₁ : (1 / 2 : ℝ) ^ (1 / (r : ℝ)) ≤ t₁) (hle : t₁ ≤ t₂) :
    t₁ + ((r - 1 : ℕ) : ℝ) * (1 / (2 * t₁)) ^ (1 / ((r - 1 : ℕ) : ℝ)) ≤
    t₂ + ((r - 1 : ℕ) : ℝ) * (1 / (2 * t₂)) ^ (1 / ((r - 1 : ℕ) : ℝ)) := by
  set n : ℕ := r - 1
  have hn1 : 1 ≤ n := by omega
  have hnr : n + 1 = r := by omega
  have ht₀_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀_pos ht₁
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos hle
  set b : ℝ := (1 / (2 * t₁)) ^ (1 / (n : ℝ))
  set a : ℝ := (1 / (2 * t₂)) ^ (1 / (n : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hab : a ≤ b := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hb_pow : b ^ n = 1 / (2 * t₁) := rpow_inv_pow (by positivity) hn1
  have ha_pow : a ^ n = 1 / (2 * t₂) := rpow_inv_pow (by positivity) hn1
  have ht₁_eq : t₁ = 1 / (2 * b ^ n) := by
    rw [hb_pow]; field_simp [ne_of_gt ht₁_pos]
  have ht₂_eq : t₂ = 1 / (2 * a ^ n) := by
    rw [ha_pow]; field_simp [ne_of_gt ht₂_pos]
  have h2br : 2 * b ^ r ≤ 1 := by
    have ht₁_r : (1 / 2 : ℝ) ≤ t₁ ^ r := by
      have h1 := pow_le_pow_left₀ (le_of_lt ht₀_pos) ht₁ r
      rwa [rpow_inv_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ r)] at h1
    have hpow_le : (2 * b ^ r) ^ n ≤ 1 := by
      have h1 : (2 * b ^ r) ^ n = 2 ^ n * (b ^ n) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r n, pow_mul]
      rw [h1, hb_pow, one_div_pow, mul_pow, ← hnr, pow_succ 2 n]
      have h2t : 2 ^ n * (2 ^ n * 2 * t₁ ^ (n + 1))⁻¹ = 1 / (2 * t₁ ^ (n + 1)) := by
        field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n), ne_of_gt ht₁_pos]
      rw [one_div, h2t, hnr, div_le_one (by positivity)]
      linarith
    by_contra hgt
    have := one_lt_pow_of_one_lt (lt_of_not_ge hgt) hn1
    linarith
  have hterm : ∀ k ∈ Finset.range n, 2 * a ^ n * b ^ n ≤ b ^ k * a ^ (n - 1 - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have ha_le : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ (le_of_lt ha_pos) hab (k + 1)
    have hprod_le : a ^ (k + 1) * b ^ (n - k) ≤ 1 / 2 := by
      calc a ^ (k + 1) * b ^ (n - k)
          ≤ b ^ (k + 1) * b ^ (n - k) :=
            mul_le_mul_of_nonneg_right ha_le (pow_nonneg (le_of_lt hb_pos) _)
        _ = b ^ ((k + 1) + (n - k)) := (pow_add b _ _).symm
        _ = b ^ r := by congr 1; omega
        _ ≤ 1 / 2 := by linarith
    have hid : a ^ n * b ^ n = (a ^ (k + 1) * b ^ (n - k)) * (b ^ k * a ^ (n - 1 - k)) := by
      have ha_exp : a ^ (k + 1) * a ^ (n - 1 - k) = a ^ n := by
        rw [← pow_add]; congr 1; omega
      have hb_exp : b ^ (n - k) * b ^ k = b ^ n := by
        rw [← pow_add]; congr 1; omega
      calc a ^ n * b ^ n
          = (a ^ (k + 1) * a ^ (n - 1 - k)) * (b ^ (n - k) * b ^ k) := by rw [ha_exp, hb_exp]
        _ = (a ^ (k + 1) * b ^ (n - k)) * (b ^ k * a ^ (n - 1 - k)) := by ring
    rw [mul_assoc, hid]
    have hpos : 0 ≤ b ^ k * a ^ (n - 1 - k) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hprod_le hpos
    linarith
  have hsum_ge : (n : ℝ) * (2 * a ^ n * b ^ n) ≤
      ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) := by
    calc (n : ℝ) * (2 * a ^ n * b ^ n)
        = ∑ _k ∈ Finset.range n, (2 * a ^ n * b ^ n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) := Finset.sum_le_sum hterm
  have hdiff_ge : (b - a) * ((n : ℝ) * (2 * a ^ n * b ^ n)) ≤ b ^ n - a ^ n := by
    rw [sub_pow_eq_mul_sum a b n]
    exact mul_le_mul_of_nonneg_left hsum_ge (by linarith)
  have hden : 0 < 2 * a ^ n * b ^ n := by positivity
  have hdiv : (n : ℝ) * (b - a) ≤ t₂ - t₁ := by
    rw [ht₂_eq, ht₁_eq]
    have hsub : 1 / (2 * a ^ n) - 1 / (2 * b ^ n) = (b ^ n - a ^ n) / (2 * a ^ n * b ^ n) := by
      field_simp [ne_of_gt (pow_pos ha_pos n), ne_of_gt (pow_pos hb_pos n)]
    rw [hsub, le_div_iff₀ hden]
    linarith
  linarith

/-! ## Section 2: Elementary `rpow` Tolerance and Eventual Growth Helpers -/

lemma eventually_rpow_inv_gt {r : ℕ} (hr : 1 ≤ r) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M < (N : ℝ) ^ (1 / (r : ℝ)) := by
  rw [Filter.eventually_atTop]
  set K : ℝ := max 0 M + 1
  have hK0 : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊ ^ r + 1, fun N hN => ?_⟩
  have hK_le : K ^ r < (N : ℝ) := by
    have hc : K ^ r ≤ ((⌈K⌉₊ : ℝ) ^ r) := pow_le_pow_left₀ hK0 (Nat.le_ceil K) r
    have hNR : ((⌈K⌉₊ ^ r : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at hNR
    linarith
  have hrp : K < (N : ℝ) ^ (1 / (r : ℝ)) := by
    have h := Real.rpow_lt_rpow (pow_nonneg hK0 r) hK_le (by positivity : (0 : ℝ) < 1 / (r : ℝ))
    rwa [pow_rpow_inv hK0 hr] at h
  have hMK : M < K := by
    have : M ≤ max 0 M := le_max_right 0 M
    linarith
  linarith

lemma rpow_upper_eps {u : ℕ} (hu : 1 ≤ u) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 0 ≤ y → y ≤ X + δ →
      y ^ (1 / (u : ℝ)) < X ^ (1 / (u : ℝ)) + ε := by
  set a : ℝ := X ^ (1 / (u : ℝ)) + ε / 2
  have ha : a = X ^ (1 / (u : ℝ)) + ε / 2 := rfl
  have ha_gt : X ^ (1 / (u : ℝ)) < a := by rw [ha]; linarith
  have hXrp_pos : 0 < X ^ (1 / (u : ℝ)) := Real.rpow_pos_of_pos hX _
  have hpow_gt : X < a ^ u := by
    have h := pow_lt_pow_left₀ ha_gt (le_of_lt hXrp_pos) (by omega : u ≠ 0)
    rwa [rpow_inv_pow (le_of_lt hX) hu] at h
  refine ⟨a ^ u - X, by linarith, fun y hy0 hy_le => ?_⟩
  have hya : y ≤ a ^ u := by linarith
  have hrp := Real.rpow_le_rpow hy0 hya (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))
  rw [pow_rpow_inv (by linarith) hu] at hrp
  rw [ha] at hrp
  linarith

lemma rpow_lower_eps {r : ℕ} (hr : 1 ≤ r) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, X - δ ≤ y →
      X ^ (1 / (r : ℝ)) - ε < y ^ (1 / (r : ℝ)) := by
  set a : ℝ := max 0 (X ^ (1 / (r : ℝ)) - ε / 2)
  have hXrp_pos : 0 < X ^ (1 / (r : ℝ)) := Real.rpow_pos_of_pos hX _
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha_lt : a < X ^ (1 / (r : ℝ)) := max_lt hXrp_pos (by linarith)
  have hpow_lt : a ^ r < X := by
    have h := pow_lt_pow_left₀ ha_lt ha0 (by omega : r ≠ 0)
    rwa [rpow_inv_pow (le_of_lt hX) hr] at h
  refine ⟨X - a ^ r, by linarith, fun y hy => ?_⟩
  have hay : a ^ r ≤ y := by linarith
  have hrp := Real.rpow_le_rpow (pow_nonneg ha0 r) hay (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
  rw [pow_rpow_inv ha0 hr] at hrp
  have ha_ge : X ^ (1 / (r : ℝ)) - ε / 2 ≤ a := le_max_right _ _
  linarith

/-! ## Section 3: Uniform `O(B)` Bound, Eventual Lower Bounds, and Grid-Choice Upper Bound -/

private lemma inv_diff_bound {M_bound t s δt δX : ℝ}
    (hM : 0 < M_bound) (ht : 0 < t) (hs_pos : t / 2 < s) (hs_diff : t - s < δt)
    (hδt : 0 < δt) (hδt_X : δt ≤ t ^ 2 * δX / (4 * M_bound)) (hδX : 0 < δX) :
    M_bound / s - M_bound / t ≤ δX / 2 := by
  have hs0 : 0 < s := by linarith only [hs_pos, ht]
  have heq : M_bound / s - M_bound / t = M_bound * (t - s) / (s * t) := by
    field_simp [ne_of_gt hs0, ne_of_gt ht]
  rw [heq]
  have hnum : M_bound * (t - s) ≤ M_bound * δt :=
    mul_le_mul_of_nonneg_left (le_of_lt hs_diff) (le_of_lt hM)
  have hden_ge : t ^ 2 / 2 ≤ s * t := by
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hs_pos) (le_of_lt ht)
    have hsq : t / 2 * t = t ^ 2 / 2 := by ring
    linarith only [hmul, hsq]
  have h1 : M_bound * (t - s) / (s * t) ≤ M_bound * δt / (t ^ 2 / 2) := by
    rcases le_or_gt (t - s) 0 with hle0 | hgt0
    · have hnum0 : M_bound * (t - s) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hle0 (le_of_lt hM)
        rwa [mul_zero] at this
      have hdiv0 : M_bound * (t - s) / (s * t) ≤ 0 :=
        (div_le_iff₀ (mul_pos hs0 ht)).mpr (by rw [zero_mul]; exact hnum0)
      exact le_trans hdiv0 (by positivity)
    · calc M_bound * (t - s) / (s * t)
          ≤ M_bound * δt / (s * t) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ M_bound * δt / (t ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  have h2 : M_bound * δt / (t ^ 2 / 2) ≤ δX / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hδt_X (le_of_lt hM)
    have hsimp : M_bound * (t ^ 2 * δX / (4 * M_bound)) = δX / 2 * (t ^ 2 / 2) := by
      field_simp [ne_of_gt hM]; ring
    rwa [hsimp] at hmul
  exact le_trans h1 h2

/-- Unified upper bound from any sequence of first-batch sizes `b N` with `b N / B → t > 0`
and eventually bounded fractional-part gap `max({b N * α N}, 1 - {b N * α N}) ≤ M_bound`. -/
theorem eventually_upper_from_grid_choice {r : ℕ} (hr : 2 ≤ r) {α : ℕ → ℝ}
    {α_min t M_bound ε : ℝ} (hαmin : 0 < α_min) (ht : 0 < t) (hM : 0 < M_bound) (hε : 0 < ε)
    (hα_ev : ∀ᶠ N in atTop, α_min ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N))
    {b : ℕ → ℕ}
    (hb_lim : Tendsto (fun N : ℕ => (b N : ℝ) / (N : ℝ) ^ (1 / (r : ℝ))) atTop (nhds t))
    (hfrac : ∀ᶠ N in atTop,
      max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) ≤ M_bound) :
    ∀ᶠ N in atTop,
      (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) <
        t + ((r - 1 : ℕ) : ℝ) * (M_bound / t) ^ (1 / ((r - 1 : ℕ) : ℝ)) + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hur : u + 1 = r := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hX_pos : 0 < M_bound / t := div_pos hM ht
  rcases rpow_upper_eps hu hX_pos (show 0 < ε / (2 *
    (u : ℝ)) by positivity) with ⟨δX, hδX, hδX_spec⟩
  set δt : ℝ := min (min (t / 2) (ε / 2)) (t ^ 2 * δX / (4 * M_bound))
  have hδt : 0 < δt := by positivity
  have hb_close : ∀ᶠ N in atTop, |(b N : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) - t| < δt := by
    have := (Metric.tendsto_atTop.mp hb_lim) δt hδt
    rw [Filter.eventually_atTop]
    rcases this with ⟨N₀, hN₀⟩
    exact ⟨N₀, fun N hN => by simpa [Real.dist_eq] using hN₀ N hN⟩
  set M_B : ℝ := max (max 2 (2 / t))
    (max ((2 * t + 1) / 1) (max (8 / (t * α_min)) (max (20 / α_min) (8 / δX))))
  have hB_big : ∀ᶠ N : ℕ in atTop, M_B < (N : ℝ) ^ (1 / (r : ℝ)) :=
    eventually_rpow_inv_gt (by omega) M_B
  have hN_big : ∀ᶠ N : ℕ in atTop, 2 ≤ N := Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩
  filter_upwards [hα_ev, hb_close, hfrac, hB_big, hN_big] with N ⟨hαlo, hαhi, hαirr⟩ hbc hfr hB hN2
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_gt2 : 2 < B := by
    have : 2 ≤ M_B := le_trans (le_max_left 2 _) (le_max_left _ _)
    linarith
  have hB_pos : 0 < B := by linarith
  have hBr : B ^ r = (N : ℝ) := rpow_inv_pow (Nat.cast_nonneg N) (by omega)
  have hBu : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hur, hBr]
  have hBu_ge_B : B ≤ B ^ u := by
    have hu1 : u = (u - 1) + 1 := by omega
    have h1 : 1 ≤ B ^ (u - 1) := one_le_pow₀ (by linarith)
    rw [hu1, pow_succ']
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hB_pos)
    linarith
  have hbt_abs := abs_lt.mp hbc
  have hδt_t2 : δt ≤ t / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδt_eps : δt ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδt_X : δt ≤ t ^ 2 * δX / (4 * M_bound) := min_le_right _ _
  have hb_lo : (t / 2) * B < (b N : ℝ) := by
    have : t / 2 < (b N : ℝ) / B := by linarith
    rwa [lt_div_iff₀ hB_pos] at this
  have hb_hi : (b N : ℝ) < (2 * t) * B := by
    have : (b N : ℝ) / B < 2 * t := by linarith
    rwa [div_lt_iff₀ hB_pos] at this
  have hb1 : 1 ≤ b N := by
    have hB_t : 2 / t < B := by
      have : 2 / t ≤ M_B := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have h1lt : (1 : ℝ) < (b N : ℝ) := by
      have : 1 < (t / 2) * B := by
        have := mul_lt_mul_of_pos_left hB_t (by positivity : (0 : ℝ) < t / 2)
        have hcalc : (t / 2) * (2 / t) = 1 := by field_simp [ne_of_gt ht]
        linarith
      linarith
    exact Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ (b N : ℝ) by push_cast; linarith)
  have hbN : b N < N := by
    have hB_2t : 2 * t + 1 < B := by
      have : (2 * t + 1) / 1 ≤ M_B := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hltR : (b N : ℝ) < (N : ℝ) := by
      have hmul : (2 * t) * B < B ^ u * B := mul_lt_mul_of_pos_right (by linarith) hB_pos
      rw [mul_comm (B ^ u) B, hBu] at hmul; linarith
    exact Nat.cast_lt.mp hltR
  have hNb_le : (N : ℝ) / (b N : ℝ) ≤ (2 / t) * B ^ u := by
    have hbposR : (0 : ℝ) < (b N : ℝ) := Nat.cast_pos.mpr hb1
    rw [div_le_iff₀ hbposR, ← hBu]
    have hcalc : (2 / t) * B ^ u * ((t / 2) * B) = B * B ^ u := by field_simp [ne_of_gt ht]
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left (le_of_lt hb_lo) (by positivity)
  have hB_α : 8 / (t * α_min) < B := by
    have : 8 / (t * α_min) ≤ M_B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hB_20 : 20 / α_min < B := by
    have : 20 / α_min ≤ M_B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith
  have hB_δX : 8 / δX < B := by
    have : 8 / δX ≤ M_B :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith
  have hN_α_gap : (N : ℝ) / (b N : ℝ) + 5 ≤ (N : ℝ) * α_min := by
    have h1 : (2 / t) * B ^ u ≤ (N : ℝ) * α_min / 2 := by
      rw [← hBu]
      have hmul : 8 < B * (t * α_min) := by
        have := mul_lt_mul_of_pos_right hB_α (by positivity : (0 : ℝ) < t * α_min)
        rwa [div_mul_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < t * α_min))] at this
      have h2t : 2 / t ≤ B * α_min / 2 := by
        rw [div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 2)]
        have heq : B * α_min * t = B * (t * α_min) := by ring
        linarith
      have hmulBu := mul_le_mul_of_nonneg_right h2t (pow_nonneg (le_of_lt hB_pos) u)
      have hring : B * α_min / 2 * B ^ u = B * B ^ u * α_min / 2 := by ring
      rwa [hring] at hmulBu
    have h2 : (5 : ℝ) ≤ (N : ℝ) * α_min / 2 := by
      have hmul : 20 < B * α_min := by
        have := mul_lt_mul_of_pos_right hB_20 hαmin
        rwa [div_mul_cancel₀ _ (ne_of_gt hαmin)] at this
      have hBN : B ≤ (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ B ^ u) (le_of_lt hB_pos)
        linarith
      have hmulN := mul_le_mul_of_nonneg_right hBN (le_of_lt hαmin)
      linarith
    linarith
  have hfl_ge : (N : ℝ) * α_min - 1 < (⌊(N : ℝ) * α N⌋₊ : ℝ) := by
    have h1 : (N : ℝ) * α N < (⌊(N : ℝ) * α N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (N : ℝ) * α_min ≤ (N : ℝ) * α N :=
      mul_le_mul_of_nonneg_left hαlo (Nat.cast_nonneg N)
    linarith
  have hcov : (N + b N - 1) / b N ≤ ⌊(N : ℝ) * α N⌋₊ := by
    have hdiv_le : (((N + b N - 1) / b N : ℕ) : ℝ) ≤ (N : ℝ) / (b N : ℝ) + 1 := by
      have hdm : b N * ((N + b N - 1) / b N) ≤ N + b N - 1 := by
        have := Nat.div_add_mod (N + b N - 1) (b N); omega
      rw [mul_comm] at hdm
      have hdmR : (((N + b N - 1) / b N : ℕ) : ℝ) * (b N : ℝ) ≤ (N : ℝ) + (b N : ℝ) := by
        exact_mod_cast le_trans hdm (by omega : N + b N - 1 ≤ N + b N)
      have hbposR : (0 : ℝ) < (b N : ℝ) := Nat.cast_pos.mpr hb1
      have h1 : (((N + b N - 1) / b N : ℕ) : ℝ) ≤ ((N : ℝ) + (b N : ℝ)) / (b N : ℝ) :=
        (le_div_iff₀ hbposR).mpr hdmR
      rwa [add_div, div_self (ne_of_gt hbposR)] at h1
    exact Nat.cast_le.mp (by linarith : (((N + b N - 1) / b N : ℕ) : ℝ) ≤ (⌊(N : ℝ) * α N⌋₊ : ℝ))
  have hgap : gridGapNat N (b N) (α N) ≤ ⌊(N : ℝ) * α N⌋₊ + 1 := by
    have hθ_le1 : max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) ≤ 1 := by
      have h0 : 0 ≤ Int.fract ((b N : ℝ) * α N) := Int.fract_nonneg _
      have h1 : Int.fract ((b N : ℝ) * α N) < 1 := Int.fract_lt_one _
      exact max_le (le_of_lt h1) (by linarith)
    have hg_le : (gridGapNat N (b N) (α N) : ℝ) ≤ (N : ℝ) / (b N : ℝ) + 4 := by
      have h1 := gridGapNat_cast_le N (b N) (α N); unfold gridGapReal at h1
      have hmul := mul_le_mul_of_nonneg_left hθ_le1 (by positivity : 0 ≤ (N : ℝ) / (b N : ℝ))
      linarith
    exact Nat.cast_le.mp (show (gridGapNat N (b N) (α N) : ℝ) ≤ ((⌊(N : ℝ) * α N⌋₊ + 1 : ℕ) : ℝ) by
      push_cast; linarith)
  have hupper := rotationCost_le_grid_rpow hN2 hu hb1 hbN (lt_of_lt_of_le hαmin hαlo) hαhi hαirr
    hcov hgap
  rw [hur] at hupper
  have hdiv_B : (rotationCost r N (α N) : ℝ) / B ≤
      (b N : ℝ) / B + (u : ℝ) * ((gridGapReal N (b N) (α N)) / B ^ u) ^ (1 / (u : ℝ)) := by
    have hB_pow : (B ^ u) ^ (1 / (u : ℝ)) = B := pow_rpow_inv (le_of_lt hB_pos) hu
    have hg0 : 0 ≤ gridGapReal N (b N) (α N) := by
      have h1 := gridGapNat_cast_le N (b N) (α N)
      have h0 : (0 : ℝ) ≤ (gridGapNat N (b N) (α N) : ℝ) := Nat.cast_nonneg _
      linarith
    rw [Real.div_rpow hg0 (pow_nonneg (le_of_lt hB_pos) u), hB_pow]
    have hdiv := div_le_div_of_nonneg_right hupper (le_of_lt hB_pos)
    rwa [add_div, mul_div_assoc] at hdiv
  have hG_bound : gridGapReal N (b N) (α N) / B ^ u ≤ M_bound / t + δX := by
    unfold gridGapReal
    have hbposR : (0 : ℝ) < (b N : ℝ) := Nat.cast_pos.mpr hb1
    have hterm1 : ((N : ℝ) / (b N : ℝ)) *
        max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) / B ^ u ≤
        M_bound / ((b N : ℝ) / B) := by
      have h1 : ((N : ℝ) / (b N : ℝ)) *
          max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) / B ^ u =
          max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) / ((b N : ℝ) / B) :=
            by
        rw [← hBu]
        field_simp [ne_of_gt hbposR, ne_of_gt hB_pos, ne_of_gt (pow_pos hB_pos u)]
      rw [h1]
      exact div_le_div_of_nonneg_right hfr (by positivity)
    have hdiff_t : M_bound / ((b N : ℝ) / B) - M_bound / t ≤ δX / 2 :=
      inv_diff_bound hM ht (by linarith only [hbt_abs.1, hδt_t2]) (by linarith only [hbt_abs.1])
        hδt hδt_X hδX
    have h4 : 4 / B ^ u ≤ δX / 2 := by
      have hmul : 8 < B * δX := by
        have := mul_lt_mul_of_pos_right hB_δX hδX
        rwa [div_mul_cancel₀ _ (ne_of_gt hδX)] at this
      rw [div_le_iff₀ (pow_pos hB_pos u)]
      have hB_mul : B * δX ≤ B ^ u * δX :=
        mul_le_mul_of_nonneg_right hBu_ge_B (le_of_lt hδX)
      have hcomm : δX / 2 * B ^ u = B ^ u * δX / 2 := by ring
      linarith only [hmul, hB_mul, hcomm]
    rw [add_div]
    linarith only [hterm1, hdiff_t, h4]
  have hg_div0 : 0 ≤ gridGapReal N (b N) (α N) / B ^ u := by
    have h1 := gridGapNat_cast_le N (b N) (α N)
    have h0 : (0 : ℝ) ≤ (gridGapNat N (b N) (α N) : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (by linarith) (pow_nonneg (le_of_lt hB_pos) u)
  have hrp_lt := hδX_spec (gridGapReal N (b N) (α N) / B ^ u) hg_div0 hG_bound
  have hub : (u : ℝ) * ((gridGapReal N (b N) (α N)) / B ^ u) ^ (1 / (u : ℝ)) <
      (u : ℝ) * (M_bound / t) ^ (1 / (u : ℝ)) + ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hrp_lt hu_pos
    have hsimp : (u : ℝ) * ((M_bound / t) ^ (1 / (u : ℝ)) + ε / (2 * (u : ℝ))) =
        (u : ℝ) * (M_bound / t) ^ (1 / (u : ℝ)) + ε / 2 := by
      rw [mul_add]
      congr 1
      field_simp [ne_of_gt hu_pos]
    linarith
  linarith only [hdiv_B, hbt_abs.2, hδt_eps, hub]

/-- Uniform `O(B)` upper bound and eventual optimal first-batch bounds (Eqs. (6) and (7))
for any sequence `α N` bounded away from `0` in `(0, 1/2)`. -/
theorem eventually_optimal_bounds {r : ℕ} (hr : 2 ≤ r) {α : ℕ → ℝ}
    {α_min : ℝ} (hαmin : 0 < α_min) (p : ℕ) {q : ℕ} (hq : 0 < q)
    (hα_ev : ∀ᶠ N in atTop, α_min ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N)) :
    ∀ᶠ N in atTop,
      ∃ (hα : Irrational (α N)) (b : ℕ),
        1 ≤ b ∧ b ≤ rotationCost r N (α N) ∧
        let u := r - 1
        let s := rotationCost r N (α N) - b
        let h := BatchCapacity.capacity u s
        (rotationCost r N (α N) : ℝ) ≤ ((r : ℝ) + 1) * (N : ℝ) ^ (1 / (r : ℝ)) ∧
        N ≤ 2 * b * h ∧
        N * ((q + 1) / 2) ≤ b * (q * h + maxApproxError N (α N) hα p q) := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hur : u + 1 = r := by omega
  let b_triv : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (1 / (r : ℝ))⌋₊
  have hb_lim : Tendsto (fun N : ℕ => (b_triv N : ℝ) / (N : ℝ) ^ (1 / (r : ℝ))) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Filter.eventually_atTop.mp (eventually_rpow_inv_gt (by omega : 1 ≤
      r) (max 1 (1 / ε))) with
      ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    set B := (N : ℝ) ^ (1 / (r : ℝ))
    have hB : max 1 (1 / ε) < B := hN₀ N hN
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hB))
    have hfl_le : (b_triv N : ℝ) ≤ B := Nat.floor_le (le_of_lt hB_pos)
    have hfl_gt : B - 1 < (b_triv N : ℝ) := by linarith [Nat.lt_floor_add_one B]
    rw [Real.dist_eq, abs_lt]
    have h1B : 1 / B < ε := by
      have : 1 / ε < B := lt_of_le_of_lt (le_max_right _ _) hB
      rw [div_lt_iff₀ hB_pos]
      have := mul_lt_mul_of_pos_left this hε
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    constructor
    · have : 1 - 1 / B < (b_triv N : ℝ) / B := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hB_pos]
        linarith
      linarith
    · have : (b_triv N : ℝ) / B ≤ 1 := (div_le_one hB_pos).mpr hfl_le
      linarith
  have hfrac_triv : ∀ᶠ N in atTop,
      max (Int.fract ((b_triv N : ℝ) * α N)) (1 - Int.fract ((b_triv N : ℝ) * α N)) ≤ 1 := by
    refine Filter.Eventually.of_forall (fun N => ?_)
    have h0 : 0 ≤ Int.fract ((b_triv N : ℝ) * α N) := by
      change 0 ≤ (b_triv N : ℝ) * α N - (⌊(b_triv N : ℝ) * α N⌋ : ℝ)
      linarith [Int.floor_le ((b_triv N : ℝ) * α N)]
    have h1 : Int.fract ((b_triv N : ℝ) * α N) < 1 := by
      change (b_triv N : ℝ) * α N - (⌊(b_triv N : ℝ) * α N⌋ : ℝ) < 1
      linarith [Int.lt_floor_add_one ((b_triv N : ℝ) * α N)]
    exact max_le (le_of_lt h1) (by linarith)
  have hOB := eventually_upper_from_grid_choice hr hαmin (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hα_ev hb_lim hfrac_triv
  set C : ℝ := (r : ℝ) + 1
  set M_B : ℝ := max 1 (max (2 * (1 + C) ^ u / α_min) (max (2 / α_min) ((q : ℝ) * (1 + C) ^ u)))
  have hB_big := eventually_rpow_inv_gt (by omega : 1 ≤ r) M_B
  have hN2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩
  filter_upwards [hα_ev, hOB, hB_big, hN2] with N ⟨hαlo, hαhi, hαirr⟩ hOBN hB hN2
  set B : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_gt1 : 1 < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hB_pos : 0 < B := by linarith
  have hD_le : (rotationCost r N (α N) : ℝ) ≤ C * B := by
    have hsimp : (1 : ℝ) + (u : ℝ) * ((1 : ℝ) / 1) ^ (1 / (u : ℝ)) + 1 = C := by
      simp only [div_one, Real.one_rpow, mul_one, C, u]
      have : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hur
      linarith
    rw [hsimp] at hOBN
    exact le_of_lt ((div_lt_iff₀ hB_pos).mp hOBN)
  have hopt := rotationCost_optimal_bounds hN2 (lt_of_lt_of_le hαmin hαlo) hαhi hαirr u
  rw [hur] at hopt
  rcases hopt with ⟨b, hb1, hbd, hbasic, hproj⟩
  set s := rotationCost r N (α N) - b
  set h := BatchCapacity.capacity u s
  have hBr : B ^ r = (N : ℝ) := rpow_inv_pow (Nat.cast_nonneg N) (by omega)
  have hBu : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hur, hBr]
  have hh_le : (h : ℝ) ≤ (1 + C) ^ u * B ^ u := by
    have hcap := capacity_cast_le_pow hu s
    have hs_le : (s : ℝ) ≤ C * B := by
      have : (s : ℝ) ≤ (rotationCost r N (α N) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      linarith
    have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hbase : 1 + (s : ℝ) / (u : ℝ) ≤ (1 + C) * B := by
      have : (s : ℝ) / (u : ℝ) ≤ (s : ℝ) := div_le_self (Nat.cast_nonneg s) hu_ge1
      nlinarith
    calc (h : ℝ) ≤ (1 + (s : ℝ) / (u : ℝ)) ^ u := hcap
      _ ≤ ((1 + C) * B) ^ u := pow_le_pow_left₀ (by positivity) hbase u
      _ = (1 + C) ^ u * B ^ u := mul_pow _ _ _
  have hh_fl : h ≤ ⌊(N : ℝ) * α N⌋₊ := by
    have hB1 : 2 * (1 + C) ^ u / α_min < B :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hB
    have hB2 : 2 / α_min < B :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        hB
    have h1 : (1 + C) ^ u * B ^ u ≤ (N : ℝ) * α_min / 2 := by
      rw [← hBu]
      have hmul : 2 * (1 + C) ^ u < B * α_min := by
        have := mul_lt_mul_of_pos_right hB1 hαmin
        rwa [div_mul_cancel₀ _ (ne_of_gt hαmin)] at this
      nlinarith [pow_pos hB_pos u]
    have h2 : (1 : ℝ) ≤ (N : ℝ) * α_min / 2 := by
      have hmul : 2 < B * α_min := by
        have := mul_lt_mul_of_pos_right hB2 hαmin
        rwa [div_mul_cancel₀ _ (ne_of_gt hαmin)] at this
      have hBN : B ≤ (N : ℝ) := by
        have : 1 ≤ B ^ u := one_le_pow₀ (by linarith)
        nlinarith
      nlinarith
    have hfl : (N : ℝ) * α_min - 1 < (⌊(N : ℝ) * α N⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) * α N)
      have hmono : (N : ℝ) * α_min ≤ (N : ℝ) * α N :=
        mul_le_mul_of_nonneg_left hαlo (Nat.cast_nonneg N)
      linarith
    have hR : (h : ℝ) ≤ (⌊(N : ℝ) * α N⌋₊ : ℝ) := by linarith
    exact Nat.cast_le.mp hR
  have hqh : q * h ≤ N := by
    have hBq : (q : ℝ) * (1 + C) ^ u < B :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        hB
    have hR : ((q * h : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      rw [← hBu]
      have : (q : ℝ) * ((1 + C) ^ u * B ^ u) ≤ B * B ^ u := by
        have hpos := pow_pos hB_pos u
        nlinarith
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    exact Nat.cast_le.mp hR
  exact ⟨hαirr, b, hb1, hbd, hD_le, hbasic hh_fl, hproj p q hq hh_fl hqh⟩


end RotationLimits

end

end Papers.circle_search
