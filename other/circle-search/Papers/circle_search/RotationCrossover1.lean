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
# RotationCrossover1

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Filter
open CircleMultiRound
open RotationSearch

namespace RotationCrossover

/-! ## Crossover Objective Definition -/

/-- Effective gap factor `g_c(t) = max(1 / (2 * t), A / t - c)` where `A = ⌈q/2⌉ / q`. -/
noncomputable def crossoverG (q : ℕ) (c t : ℝ) : ℝ :=
  max (1 / (2 * t)) ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) / t - c)

/-- Crossover objective `t + (r - 1) * g_c(t)^(1 / (r - 1))` from Equation `(cross)`. -/
noncomputable def crossoverObj (r q : ℕ) (c t : ℝ) : ℝ :=
  t + ((r - 1 : ℕ) : ℝ) * (crossoverG q c t) ^ (1 / ((r - 1 : ℕ) : ℝ))

/-! ## Elementary Power, Division, Floor & Congruence Helpers -/

lemma rpow_inv_nat_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hn0, Real.rpow_one]

lemma rpow_inv_nat_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < x ^ (1 / (n : ℝ)) := by
  have hnn : 0 ≤ x ^ (1 / (n : ℝ)) := Real.rpow_nonneg (le_of_lt hx) _
  by_contra hle
  have h0 : x ^ (1 / (n : ℝ)) = 0 := le_antisymm (not_lt.mp hle) hnn
  have hpow := rpow_inv_nat_pow hn (le_of_lt hx)
  rw [h0, zero_pow (by omega)] at hpow
  linarith

lemma rpow_inv_nat_mono {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ (1 / (n : ℝ)) ≤ y ^ (1 / (n : ℝ)) := by
  have hy : 0 ≤ y := le_trans hx hxy
  apply le_of_pow_le_pow_nn hn (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  rw [rpow_inv_nat_pow hn hx, rpow_inv_nat_pow hn hy]
  exact hxy

lemma rpow_inv_nat_mul {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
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

lemma le_pow_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : ∀ {u : ℕ}, 1 ≤ u → x ≤ x ^ u
  | 0, hu => by omega
  | 1, _ => by simp
  | u + 2, _ => by
      have ih := le_pow_self_of_one_le hx (u := u + 1) (by omega)
      rw [pow_succ]
      calc
        x = 1 * x := (one_mul x).symm
        _ ≤ x ^ (u + 1) * x := mul_le_mul_of_nonneg_right (le_trans hx ih) (by linarith)

lemma pow_le_self_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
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

lemma self_le_rpow_inv_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ x ^ (1 / (n : ℝ)) := by
  apply le_of_pow_le_pow_nn hn hx0 (Real.rpow_nonneg hx0 _)
  rw [rpow_inv_nat_pow hn hx0]
  exact pow_le_self_of_mem_Icc hx0 hx1 hn

lemma one_le_nat_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Nat.floor x := by
  by_contra hlt
  have h0 : Nat.floor x = 0 := by omega
  have hfl := Nat.lt_floor_add_one x
  rw [h0] at hfl
  simp at hfl
  linarith

lemma rpow_ge_of_nat_ge {r : ℕ} (hr : 1 ≤ r) (B_min : ℝ) {N : ℕ}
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

lemma div_lt_of_lt_mul_right {a b c : ℝ} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have hmul : b * (a / b) < b * c := by
    have h1 : b * (a / b) = a := by field_simp [ne_of_gt hb]
    have h2 : b * c = c * b := by ring
    linarith
  exact lt_of_mul_lt_mul_left hmul (le_of_lt hb)

lemma lt_div_of_mul_lt_right {a b c : ℝ} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  have hmul : b * c < b * (a / b) := by
    have h1 : b * (a / b) = a := by field_simp [ne_of_gt hb]
    have h2 : b * c = c * b := by ring
    linarith
  exact lt_of_mul_lt_mul_left hmul (le_of_lt hb)

lemma lt_mul_of_div_lt_right {a b c : ℝ} (hb : 0 < b) (h : a / b < c) : a < c * b := by
  have hmul := mul_lt_mul_of_pos_left h hb
  have h1 : b * (a / b) = a := by field_simp [ne_of_gt hb]
  have h2 : b * c = c * b := by ring
  linarith

lemma exists_cong_in_window {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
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

lemma eventually_slope_dist_lt {r p q : ℕ} {c : ℝ} {α : ℕ → ℝ}
    (hlim : Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      |(N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)| - c| < ξ := by
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim ξ hξ with ⟨N₁, hN₁⟩
  refine ⟨N₁, fun N hN => ?_⟩
  have hd := hN₁ N hN
  rw [Real.dist_eq] at hd
  exact hd

/-! ## Analysis of the Crossover Objective & Existence of a Minimizer -/

lemma odd_A_sub_half {q : ℕ} (hq_odd : Odd q) :
    (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - 1 / 2 = 1 / (2 * (q : ℝ)) := by
  rcases hq_odd with ⟨k, hq_eq⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hm_eq : (q + 1) / 2 = k + 1 := by omega
  have h2m : 2 * (((q + 1) / 2 : ℕ) : ℝ) - (q : ℝ) = 1 := by
    have hnat : 2 * ((q + 1) / 2) = q + 1 := by omega
    have hR : 2 * (((q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have h2q0 : 2 * (q : ℝ) ≠ 0 := by linarith
  have hmul : (2 * (q : ℝ)) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - 1 / 2) =
      (2 * (q : ℝ)) * (1 / (2 * (q : ℝ))) := by
    have hl : (2 * (q : ℝ)) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - 1 / 2) =
        2 * (((q + 1) / 2 : ℕ) : ℝ) - (q : ℝ) := by
      field_simp [ne_of_gt hq_pos]
    have hr : (2 * (q : ℝ)) * (1 / (2 * (q : ℝ))) = 1 := by
      field_simp [ne_of_gt hq_pos, h2q0]
    linarith
  exact mul_left_cancel₀ h2q0 hmul

lemma crossoverG_eq_of_tc_le {q : ℕ} (hq_odd : Odd q) {c t : ℝ}
    (ht : 0 < t) (htc : t * c ≤ 1 / (2 * (q : ℝ))) :
    crossoverG q c t = (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) / t - c := by
  unfold crossoverG
  apply max_eq_right
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    rcases hq_odd with ⟨k, hq_eq⟩
    exact_mod_cast (show 0 < q by omega)
  have hsub := odd_A_sub_half hq_odd
  have hdiff : ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) / t - c) - 1 / (2 * t) =
      (1 / (2 * (q : ℝ)) - t * c) / t := by
    have h2t0 : 2 * t ≠ 0 := by linarith
    have h2q0 : 2 * (q : ℝ) ≠ 0 := by linarith
    have hl : t * (((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) / t - c) - 1 / (2 * t)) =
        ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - 1 / 2) - t * c := by
      field_simp [ne_of_gt ht, h2t0]; ring
    have hr : t * ((1 / (2 * (q : ℝ)) - t * c) / t) = 1 / (2 * (q : ℝ)) - t * c := by
      field_simp [ne_of_gt ht]
    exact mul_left_cancel₀ (ne_of_gt ht) (by rw [hl, hr, hsub])
  have hnn : 0 ≤ (1 / (2 * (q : ℝ)) - t * c) / t := div_nonneg (by linarith) (le_of_lt ht)
  linarith

lemma crossoverG_eq_of_tc_ge {q : ℕ} (hq_odd : Odd q) {c t : ℝ}
    (ht : 0 < t) (htc : 1 / (2 * (q : ℝ)) ≤ t * c) :
    crossoverG q c t = 1 / (2 * t) := by
  unfold crossoverG
  apply max_eq_left
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    rcases hq_odd with ⟨k, hq_eq⟩
    exact_mod_cast (show 0 < q by omega)
  have hsub := odd_A_sub_half hq_odd
  have hdiff : 1 / (2 * t) - ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) / t - c) =
      (t * c - 1 / (2 * (q : ℝ))) / t := by
    have h2t0 : 2 * t ≠ 0 := by linarith
    have hl : t * (1 / (2 * t) - ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) / t - c)) =
        t * c - ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ) - 1 / 2) := by
      field_simp [ne_of_gt ht, h2t0]; ring
    have hr : t * ((t * c - 1 / (2 * (q : ℝ))) / t) = t * c - 1 / (2 * (q : ℝ)) := by
      field_simp [ne_of_gt ht]
    exact mul_left_cancel₀ (ne_of_gt ht) (by rw [hl, hr, hsub])
  have hnn : 0 ≤ (t * c - 1 / (2 * (q : ℝ))) / t := div_nonneg (by linarith) (le_of_lt ht)
  linarith

/-- Pure algebraic Bernoulli proof that `t ↦ t + (r - 1) * (1 / (2 * t))^(1 / (r - 1))`
    is nondecreasing on `[2^(-1/r), ∞)`. -/
lemma half_obj_mono_ge {r : ℕ} (hr : 2 ≤ r) {T t : ℝ}
    (hT0 : (1 / 2 : ℝ) ^ (1 / (r : ℝ)) ≤ T) (hTt : T ≤ t) :
    let u : ℕ := r - 1
    T + (u : ℝ) * (1 / (2 * T)) ^ (1 / (u : ℝ)) ≤
      t + (u : ℝ) * (1 / (2 * t)) ^ (1 / (u : ℝ)) := by
  intro u
  have hu : 1 ≤ u := by dsimp only [u]; omega
  have hru : u + 1 = r := by dsimp only [u]; omega
  have ht₀_pos : 0 < (1 / 2 : ℝ) ^ (1 / (r : ℝ)) := rpow_inv_nat_pos (by omega) (by norm_num)
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀_pos hT0
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos hTt
  set y : ℝ := (1 / (2 * T)) ^ (1 / (u : ℝ))
  set z : ℝ := (1 / (2 * t)) ^ (1 / (u : ℝ))
  have hy_pos : 0 < y := rpow_inv_nat_pos hu (div_pos (by norm_num) (by linarith))
  have hz_pos : 0 < z := rpow_inv_nat_pos hu (div_pos (by norm_num) (by linarith))
  have hy_pow : y ^ u = 1 / (2 * T) := rpow_inv_nat_pow hu (div_nonneg (by norm_num) (by linarith))
  have hz_pow : z ^ u = 1 / (2 * t) := rpow_inv_nat_pow hu (div_nonneg (by norm_num) (by linarith))
  have h2T0 : 2 * T ≠ 0 := by linarith
  have h2t0 : 2 * t ≠ 0 := by linarith
  have h2Ty : 2 * T * y ^ u = 1 := by
    rw [hy_pow]; field_simp [ne_of_gt hT_pos, h2T0]
  have h2tz : 2 * t * z ^ u = 1 := by
    rw [hz_pow]; field_simp [ne_of_gt ht_pos, h2t0]
  have hz_le_y : z ≤ y := by
    apply le_of_pow_le_pow_nn hu (le_of_lt hz_pos) (le_of_lt hy_pos)
    rw [hz_pow, hy_pow]
    have hmul : (2 * T * (2 * t)) * (1 / (2 * t)) ≤ (2 * T * (2 * t)) * (1 / (2 * T)) := by
      have hl : (2 * T * (2 * t)) * (1 / (2 * t)) = 2 * T := by
        field_simp [ne_of_gt ht_pos, h2t0]
      have hr' : (2 * T * (2 * t)) * (1 / (2 * T)) = 2 * t := by
        field_simp [ne_of_gt hT_pos, h2T0]
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos (by linarith) (by linarith))
  have hy_le_T : y ≤ T := by
    apply le_of_pow_le_pow_nn hu (le_of_lt hy_pos) (le_of_lt hT_pos)
    rw [hy_pow]
    have hpow := pow_le_pow_nn (le_of_lt ht₀_pos) hT0 r
    rw [rpow_inv_nat_pow (by omega) (by norm_num), ← hru, pow_succ'] at hpow
    have hmul : (2 * T) * (1 / (2 * T)) ≤ (2 * T) * T ^ u := by
      have hl : (2 * T) * (1 / (2 * T)) = 1 := by field_simp [ne_of_gt hT_pos, h2T0]
      have hr' : (2 * T) * T ^ u = 2 * (T * T ^ u) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  have hbern_step : (u : ℝ) * z ^ u * (y - z) ≤ z * (y ^ u - z ^ u) := by
    set w : ℝ := (y - z) / z
    have hw_nn : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hz_pos)
    have hbern := bernoulli_ineq (by linarith : -1 ≤ w) u
    have h1w : 1 + w = y / z := by
      dsimp only [w]; field_simp [ne_of_gt hz_pos]; ring
    rw [h1w, div_pow] at hbern
    have hzu_pos : 0 < z ^ u := pow_pos hz_pos u
    have hmul := mul_le_mul_of_nonneg_left hbern (le_of_lt (mul_pos hz_pos hzu_pos))
    have hl : (z * z ^ u) * (1 + (u : ℝ) * w) = z * z ^ u + (u : ℝ) * z ^ u * (y - z) := by
      dsimp only [w]; field_simp [ne_of_gt hz_pos]
    have hr' : (z * z ^ u) * (y ^ u / z ^ u) = z * y ^ u := by
      field_simp [ne_of_gt hzu_pos]
    have hdist : z * (y ^ u - z ^ u) = z * y ^ u - z * z ^ u := by ring
    linarith
  have hyu_pos : 0 < y ^ u := pow_pos hy_pos u
  have hzu_pos : 0 < z ^ u := pow_pos hz_pos u
  have h2zy_le1 : 2 * z * y ^ u ≤ 1 := by
    have hzT : z ≤ T := le_trans hz_le_y hy_le_T
    calc
      2 * z * y ^ u = (2 * y ^ u) * z := by ring
      _ ≤ (2 * y ^ u) * T := mul_le_mul_of_nonneg_left hzT (by linarith)
      _ = 2 * T * y ^ u := by ring
      _ = 1 := h2Ty
  have hyu_sub_zu_nn : 0 ≤ y ^ u - z ^ u := by
    have := pow_le_pow_nn (le_of_lt hz_pos) hz_le_y u
    linarith
  have hmul_le : (2 * y ^ u * z ^ u) * ((u : ℝ) * (y - z)) ≤ (2 * y ^ u * z ^ u) * (t - T) := by
    have hident_r : (2 * y ^ u * z ^ u) * (t - T) = y ^ u - z ^ u := by
      calc
        (2 * y ^ u * z ^ u) * (t - T)
            = y ^ u * (2 * t * z ^ u) - z ^ u * (2 * T * y ^ u) := by ring
        _ = y ^ u * 1 - z ^ u * 1 := by rw [h2tz, h2Ty]
        _ = y ^ u - z ^ u := by ring
    calc
      (2 * y ^ u * z ^ u) * ((u : ℝ) * (y - z))
          = (2 * y ^ u) * ((u : ℝ) * z ^ u * (y - z)) := by ring
      _ ≤ (2 * y ^ u) * (z * (y ^ u - z ^ u)) :=
          mul_le_mul_of_nonneg_left hbern_step (by linarith)
      _ = (2 * z * y ^ u) * (y ^ u - z ^ u) := by ring
      _ ≤ 1 * (y ^ u - z ^ u) := mul_le_mul_of_nonneg_right h2zy_le1 hyu_sub_zu_nn
      _ = y ^ u - z ^ u := one_mul _
      _ = (2 * y ^ u * z ^ u) * (t - T) := hident_r.symm
  have hstep : (u : ℝ) * (y - z) ≤ t - T :=
    le_of_mul_le_mul_left hmul_le (mul_pos (by linarith) hzu_pos)
  have hdist : (u : ℝ) * (y - z) = (u : ℝ) * y - (u : ℝ) * z := by ring
  linarith

/-- Existence of a global minimizer `t_star > 0` of `crossoverObj r q c` satisfying
    `t_star * c ≤ 1 / (2 * q)`. -/
theorem exists_crossover_minimizer {r q : ℕ} (hr : 2 ≤ r) (hq3 : 3 ≤ q) (hq_odd : Odd q)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_le : c ≤ 1 / (2 * (q : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ)))) :
    ∃ t_star : ℝ, 0 < t_star ∧ t_star * c ≤ 1 / (2 * (q : ℝ)) ∧
      ∀ t : ℝ, 0 < t → crossoverObj r q c t_star ≤ crossoverObj r q c t := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set A : ℝ := (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)
  have hA_pos : 0 < A := by
    have hm_pos : (0 : ℝ) < (((q + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (q + 1) / 2 by omega)
    exact div_pos hm_pos hq_pos
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · -- Case `c = 0`: global minimizer is `t_star = A^(1/r)` by `am_gm_step_real`.
    set t_star : ℝ := A ^ (1 / (r : ℝ))
    have ht_star_pos : 0 < t_star := rpow_inv_nat_pos (by omega) hA_pos
    have ht_star_pow : t_star ^ r = A := rpow_inv_nat_pow (by omega) (le_of_lt hA_pos)
    refine ⟨t_star, ht_star_pos, by rw [mul_zero]; exact div_nonneg (by norm_num) (by linarith), ?_⟩
    intro t ht
    have hgt_star : crossoverG q 0 t_star = A / t_star := by
      rw [crossoverG_eq_of_tc_le hq_odd ht_star_pos
        (by rw [mul_zero]; exact div_nonneg (by norm_num) (by linarith)), sub_zero]
    have hgt : crossoverG q 0 t = A / t := by
      rw [crossoverG_eq_of_tc_le hq_odd ht
        (by rw [mul_zero]; exact div_nonneg (by norm_num) (by linarith)), sub_zero]
    have hstar_val : crossoverObj r q 0 t_star = (r : ℝ) * t_star := by
      unfold crossoverObj
      rw [hgt_star]
      have hroot : (A / t_star) ^ (1 / (u : ℝ)) = t_star := by
        have hpow_eq : ((A / t_star) ^ (1 / (u : ℝ))) ^ u = t_star ^ u := by
          rw [rpow_inv_nat_pow hu (div_nonneg (le_of_lt hA_pos) (le_of_lt ht_star_pos))]
          have hmul : t_star * (A / t_star) = t_star * t_star ^ u := by
            have hl : t_star * (A / t_star) = A := by field_simp [ne_of_gt ht_star_pos]
            rw [hl, ← pow_succ', hru, ht_star_pow]
          exact mul_left_cancel₀ (ne_of_gt ht_star_pos) hmul
        exact le_antisymm
          (le_of_pow_le_pow_nn hu (Real.rpow_nonneg (div_nonneg (le_of_lt hA_pos) (le_of_lt
            ht_star_pos)) _)
            (le_of_lt ht_star_pos) (le_of_eq hpow_eq))
          (le_of_pow_le_pow_nn hu (le_of_lt ht_star_pos)
            (Real.rpow_nonneg (div_nonneg (le_of_lt hA_pos) (le_of_lt ht_star_pos)) _)
            (le_of_eq hpow_eq.symm))
      change t_star + (u : ℝ) * (A / t_star) ^ (1 / (u : ℝ)) = (r : ℝ) * t_star
      rw [hroot]
      have huR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hru
      calc
        t_star + (u : ℝ) * t_star = ((u : ℝ) + 1) * t_star := by ring
        _ = (r : ℝ) * t_star := by rw [huR]
    rw [hstar_val]
    unfold crossoverObj
    rw [hgt]
    change (r : ℝ) * t_star ≤ t + (u : ℝ) * (A / t) ^ (1 / (u : ℝ))
    set S : ℝ := (u : ℝ) * (A / t) ^ (1 / (u : ℝ))
    have hS_nn : 0 ≤ S :=
      mul_nonneg (Nat.cast_nonneg u) (Real.rpow_nonneg (div_nonneg (le_of_lt hA_pos) (le_of_lt ht))
        _)
    have hamgm := am_gm_step_real hu hS_nn (le_of_lt ht)
    have hSu : S ^ u * t = (u : ℝ) ^ u * A := by
      dsimp only [S]
      rw [mul_pow, rpow_inv_nat_pow hu (div_nonneg (le_of_lt hA_pos) (le_of_lt ht))]
      field_simp [ne_of_gt ht]
    have hu_pow_pos : (0 : ℝ) < (u : ℝ) ^ u :=
      pow_pos (by exact_mod_cast (show 0 < u by omega)) u
    have hpow_le : ((r : ℝ) * t_star) ^ r ≤ (t + S) ^ r := by
      have hmul : (u : ℝ) ^ u * ((r : ℝ) * t_star) ^ r ≤ (u : ℝ) ^ u * (t + S) ^ r := by
        rw [mul_pow, ht_star_pow, ← hru]
        have h1 : (u : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (u + 1) * A =
            ((u + 1 : ℕ) : ℝ) ^ (u + 1) * S ^ u * t := by
          calc
            (u : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (u + 1) * A
                = ((u + 1 : ℕ) : ℝ) ^ (u + 1) * ((u : ℝ) ^ u * A) := by ring
            _ = ((u + 1 : ℕ) : ℝ) ^ (u + 1) * (S ^ u * t) := by rw [← hSu]
            _ = ((u + 1 : ℕ) : ℝ) ^ (u + 1) * S ^ u * t := by ring
        have h2 : (u : ℝ) ^ u * (((u + 1 : ℕ) : ℝ) ^ (u + 1) * A) =
            (u : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (u + 1) * A := by ring
        have h3 : (S + t) ^ (u + 1) = (t + S) ^ (u + 1) := by ring
        rw [h2, h1, ← h3]
        exact hamgm
      exact le_of_mul_le_mul_left hmul hu_pow_pos
    exact le_of_pow_le_pow_nn (by omega : 1 ≤ r)
      (mul_nonneg (Nat.cast_nonneg r) (le_of_lt ht_star_pos))
      (by linarith) hpow_le
  · -- Case `0 < c ≤ 1 / (2 * q * t₀)`: minimize on compact `[t_lo, T]` with `T = 1 / (2 * q * c)`.
    set t₀ : ℝ := (1 / 2 : ℝ) ^ (1 / (r : ℝ))
    have ht₀_pos : 0 < t₀ := rpow_inv_nat_pos (by omega) (by norm_num)
    set T : ℝ := 1 / (2 * (q : ℝ) * c)
    have h2qc_pos : 0 < 2 * (q : ℝ) * c := mul_pos (by linarith) hc_pos
    have hT_pos : 0 < T := div_pos (by norm_num) h2qc_pos
    have hTc : T * c = 1 / (2 * (q : ℝ)) := by
      dsimp only [T]
      have h2q0 : 2 * (q : ℝ) ≠ 0 := by linarith
      field_simp [ne_of_gt hq_pos, ne_of_gt hc_pos, h2q0, ne_of_gt h2qc_pos]
    have ht₀_le_T : t₀ ≤ T := by
      have h2qt₀_pos : 0 < 2 * (q : ℝ) * t₀ := mul_pos (by linarith) ht₀_pos
      have h1 : (2 * (q : ℝ) * c) * t₀ ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hc_le (le_of_lt h2qt₀_pos)
        have heq : (2 * (q : ℝ) * t₀) * (1 / (2 * (q : ℝ) * t₀)) = 1 := by
          field_simp [ne_of_gt h2qt₀_pos]
        have hcomm : (2 * (q : ℝ) * t₀) * c = (2 * (q : ℝ) * c) * t₀ := by ring
        linarith
      have hmul : (2 * (q : ℝ) * c) * t₀ ≤ (2 * (q : ℝ) * c) * T := by
        have heq : (2 * (q : ℝ) * c) * T = 1 := by
          dsimp only [T]; field_simp [ne_of_gt h2qc_pos]
        linarith
      exact le_of_mul_le_mul_left hmul h2qc_pos
    -- Construct lower cutoff `t_lo ∈ (0, T)` so every `t ∈ (0, t_lo]` exceeds `crossoverObj r q c
    -- T`.
    set M_T : ℝ := crossoverObj r q c T
    have hMT_nn : 0 ≤ M_T := by
      dsimp only [M_T, crossoverObj]
      have hg_nn : 0 ≤ crossoverG q c T :=
        le_trans (div_nonneg (by norm_num) (by linarith)) (le_max_left _ _)
      exact add_nonneg (le_of_lt hT_pos)
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hg_nn _))
    set t_lo : ℝ := min (T / 2) (1 / (2 * (M_T + 1) ^ u))
    have ht_lo_pos : 0 < t_lo :=
      lt_min (by linarith) (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (by linarith) u)))
    have ht_lo_lt_T : t_lo < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hcont : ContinuousOn (crossoverObj r q c) (Set.Icc t_lo T) := by
      have hcont_g : ContinuousOn (crossoverG q c) (Set.Icc t_lo T) := by
        unfold crossoverG
        apply ContinuousOn.sup
        · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            (fun t ht => ne_of_gt (by have := (Set.mem_Icc.mp ht).1; linarith))
        · exact (continuousOn_const.div continuousOn_id
            (fun t ht => ne_of_gt (lt_of_lt_of_le ht_lo_pos (Set.mem_Icc.mp ht).1))).sub
            continuousOn_const
      unfold crossoverObj
      refine continuousOn_id.add (continuousOn_const.mul ?_)
      exact hcont_g.rpow_const (fun _ _ => Or.inr (div_nonneg (by norm_num) (Nat.cast_nonneg _)))
    rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt ht_lo_lt_T)) hcont with
      ⟨t_star, ht_star_mem, ht_star_min⟩
    have ht_star_pos : 0 < t_star := lt_of_lt_of_le ht_lo_pos (Set.mem_Icc.mp ht_star_mem).1
    have ht_star_le_T : t_star ≤ T := (Set.mem_Icc.mp ht_star_mem).2
    have ht_star_c : t_star * c ≤ 1 / (2 * (q : ℝ)) := by
      rw [← hTc]
      exact mul_le_mul_of_nonneg_right ht_star_le_T (le_of_lt hc_pos)
    have hstar_le_T : crossoverObj r q c t_star ≤ M_T :=
      ht_star_min ⟨le_of_lt ht_lo_lt_T, le_refl T⟩
    refine ⟨t_star, ht_star_pos, ht_star_c, ?_⟩
    intro t ht
    by_cases hlt_lo : t < t_lo
    · -- For `0 < t < t_lo`, `g_c(t) ≥ 1 / (2 * t) ≥ (M_T + 1)^u`, so `crossoverObj t > M_T`.
      have hgt_ge : (M_T + 1) ^ u ≤ crossoverG q c t := by
        have ht_le_cut : t ≤ 1 / (2 * (M_T + 1) ^ u) :=
          le_trans (le_of_lt hlt_lo) (min_le_right _ _)
        have hMT1_pow : 0 < (M_T + 1) ^ u := pow_pos (by linarith) u
        have h1 : 2 * t * (M_T + 1) ^ u ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_left ht_le_cut (show 0 ≤ 2 * (M_T + 1) ^ u by linarith)
          have h2MT0 : 2 * (M_T + 1) ^ u ≠ 0 := by linarith
          have heq : (2 * (M_T + 1) ^ u) * (1 / (2 * (M_T + 1) ^ u)) = 1 := by
            field_simp [h2MT0]
          have hcomm : (2 * (M_T + 1) ^ u) * t = 2 * t * (M_T + 1) ^ u := by ring
          linarith
        have h2 : (M_T + 1) ^ u ≤ 1 / (2 * t) := by
          have hmul : (2 * t) * (M_T + 1) ^ u ≤ (2 * t) * (1 / (2 * t)) := by
            have h2t0 : 2 * t ≠ 0 := by linarith
            have heq : (2 * t) * (1 / (2 * t)) = 1 := by field_simp [ne_of_gt ht, h2t0]
            linarith
          exact le_of_mul_le_mul_left hmul (by linarith)
        exact le_trans h2 (le_max_left _ _)
      have hroot_ge : M_T + 1 ≤ (crossoverG q c t) ^ (1 / (u : ℝ)) := by
        apply le_of_pow_le_pow_nn hu (by linarith)
          (Real.rpow_nonneg (le_trans (pow_nonneg (by linarith) u) hgt_ge) _)
        rw [rpow_inv_nat_pow hu (le_trans (pow_nonneg (by linarith) u) hgt_ge)]
        exact hgt_ge
      have hobj_ge : M_T + 1 ≤ crossoverObj r q c t := by
        unfold crossoverObj
        change M_T + 1 ≤ t + (u : ℝ) * (crossoverG q c t) ^ (1 / (u : ℝ))
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        have hmul : 1 * (M_T + 1) ≤ (u : ℝ) * (crossoverG q c t) ^ (1 / (u : ℝ)) := by
          calc
            1 * (M_T + 1) ≤ 1 * (crossoverG q c t) ^ (1 / (u : ℝ)) :=
              mul_le_mul_of_nonneg_left hroot_ge (by norm_num)
            _ ≤ (u : ℝ) * (crossoverG q c t) ^ (1 / (u : ℝ)) :=
              mul_le_mul_of_nonneg_right hu1 (by linarith)
        linarith
      linarith
    · by_cases hle_T : t ≤ T
      · exact ht_star_min ⟨not_lt.mp hlt_lo, hle_T⟩
      · -- For `T < t`, `crossoverG q c t = 1 / (2 * t)` and `half_obj_mono_ge` applies.
        have hT_le_t : T ≤ t := le_of_lt (not_le.mp hle_T)
        have hTc_le_tc : 1 / (2 * (q : ℝ)) ≤ t * c := by
          rw [← hTc]
          exact mul_le_mul_of_nonneg_right hT_le_t (le_of_lt hc_pos)
        have hMT_eq : M_T = T + (u : ℝ) * (1 / (2 * T)) ^ (1 / (u : ℝ)) := by
          dsimp only [M_T]
          unfold crossoverObj
          rw [crossoverG_eq_of_tc_ge hq_odd hT_pos (le_of_eq hTc.symm)]
        have hobj_eq : crossoverObj r q c t = t + (u : ℝ) * (1 / (2 * t)) ^ (1 / (u : ℝ)) := by
          unfold crossoverObj
          rw [crossoverG_eq_of_tc_ge hq_odd ht hTc_le_tc]
        have hmono : M_T ≤ crossoverObj r q c t := by
          rw [hMT_eq, hobj_eq]
          exact half_obj_mono_ge hr ht₀_le_T hT_le_t
        exact le_trans hstar_le_T hmono

end RotationCrossover

end

end Papers.circle_search
