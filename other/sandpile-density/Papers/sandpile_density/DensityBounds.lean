module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortDensity

/-!
# Strict improvements to the edge and capacity bounds

For an opening probability strictly between zero and one, all three
attachment factors are positive. Counting exits multiplies each factor
by a number greater than one. The detour estimate for the mean degree
also gives a strict upper bound in terms of the opening probability.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileIntegration

open Sandpile.Density

/-- The exit factor is greater than one for every set with at least two sites. -/
theorem one_lt_exit_factor (d : ℕ) {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : 1 < g d n p := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hn0 := zero_lt_one.trans hn1
  have ha : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one hn0).mpr hn1)
  have ha1 : 1 - 1 / (n : ℝ) < 1 := sub_lt_self _ (one_div_pos.mpr hn0)
  have hq := sub_pos.mpr hp1
  have hb : (1 - p) ^ (2 * d) ≤ 1 := pow_le_one₀ hq.le (sub_le_self 1 hp.le)
  have hlt := (mul_le_of_le_one_right ha.le hb).trans_lt ha1
  exact (one_lt_inv₀ (sub_pos.mpr hlt)).mpr
    (sub_lt_self _ (mul_pos ha (pow_pos hq _)))

/-- The square, square with a leaf, and ladder all have positive weight. -/
theorem attachment_factors_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < A d p ∧ 0 < B d p ∧ 0 < C d p := by
  have hq := sub_pos.mpr hp1
  have hchoose : 0 < (d.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have hd1 : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hd0 := zero_lt_one.trans hd1
  have hd' := sub_pos.mpr hd1
  have hleaf : 0 < 2 * d - 2 := by omega
  unfold A B C
  exact ⟨by positivity, by positivity, by positivity⟩

/-- The sharp bounds imply strict separation even after dropping the
exit factors from all three corrections. -/
theorem strict_density_gains {d : ℕ} (hd : 2 ≤ d) {p m L : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hlo : lower d p m ≤ L) (hhi : L ≤ upper d p m) :
    0 < A d p ∧ 0 < B d p ∧ 0 < C d p ∧ m < L ∧ L < 2 * m - 1 ∧
    m + B d p + C d p < L ∧ L < 2 * m - 1 - A d p - C d p := by
  obtain ⟨hA, hB, hC⟩ := attachment_factors_pos hd hp hp1
  have h4 := one_lt_exit_factor d (by decide : 2 ≤ 4) hp hp1
  have h8 := one_lt_exit_factor d (by decide : 2 ≤ 8) hp hp1
  have ha : 1 < min 2 (1 - p)⁻¹ :=
    lt_min (by norm_num) ((one_lt_inv₀ (sub_pos.mpr hp1)).mpr (sub_lt_self _ hp))
  have hs : 1 < alpha d p := h4.trans_le (le_max_left _ _)
  have hl : 1 < max (g d 8 p) (4 * (1 + 2 / (1 - p)) * beta d p) :=
    h8.trans_le (le_max_left _ _)
  have hu : 1 < max (min 2 (1 - p)⁻¹ * g d 8 p) (4 * (2 + 1 / (1 - p)) * beta d p) :=
    (h8.trans (lt_mul_of_one_lt_left (zero_lt_one.trans h8) ha)).trans_le (le_max_left _ _)
  unfold lower at hlo
  unfold upper at hhi
  have hlow : m + B d p + C d p < L := by
    linarith only [hlo, lt_mul_of_one_lt_left hB hs, lt_mul_of_one_lt_left hC hl]
  have hhigh : L < 2 * m - 1 - A d p - C d p := by
    linarith only [hhi, lt_mul_of_one_lt_left hA hs, lt_mul_of_one_lt_left hC hu]
  exact ⟨hA, hB, hC, by linarith only [hlow, hB, hC], by linarith only [hhigh, hA, hC],
    hlow, hhigh⟩

/-- The probability that all detours fail is strictly below one. This
makes the elementary upper endpoint strict as well. -/
theorem strict_density_endpoint {d : ℕ} (hd : 2 ≤ d) {p m : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hm : m ≤ (d : ℝ) * p + (d : ℝ) * (1 - p) *
      ((1 - p ^ 3) ^ (2 * d - 2) * (1 - p ^ 9)) /
      (1 + (2 * (d : ℝ) - 1) * ((1 - p ^ 3) ^ (2 * d - 2) * (1 - p ^ 9)))) :
    2 * m - 1 < (2 * (d : ℝ) - 1) * p := by
  let s := (1 - p ^ 3) ^ (2 * d - 2) * (1 - p ^ 9)
  have h (n : ℕ) : 0 ≤ 1 - p ^ n := sub_nonneg.mpr (pow_le_one₀ hp.le hp1.le)
  have hs0 : 0 ≤ s := mul_nonneg (pow_nonneg (h 3) _) (h 9)
  have hs1 : s < 1 :=
    (mul_le_of_le_one_left (h 9) (pow_le_one₀ (n := 2 * d - 2) (h 3)
      (sub_le_self 1 (pow_nonneg hp.le 3)))).trans_lt (sub_lt_self _ (pow_pos hp 9))
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 1 + (2 * (d : ℝ) - 1) * s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith only [hd']) hs0)
  have hc : (d : ℝ) * (1 - p) * s / (1 + (2 * (d : ℝ) - 1) * s) < (1 - p) / 2 := by
    rw [div_lt_iff₀ hden]
    linarith only [mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hs1)]
  have hm' : m < (d : ℝ) * p + (1 - p) / 2 := hm.trans_lt (add_lt_add_right hc _)
  linarith only [hm']

end SandpileIntegration

end

end Papers.sandpile_density
