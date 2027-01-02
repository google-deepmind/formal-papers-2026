/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.InformativeSchurLimit
import Mathlib.Tactic

/-! # A bound on the overlap product near the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- If the squared signal at criticality is d, the product of the informative
overlaps at squared signal r is at most (r-d)/(r(1-d)). In particular its
right limit at a positive critical signal below one is zero. -/
theorem oracleOverlapProduct_le_critical {g k d r x y : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hr : 0 < r) (hr₁ : r < 1)
    (hcrit : g*k = d^2) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k r x y) :
    x*y ≤ (r-d)/(r*(1-d)) := by
  let z := x*y
  have hz : 0 < z := mul_pos hx.1 hy.1
  have hzx : z ≤ x := mul_le_of_le_one_right hx.1.le hy.2.le
  have hzy : z ≤ y := mul_le_of_le_one_left hy.1.le hx.2.le
  have hz₁ := hzx.trans_lt hx.2
  have hΔ : 0 < 1-r*z := sub_pos.mpr ((mul_lt_of_lt_one_left hz hr₁).trans hz₁)
  have ex : g*x*(1-r*z) = r*y*(1-x) :=
    (div_eq_div_iff (sub_pos.mpr hx.2).ne' hΔ.ne').mp (by simpa only [z,mul_assoc] using he.1)
  have ey : k*y*(1-r*z) = r*x*(1-y) :=
    (div_eq_div_iff (sub_pos.mpr hy.2).ne' hΔ.ne').mp (by simpa only [z,mul_assoc] using he.2)
  have hid : (d*(1-r*z))^2 = r^2*((1-x)*(1-y)) := by
    apply mul_right_cancel₀ (mul_ne_zero hx.1.ne' hy.1.ne')
    calc
      _ = g*x*(1-r*z)*(k*y*(1-r*z)) := by rw [mul_pow, ← hcrit]; ring
      _ = _ := by rw [ex,ey]; ring
  have hab : (1-x)*(1-y) ≤ (1-z)^2 := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left hzx 1) (sub_le_sub_left hzy 1)
      (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hz₁.le)
  have hsq : (d*(1-r*z))^2 ≤ (r*(1-z))^2 := by
    rw [hid, mul_pow]
    exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
  have hle := (sq_le_sq₀ (mul_nonneg hd.le hΔ.le)
    (mul_nonneg hr.le (sub_nonneg.mpr hz₁.le))).mp hsq
  change z ≤ _
  apply (le_div_iff₀ (mul_pos hr (sub_pos.mpr hd₁))).2
  linarith only [hle]

end Papers.arxiv_2612_50207
