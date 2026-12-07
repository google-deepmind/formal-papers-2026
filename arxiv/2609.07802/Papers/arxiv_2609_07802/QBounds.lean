/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Curvature

/-!
# Bounds on `q_d` (3.13)

* `qd_eq_phi`: `q_d = (d+1)^{3/2} φ(1/(d+1))`;
* `qd_pos`: the bracket in (3.12) is positive;
* `qd_gt`: `q_{d} > 3/(64 (d+1)^{5/2})` (the lower bound used for the upper bound in Theorem 1);
* `qd_lt_of_one_le`: Lemma 6 for every `d ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real

private theorem rpow_three_halves_eq {s : ℝ} (hs : 0 ≤ s) :
    s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hs (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `q_d = (d+1)^{3/2} φ(1/(d+1))`. -/
theorem qd_eq_phi (d : ℕ) :
    qd d = ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * phi (1 / ((d : ℝ) + 1)) := by
  set s : ℝ := (d : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  have h2 : (d : ℝ) + 2 = s * (1 + 1 / s) := by rw [hs_def]; field_simp; ring
  have h0 : (d : ℝ) = s * (1 - 1 / s) := by rw [hs_def]; field_simp; ring
  have hp : 0 ≤ 1 + 1 / s := by positivity
  have hm : 0 ≤ 1 - 1 / s := by
    rw [sub_nonneg, div_le_one hs]; rw [hs_def]; linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
  rw [qd_def, phi_def, ← hs_def, h2, Real.mul_rpow hs.le hp]
  conv_lhs => rw [show ((d : ℝ)) ^ ((3 : ℝ) / 2) = (s * (1 - 1 / s)) ^ ((3 : ℝ) / 2) by rw [← h0]]
  rw [Real.mul_rpow hs.le hm, rpow_three_halves_eq hs.le]
  have hsqpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have key : s * Real.sqrt s * (3 / 4 * (1 / s) ^ 2) = 3 / (4 * Real.sqrt s) := by
    calc s * Real.sqrt s * (3 / 4 * (1 / s) ^ 2) = 3 / 4 * (Real.sqrt s / s) := by
          field_simp
      _ = 3 / (4 * Real.sqrt s) := by rw [Real.sqrt_div_self']; field_simp
  generalize (1 + 1 / s) ^ ((3 : ℝ) / 2) = A
  generalize (1 - 1 / s) ^ ((3 : ℝ) / 2) = B
  rw [← key]
  ring

/-- The bracket in (3.12) is positive: `q_d > 0` for `d ≥ 1`. -/
theorem qd_pos (d : ℕ) (hd : 1 ≤ d) : 0 < qd d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [qd_eq_phi]
  have ht0 : 0 < 1 / ((d : ℝ) + 1) := by positivity
  have ht1 : 1 / ((d : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  exact mul_pos (by positivity) (phi_pos ht0 ht1)

/-- `q_d > 3/(64 (d+1)^{5/2})` for `d ≥ 1` (i.e. `q_{d−1} > 3/(64 d^{5/2})` for `d ≥ 2`). -/
theorem qd_gt (d : ℕ) (hd : 1 ≤ d) :
    3 / (64 * ((d : ℝ) + 1) ^ ((5 : ℝ) / 2)) < qd d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := (d : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  have ht0 : 0 < 1 / s := by positivity
  have ht1 : 1 / s < 1 := by rw [div_lt_one hs]; linarith
  rw [qd_eq_phi, ← hs_def]
  have h := mul_lt_mul_of_pos_left (lt_phi ht0 ht1) (show 0 < s ^ ((3 : ℝ) / 2) by positivity)
  refine lt_of_eq_of_lt ?_ h
  have : s ^ ((5 : ℝ) / 2) = s ^ ((3 : ℝ) / 2) * s := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one]
  rw [this]
  have ha : 0 < s ^ ((3 : ℝ) / 2) := by positivity
  have e : (s ^ ((3 : ℝ) / 2)) ^ 2 = s ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  generalize s ^ ((3 : ℝ) / 2) = a at ha e ⊢
  rw [show 3 / (64 * (a * s)) = 3 * a / (64 * (a ^ 2 * s)) by field_simp, e]
  field_simp

/-- **Lemma 6**, for every `d ≥ 1`:
`q_d < 3 log((d+1)/d) / (64 √(d+1) (d + 3/2))`. -/
theorem qd_lt_of_one_le (d : ℕ) (hd : 1 ≤ d) :
    qd d < 3 / (64 * Real.sqrt ((d : ℝ) + 1) * ((d : ℝ) + 3 / 2)) *
      Real.log (((d : ℝ) + 1) / d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := (d : ℝ) + 1 with hs_def
  have hs : 0 < s := by positivity
  set t : ℝ := 1 / s with ht_def
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht_def, div_lt_one hs]; linarith
  have hc := curvature_lt ht0 ht1
  -- `−log(1−t) = log(s/d)` and `t(1+t/2) = (d+3/2)/s²`.
  have hd0 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
  have hlog : -Real.log (1 - t) = Real.log (s / d) := by
    rw [← Real.log_inv, ht_def]
    congr 1
    rw [hs_def, show (1 : ℝ) - 1 / ((d : ℝ) + 1) = d / ((d : ℝ) + 1) by field_simp; ring,
      inv_div]
  have hden : t * (1 + t / 2) = ((d : ℝ) + 3 / 2) / s ^ 2 := by
    rw [ht_def, hs_def]; field_simp; ring
  rw [hlog, hden] at hc
  have hphi : phi t < 3 * t ^ 4 / 64 * (Real.log (s / d) / (((d : ℝ) + 3 / 2) / s ^ 2)) := by
    have h4 : 0 < 64 / (3 * t ^ 4) := by positivity
    rw [← mul_lt_mul_iff_of_pos_left h4]
    refine lt_of_lt_of_eq hc ?_
    field_simp
  rw [qd_eq_phi, ← hs_def]
  have hsqrt : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  calc s ^ ((3 : ℝ) / 2) * phi (1 / s)
      < s ^ ((3 : ℝ) / 2) * (3 * t ^ 4 / 64 * (Real.log (s / d) / (((d : ℝ) + 3 / 2) / s ^ 2))) :=
        mul_lt_mul_of_pos_left hphi (by positivity)
    _ = 3 / (64 * ((d : ℝ) + 3 / 2)) * Real.log (s / d) * (Real.sqrt s / s) := by
        rw [rpow_three_halves_eq hs.le, ht_def]
        field_simp
    _ = 3 / (64 * Real.sqrt s * ((d : ℝ) + 3 / 2)) * Real.log (s / d) := by
        rw [Real.sqrt_div_self']
        field_simp

end Papers.arxiv_2609_07802
