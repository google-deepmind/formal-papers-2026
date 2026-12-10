/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticDiscrimination

/-! Strict improvement of the linear bound in the discussion of Proposition 24. -/
public section
noncomputable section
open Set
namespace Papers.arxiv_2611_30220.Quadratic

/-- At any positive admissible overlap statistic, inversion improves strictly on c. -/
theorem statistic_lt_inverse (m : ℕ) {c : ℝ} (hc : 0 < c) (hu : c ≤ radius m / 2) :
    c < inverse m c := by
  obtain ⟨he,hval⟩ := inverse_spec m c ⟨hc.le,hu⟩
  have hne : inverse m c ≠ 0 := by
    intro h
    rw [h] at hval
    simp only [curve, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at hval
    linarith
  change inverse m c - (inverse m c)^2/(2*radius m) = c at hval
  linarith [div_pos (sq_pos_of_ne_zero hne) (mul_pos (by norm_num : (0:ℝ)<2) (radius_pos m))]

end Papers.arxiv_2611_30220.Quadratic
