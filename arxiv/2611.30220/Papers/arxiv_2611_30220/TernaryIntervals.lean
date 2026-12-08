/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.TernaryCurveFormula
public import Papers.arxiv_2611_30220.BinaryLogIntervals

/-! Exact interval arithmetic for the three repeated-coordinate spectra in each row. -/
public section
open Set
namespace Papers.arxiv_2611_30220.TernaryIntervals
open Papers.arxiv_2611_30220.ClassicalCurve Papers.arxiv_2611_30220.BinaryIntervals
open Papers.arxiv_2611_30220.LogEnclosure

/-- The coefficient of the first logarithm in the ternary subentropy formula. -/
@[expose] def weight (b : ℚ) := (1-2*b)^3 / (1-3*b)^2
/-- The rational contribution from the repeated eigenvalue. -/
@[expose] def correction (b : ℚ) := b^2/(1-3*b)
/-- A rational lower enclosure of the ternary subentropy curve. -/
@[expose] def lo (n k : ℕ) (b : ℚ) :=
  -(weight b)*upper n 1 (1-2*b) + (weight b-1)*lower n k b + correction b
/-- A rational upper enclosure of the ternary subentropy curve. -/
@[expose] def hi (n k : ℕ) (b : ℚ) :=
  -(weight b)*lower n 1 (1-2*b) + (weight b-1)*upper n k b + correction b

theorem ternary_interval (n k : ℕ) {b : ℚ} (hb : 0 < b) (hsmall : b < 1 / 3)
    (hlarge : 1 ≤ 2 * (1 - 2 * b)) (hscale : 1 ≤ 2 ^ k * b) (hw : 1 ≤ weight b) :
    (lo n k b : ℝ) ≤ phi 1 (2 * (b : ℝ)) ∧ phi 1 (2 * (b : ℝ)) ≤ (hi n k b : ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hs : (b:ℝ) < 1/3 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr hsmall
  have h := scaled_log_bounds n k hb hscale
  have ha := scaled_log_bounds n 1 (x:=1-2*b) (by linarith) (by simpa using hlarge)
  change (lower n k b : ℝ) ≤ _ ∧ _ ≤ (upper n k b : ℝ) at h
  change (lower n 1 (1-2*b) : ℝ) ≤ _ ∧ _ ≤ (upper n 1 (1-2*b) : ℝ) at ha
  have he : 1-2*(b:ℝ)-(b:ℝ) = 1-3*(b:ℝ) := by ring
  have hwr : (weight b : ℝ) = (1-2*(b:ℝ))^3/(1-3*(b:ℝ))^2 := by unfold weight; push_cast; rfl
  have hcr : (correction b : ℝ) = (b:ℝ)^2/(1-3*(b:ℝ)) := by unfold correction; push_cast; rfl
  have hw' : (1:ℝ) ≤ (weight b : ℝ) := by exact_mod_cast hw
  have hl := ternary_curve_log hb' hs
  dsimp only at hl
  rw [he,← hwr,← hcr] at hl
  have hcast : ((1-2*b:ℚ):ℝ) = 1-2*(b:ℝ) := by push_cast; rfl
  rw [hcast] at ha
  rw [hl]
  unfold lo hi
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha.2 (by linarith : 0≤(weight b:ℝ)),
      mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hw')]
  · linarith [mul_le_mul_of_nonneg_left ha.1 (by linarith : 0≤(weight b:ℝ)),
      mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hw')]

end Papers.arxiv_2611_30220.TernaryIntervals
