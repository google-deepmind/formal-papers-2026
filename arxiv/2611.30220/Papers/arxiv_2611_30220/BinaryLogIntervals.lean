/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.RationalLogEvaluation
public import Papers.arxiv_2611_30220.OverlapCurves

/-! Two-sided rational bounds for the binary curve, including finite witnesses
for the crossings and table entries in the arXiv manuscript. -/
public section
open Set
namespace Papers.arxiv_2611_30220.BinaryIntervals
open Papers.arxiv_2611_30220.LogEnclosure Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.BinarySpectra Papers.arxiv_2611_30220.SmallOverlap

/-- A lower bound for the logarithm after scaling the argument by a power of two. -/
@[expose] def lower (n k : ℕ) (x : ℚ) : ℚ := logLower n (2^k*x) - k*logUpper n 2
/-- An upper bound for the logarithm after scaling the argument by a power of two. -/
@[expose] def upper (n k : ℕ) (x : ℚ) : ℚ := logUpper n (2^k*x) - k*logLower n 2
/-- A rational lower enclosure of the binary subentropy curve. -/
@[expose] def phiLo (n k : ℕ) (u : ℚ) : ℚ :=
  (u^2*lower n k u - (1-u)^2*upper n 1 (1-u))/(1-2*u)
/-- A rational upper enclosure of the binary subentropy curve. -/
@[expose] def phiHi (n k : ℕ) (u : ℚ) : ℚ :=
  (u^2*upper n k u - (1-u)^2*lower n 1 (1-u))/(1-2*u)

theorem binary_interval (n k : ℕ) {u : ℚ} (h0 : 0 < u) (h1 : u < 1 / 2)
    (hu : 1 ≤ 2 ^ k * u) : (phiLo n k u : ℝ) ≤ phi 0 u ∧ phi 0 u ≤ (phiHi n k u : ℝ) := by
  have hx : 0 < (u:ℝ) := by exact_mod_cast h0
  have hxr : (u:ℝ) < 1/2 := by
    have hr : (u:ℝ) < ((1/2:ℚ):ℝ) := Rat.cast_lt.mpr h1
    simpa using hr
  have hd : 0 < 1-2*(u:ℝ) := by linarith
  have h := scaled_log_bounds n k h0 hu
  have h' := scaled_log_bounds n 1 (x:=1-u) (by linarith) (by norm_num; linarith)
  change (lower n k u : ℝ) ≤ _ ∧ _ ≤ (upper n k u : ℝ) at h
  change (lower n 1 (1-u) : ℝ) ≤ _ ∧ _ ≤ (upper n 1 (1-u) : ℝ) at h'
  rw [Rat.cast_sub,Rat.cast_one] at h'
  rw [binary_curve_log ⟨hx,hxr⟩]
  unfold phiLo phiHi
  push_cast
  constructor
  · apply div_le_div_of_nonneg_right _ hd.le
    linarith [mul_le_mul_of_nonneg_left h.1 (sq_nonneg (u:ℝ)),
      mul_le_mul_of_nonneg_left h'.2 (sq_nonneg (1-(u:ℝ)))]
  · apply div_le_div_of_nonneg_right _ hd.le
    linarith [mul_le_mul_of_nonneg_left h.2 (sq_nonneg (u:ℝ)),
      mul_le_mul_of_nonneg_left h'.1 (sq_nonneg (1-(u:ℝ)))]

/-- Rational sign test for the crossover. The argument is the signal overlap s. -/
theorem comparison_interval (n k j : ℕ) {s : ℚ} (hs : 0 < s) (hs' : s < 1)
    (hk : 1 ≤ 2 ^ k * ((1 - s) / 2)) (hj : 1 ≤ 2 ^ j * (s ^ 2 / 4)) :
    (logLower n 2 - 1 / 2 - phiHi n k ((1 - s) / 2) - phiHi n j (s ^ 2 / 4) : ℚ) ≤
      conditionalCurve s - phi 0 ((s : ℝ) ^ 2 / 4) ∧
    conditionalCurve s - phi 0 ((s : ℝ) ^ 2 / 4) ≤
      (logUpper n 2 - 1 / 2 - phiLo n k ((1 - s) / 2) - phiLo n j (s ^ 2 / 4) : ℚ) := by
  have h0 := binary_interval n k (u:=(1-s)/2) (by linarith) (by linarith) hk
  have h1 := binary_interval n j (u:=s^2/4) (by positivity)
    (by nlinarith [sq_lt_sq' (by linarith : -1<s) hs']) hj
  have hl := rational_log_bounds n (y := 2) (by norm_num)
  have he := phi_uniform_endpoint 0
  norm_num [uniformError,harmonic_succ,harmonic_zero] at he
  unfold conditionalCurve
  push_cast at h0 h1 hl ⊢
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,hl.1,hl.2]

end Papers.arxiv_2611_30220.BinaryIntervals
