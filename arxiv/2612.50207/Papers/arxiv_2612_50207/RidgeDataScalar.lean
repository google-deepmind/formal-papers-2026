/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The scalar Lipschitz constant for ridge whitening -/

@[expose] public section
namespace Papers.arxiv_2612_50207

/-- Derivative of the odd scalar function applied to the symmetric dilation of the data. -/
theorem hasDerivAt_ridgeScalar {l : ℝ} (hl : 0 < l) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (x^2+l)) (l/(Real.sqrt (t^2+l))^3) t := by
  have hpos : 0 < t^2+l := by positivity
  have hs := Real.sqrt_pos.mpr hpos
  have hpow : HasDerivAt (fun x : ℝ ↦ x^2+l) (2*t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const l
  have H := (hasDerivAt_id t).div (hpow.sqrt hpos.ne') hs.ne'
  let s := Real.sqrt (t^2+l)
  change HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (x^2+l))
    ((1*s - t*(2*t/(2*s)))/s^2) t at H
  convert H using 1
  have hsq : s^2 = t^2+l := Real.sq_sqrt hpos.le
  have hs' : s ≠ 0 := hs.ne'
  field_simp [hs']
  linear_combination -(s^3) * hsq

/-- The scalar ridge transform has global Lipschitz constant 1/√l, including across zero. -/
theorem ridgeScalar_sub_le {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    |a / Real.sqrt (a^2+l) - b / Real.sqrt (b^2+l)| ≤ (Real.sqrt l)⁻¹ * |a-b| := by
  have bound (t : ℝ) : ‖l/(Real.sqrt (t^2+l))^3‖ ≤ (Real.sqrt l)⁻¹ := by
    have hpos : 0 < t^2+l := by positivity
    have hs := Real.sqrt_pos.mpr hpos
    have hs₀ := Real.sqrt_pos.mpr hl
    rw [Real.norm_of_nonneg (by positivity), ← one_div, div_le_div_iff₀ (by positivity) hs₀]
    have h₁ : l ≤ (Real.sqrt (t^2+l))^2 := by rw [Real.sq_sqrt hpos.le]; linarith [sq_nonneg t]
    have h₂ : Real.sqrt l ≤ Real.sqrt (t^2+l) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    simpa only [one_mul,pow_succ] using mul_le_mul h₁ h₂ hs₀.le (sq_nonneg _)
  have H := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_ridgeScalar hl t).hasDerivWithinAt) (fun t _ ↦ bound t)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using H

end Papers.arxiv_2612_50207
