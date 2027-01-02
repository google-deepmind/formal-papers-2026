/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Signs on either side of a zero of the conditional edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Set

/-- A derivative bounded below by c gives the two signed edge bounds on either
side of a zero. Both endpoints are in the neighborhood of differentiability. -/
theorem edge_signs_of_local_slope {L d : ℝ → ℝ} {e b c h : ℝ} (hzero : L e = 0)
    (hderiv : ∀ t ∈ Ioo (e-b) (e+b), HasDerivAt L (d t) t)
    (hslope : ∀ t ∈ Ioo (e-b) (e+b), c ≤ d t) (hh : 0 ≤ h) (hb : h < b) :
    L (e-h) ≤ -c*h ∧ c*h ≤ L (e+h) := by
  let U := Ioo (e-b) (e+b)
  have hd : DifferentiableOn ℝ L U := fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have lower (t : ℝ) (ht : t ∈ interior U) : c ≤ deriv L t := by
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hslope t (interior_subset ht)
  have inc := (convex_Ioo (e-b) (e+b)).mul_sub_le_image_sub_of_le_deriv hd.continuousOn
    (hd.mono interior_subset) lower
  have he : e ∈ U := ⟨by linarith, by linarith⟩
  have hl : e-h ∈ U := ⟨by linarith, by linarith⟩
  have hr : e+h ∈ U := ⟨by linarith, by linarith⟩
  have left := inc (e-h) hl e he (by linarith)
  have right := inc e he (e+h) hr (by linarith)
  rw [hzero] at left right
  constructor <;> linarith

end Papers.arxiv_2612_50207
