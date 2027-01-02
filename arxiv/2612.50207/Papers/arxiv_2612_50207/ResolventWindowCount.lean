/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Papers.arxiv_2612_50207.HermitianResolventTrace
import Mathlib.Tactic

/-! # Counting eigenvalues in a closed interval by the imaginary part of the resolvent trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

private theorem shifted_inv_im (x w : ℝ) :
    (((x : ℂ) - (w : ℂ)*Complex.I)⁻¹).im = w/(x^2+w^2) := by
  simp [Complex.inv_im, Complex.normSq_apply, pow_two]

/-- Each endpoint of the closed interval contributes exactly one to the upper bound. -/
theorem resolvent_window_endpoint {x w : ℝ} (hw : 0 < w) (hx : |x| = w) :
    2*w*((((x : ℂ) - (w : ℂ)*Complex.I)⁻¹).im) = 1 := by
  have hs : x^2 = w^2 := by rw [← sq_abs x, hx]
  rw [shifted_inv_im, hs]
  field_simp
  nlinarith [sq_pos_of_pos hw]

private theorem window_count_le_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) {w : ℝ} (hw : 0 < w) :
    ((Finset.univ.filter (fun j ↦ |f j| ≤ w)).card : ℝ) ≤ 2*w*∑ j, w/((f j)^2+w^2) := by
  classical
  let S := Finset.univ.filter (fun j ↦ |f j| ≤ w)
  have nonnegTerm (j : ι) : 0 ≤ 2*w*(w/((f j)^2+w^2)) := by positivity
  calc
    (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ S, 2*w*(w/((f j)^2+w^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      have habs : |f j| ≤ w := (Finset.mem_filter.mp hj).2
      have hs : (f j)^2 ≤ w^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f j)) habs 2
      rw [← mul_div_assoc, le_div_iff₀ (show 0 < (f j)^2+w^2 by positivity)]
      linarith only [hs, sq_nonneg w]
    _ ≤ ∑ j, 2*w*(w/((f j)^2+w^2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ ↦ nonnegTerm j)
    _ = _ := (Finset.mul_sum ..).symm

/-- The imaginary part of the unnormalized trace is a sum over the ordered spectrum,
with one term for each eigenvalue index. -/
theorem hermitian_resolvent_trace_im {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    (((H - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im =
      ∑ j, w/((hH.eigenvalues₀ j)^2+w^2) := by
  rw [hermitian_resolvent_trace hH hw, Complex.im_sum]
  simp only [shifted_inv_im]
  exact (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp
    (fun j ↦ w/((hH.eigenvalues₀ j)^2+w^2))

/-- The imaginary part of the resolvent trace at iw bounds the number of eigenvalues
in [−w,w], including both endpoints and each occurrence of a repeated eigenvalue. -/
theorem hermitian_eigenvalue_count_le_resolvent_trace {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {w : ℝ} (hw : 0 < w) :
    ((Finset.univ.filter (fun j ↦ |hH.eigenvalues₀ j| ≤ w)).card : ℝ) ≤
      2*w*(((H - ((w : ℂ)*Complex.I) • 1)⁻¹).trace).im := by
  rw [hermitian_resolvent_trace_im hH hw]
  exact window_count_le_sum hH.eigenvalues₀ hw

end Papers.arxiv_2612_50207
