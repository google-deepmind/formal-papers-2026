/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The upper half-plane root of the companion equation

For a positive aspect ratio the two roots have opposite imaginary parts.
Factoring the polynomial at these roots bounds the error of any candidate in
the closed upper half-plane linearly by the norm of its polynomial residual.
-/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- Quadratic equation for the companion transform with resolvent convention
`(W - z I)⁻¹` and aspect ratio `p/n`. -/
noncomputable def companionPolynomial (z : ℂ) (φ : ℝ) (m : ℂ) : ℂ :=
  z*m^2 + (z+1-(φ : ℂ))*m + 1

private theorem companion_root_im_ne_zero {z m : ℂ} {φ : ℝ}
    (hz : 0 < z.im) (hφ : 0 < φ) (hm : companionPolynomial z φ m = 0) :
    m.im ≠ 0 := by
  intro h
  have hp : z * (m * (m+1)) + (1-(φ:ℂ))*m + 1 = 0 := by
    unfold companionPolynomial at hm
    linear_combination hm
  have him := congrArg Complex.im hp
  simp [Complex.mul_im, Complex.mul_re, h] at him
  have hre : m.re = 0 ∨ m.re = -1 := by
    exact (him.resolve_left hz.ne').imp_right (fun hr => by linarith)
  rcases hre with hr | hr
  · have hm0 : m = 0 := Complex.ext (by simpa using hr) (by simpa using h)
    simp [hm0, companionPolynomial] at hm
  · have hm1 : m = -1 := Complex.ext (by simpa using hr) (by simpa using h)
    have : (φ : ℂ) = 0 := by
      rw [hm1] at hm
      unfold companionPolynomial at hm
      linear_combination hm
    exact hφ.ne' (by exact_mod_cast this)

private theorem companion_root_pair {z : ℂ} {φ : ℝ} (hz : 0 < z.im) (hφ : 0 < φ) :
    ∃ u v : ℂ, 0 < u.im ∧ v.im < 0 ∧ ∀ x, companionPolynomial z φ x = z*(x-u)*(x-v) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let b := z + 1 - (φ : ℂ)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*z) (by decide : 0 < 2)
  let u := (-b+s)/(2*z)
  let v := (-b-s)/(2*z)
  have hsum : z*(u+v) = -b := by dsimp [u,v]; field_simp; ring
  have hprod : z*(u*v) = 1 := by
    dsimp [u,v]
    field_simp
    linear_combination -hs
  have hfac (x) : companionPolynomial z φ x = z*(x-u)*(x-v) := by
    change z*x^2+b*x+1=_
    linear_combination x*hsum-hprod
  have hu := companion_root_im_ne_zero hz hφ (by simpa using hfac u)
  have hmob : v*(((φ : ℂ)-1)*u-1) = 1+u := by
    apply (mul_right_inj' hz0).mp
    dsimp [b] at hsum
    linear_combination ((φ:ℂ)-1)*hprod-hsum
  have hden : ((φ:ℂ)-1)*u-1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmob
    apply hu
    simpa using (congrArg Complex.im hmob).symm
  have hv : v = (1+u)/(((φ:ℂ)-1)*u-1) := (eq_div_iff hden).mpr hmob
  have him : v.im = -φ * u.im / Complex.normSq (((φ:ℂ)-1)*u-1) := by
    rw [hv, Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hpos := Complex.normSq_pos.mpr hden
  rcases lt_or_gt_of_ne hu with hneg | hpos'
  · refine ⟨v,u,?_,hneg,fun x => ?_⟩
    · rw [him]
      exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hφ) hneg) hpos
    · rw [hfac]; ring
  · refine ⟨u,v,hpos',?_,hfac⟩
    rw [him]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hφ) hpos') hpos

/-- For positive aspect ratio the companion polynomial has exactly one root
in the upper half-plane. -/
theorem existsUnique_companion_upper_root {z : ℂ} {φ : ℝ} (hz : 0 < z.im) (hφ : 0 < φ) :
    ∃! u : ℂ, 0 < u.im ∧ companionPolynomial z φ u = 0 := by
  obtain ⟨u,v,hu,hv,hfac⟩ := companion_root_pair hz hφ
  refine ⟨u, ⟨hu, by simp [hfac]⟩, ?_⟩
  intro x hx
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hvx : x-v ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hx; linarith only [hx.1,hv])
  exact sub_eq_zero.mp (((mul_eq_zero.mp ((hfac x).symm.trans hx.2)).resolve_right hvx
    |> mul_eq_zero.mp).resolve_left hz0)

/-- The upper half-plane companion root for positive aspect ratio. Values
outside that domain are set to zero. -/
noncomputable def companionStieltjesRoot (z : ℂ) (φ : ℝ) : ℂ :=
  if h : 0 < z.im ∧ 0 < φ then (existsUnique_companion_upper_root h.1 h.2).exists.choose else 0

theorem companionStieltjesRoot_spec {z : ℂ} {φ : ℝ} (hz : 0 < z.im) (hφ : 0 < φ) :
    0 < (companionStieltjesRoot z φ).im ∧ companionPolynomial z φ
      (companionStieltjesRoot z φ) = 0 := by
  unfold companionStieltjesRoot
  rw [dite_eq_left ⟨hz,hφ⟩]
  exact (existsUnique_companion_upper_root hz hφ).exists.choose_spec

/-- For fixed parameter and aspect ratio the residual controls distance to the
Stieltjes root throughout the closed upper half-plane. -/
theorem companionStieltjesRoot_stability {z : ℂ} {φ : ℝ} (hz : 0 < z.im) (hφ : 0 < φ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℂ, 0 ≤ x.im →
      ‖x-companionStieltjesRoot z φ‖ ≤ L*‖companionPolynomial z φ x‖ := by
  obtain ⟨u,v,hu,hv,hfac⟩ := companion_root_pair hz hφ
  have he : companionStieltjesRoot z φ = u := (existsUnique_companion_upper_root hz hφ).unique
    (companionStieltjesRoot_spec hz hφ) ⟨hu, by simp [hfac]⟩
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hpos : 0 < ‖z‖ * (-v.im) := mul_pos (norm_pos_iff.mpr hz0) (neg_pos.mpr hv)
  refine ⟨(‖z‖*(-v.im))⁻¹,inv_pos.mpr hpos,?_⟩
  intro x hx
  have hlower : -v.im ≤ ‖x-v‖ := by
    calc
      -v.im ≤ (x-v).im := by simp; linarith
      _ ≤ _ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rw [he, hfac, norm_mul, norm_mul, inv_mul_eq_div]
  apply (le_div_iff₀ hpos).mpr
  nlinarith [mul_le_mul_of_nonneg_left hlower (mul_nonneg (norm_nonneg z) (norm_nonneg (x-u)))]

end Papers.arxiv_2612_42617
