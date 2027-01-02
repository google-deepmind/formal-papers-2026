/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionHatCriticalPoint
public import Papers.arxiv_2612_50207.SphericalDysonScalar
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # From the one-view population edge equation to the two-view scalar Dyson curve -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set SphericalDesign

/-- The coefficient of the Gram eigenvalue in the denominator after undoing the ridge map. -/
noncomputable def dysonHatCoefficient (t u : ℝ) : ℝ := 1 - u/(t*(1+t*u))

private theorem hat_transform_denom {y t u s : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hsy : s+y ≠ 0) :
    y + dysonHatCoefficient t u * s =
      (1+u*(t-s/(s+y)/t))*(s+y)/(1+t*u) := by
  unfold dysonHatCoefficient
  have h := (show 0 < 1+t*u by positivity).ne'
  field_simp [ht.ne', h, hsy]
  ring

/-- The whole Gram support, including its upper endpoint, lies on the positive side of
the transformed resolvent denominator at every admissible trial point. -/
theorem dysonHatCoefficient_den_pos {k y t u s : ℝ} (hy : 0 < y) (ht : 0 < t)
    (hH : t^2 < companionHatEdge k y) (hu : u ∈ Ioo 0 (t/(companionHatEdge k y-t^2)))
    (hs : s ∈ Icc 0 ((1+Real.sqrt k)^2)) : 0 < y + dysonHatCoefficient t u * s := by
  let b := (1+Real.sqrt k)^2
  have hsy := add_pos_of_nonneg_of_pos hs.1 hy
  have hr : s/(s+y) ≤ companionHatEdge k y := by
    apply (div_le_div_iff₀ hsy (add_pos_of_nonneg_of_pos (sq_nonneg _) hy)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs.2 hy.le]
  rw [hat_transform_denom ht hu.1 hsy.ne']
  exact div_pos (mul_pos (hatDen_pos ht hH hu hr) hsy)
    (add_pos one_pos (mul_pos ht hu.1))

private theorem dysonHat_scalar_algebra {g k x y t u J : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hu : 0 < u)
    (hJ : 0 < J) (hE : 0 < 1 - dysonHatCoefficient t u * J)
    (hquad : (dysonHatCoefficient t u)^2*J^2 -
      (y + dysonHatCoefficient t u * (k+1))*J + k = 0)
    (hzero : g = x*(t*u) + (t*u - (1-dysonHatCoefficient t u)*J)/(1+t*u)) :
    let a := t*u
    let w := a - (1+a)*(g-x*a)
    0 < w ∧ scalarSpectralSq g k x y w = t^2 := by
  let a := t*u
  let d := dysonHatCoefficient t u
  let b := J/(1-d*J)
  let w := (1-d)*J
  have ha : 0 < a := mul_pos ht hu
  have h₁ : 0 < 1+a := by positivity
  have hb : 0 < b := div_pos hJ hE
  have h₂ : 0 < 1+b := by positivity
  have hd : 1-d = u/(t*(1+a)) := by simp [d, a, dysonHatCoefficient]
  have hw : 0 < w := mul_pos (hd ▸ div_pos hu (mul_pos ht h₁)) hJ
  have hfirst : g = x*a+(a-w)/(1+a) := hzero
  have hw' : a-(1+a)*(g-x*a) = w := by
    have h := (eq_div_iff h₁.ne').mp (show g-x*a = (a-w)/(1+a) by linarith only [hfirst])
    linarith only [h]
  change 0 < a-(1+a)*(g-x*a) ∧ scalarSpectralSq g k x y (a-(1+a)*(g-x*a)) = t^2
  rw [hw']
  refine ⟨hw, ?_⟩
  have hB : b*(1-d*J) = J := div_mul_cancel₀ J hE.ne'
  have hY : y*b = k-d*J := by
    change y*(J/(1-d*J)) = _
    rw [← mul_div_assoc, div_eq_iff hE.ne']
    change d^2*J^2-(y+d*(k+1))*J+k = 0 at hquad
    linarith only [hquad]
  have hratio : (b-w)/(1+b) = d*J := by
    apply (div_eq_iff h₂.ne').mpr
    dsimp only [w]
    linarith only [hB]
  have hsecond : k = y*b + (b-w)/(1+b) := by rw [hratio, hY]; ring
  have hA := (SphericalDesign.marginal_iff hg hx hw.le ha).mp hfirst
  have hBx := (SphericalDesign.marginal_iff hk hy hw.le hb).mp hsecond
  have htA : (1-d)*t^2*(1+a) = a := by
    rw [hd]
    dsimp only [a]
    field_simp [ht.ne', h₁.ne']
  have hJb : J*(1+b) = b*(1+w) := by
    dsimp only [w]
    linarith only [hB]
  have hspec : t^2*(w*(1+a)*(1+b)) = a*b*(1+w) := calc
    _ = ((1-d)*t^2*(1+a))*(J*(1+b)) := by dsimp only [w]; ring
    _ = _ := by rw [htA,hJb]; ring
  unfold scalarSpectralSq
  rw [SphericalDesign.w_add_root hg hx hw.le hA, SphericalDesign.w_add_root hk hy hw.le hBx]
  have h₃ : 0 < 1+w := by positivity
  calc
    _ = a*b*(1+w)/(w*(1+a)*(1+b)) := by
      field_simp [h₁.ne',h₂.ne',hw.ne',h₃.ne']
    _ = _ := (div_eq_iff (mul_pos (mul_pos hw h₁) h₂).ne').mpr hspec.symm

private theorem hat_trial_fraction {r u a d s y : ℝ} (hq : 1+u*r ≠ 0)
    (hg : y+d*s ≠ 0) (ha : 1+a ≠ 0)
    (hID : (y+d*s)*(1+a) = (1+u*r)*(s+y)) :
    u*(r/(1+u*r)) = (a-(1-d)*(s/(y+d*s)))/(1+a) := by
  field_simp [hq, hg, ha]
  linear_combination -hID

/-- A zero of the shifted one-view map lies on the two-view scalar curve, using
the companion Gram resolvent equation at its real, pole-free argument. -/
theorem hat_zero_scalarSpectralSq_of_resolventQuadratic {g k x y t u : ℝ}
    [IsProbabilityMeasure (companionMarchenkoPastur k)]
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (hH : t^2 < companionHatEdge k y) (hu : u ∈ Ioo 0 (t/(companionHatEdge k y-t^2)))
    (hquad : ∀ d : ℝ, 0 < y+d*(1+Real.sqrt k)^2 →
      let J := ∫ s, s/(y+d*s) ∂(companionMarchenkoPastur k)
      d^2*J^2-(y+d*(k+1))*J+k=0)
    (hzero : t*x + hatLimitMap (companionHatLaw k y) g t u = 0) :
    let a := t*u
    let w := a-(1+a)*(g-x*a)
    0 < w ∧ scalarSpectralSq g k x y w = t^2 := by
  let ν := companionMarchenkoPastur k
  let B := (1+Real.sqrt k)^2
  let a := t*u
  let d := dysonHatCoefficient t u
  let f (s : ℝ) := s/(y+d*s)
  let J := ∫ s, f s ∂ν
  have hν : ∀ᵐ s ∂ν, s ∈ Icc 0 B := companionMarchenkoPastur_ae_mem k hk
  have hden {s : ℝ} (hs : s ∈ Icc 0 B) : 0 < y+d*s :=
    dysonHatCoefficient_den_pos hy ht hH hu hs
  have hi : Integrable f ν := by
    have hc : ContinuousOn f (Icc 0 B) := by
      apply continuous_id.continuousOn.div (continuous_const.add
        (continuous_const.mul continuous_id)).continuousOn
      exact fun s hs ↦ (hden hs).ne'
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] using
      hc.integrableOn_compact (μ := ν) isCompact_Icc
  have hQ : d^2*J^2-(y+d*(k+1))*J+k=0 := hquad d (hden ⟨sq_nonneg _, le_rfl⟩)
  have hJ₀ : 0 ≤ J := integral_nonneg_of_ae (hν.mono fun s hs ↦
    div_nonneg hs.1 (hden hs).le)
  have hJ : 0 < J := hJ₀.lt_of_ne' fun he ↦ by
    rw [he] at hQ
    simp at hQ
    exact hk.ne' hQ
  have hE : 0 < 1-d*J := by
    have hp : ∀ᵐ s ∂ν, 0 < 1-d*f s := hν.mono fun s hs ↦ by
      apply sub_pos.mpr
      dsimp only [f]
      rw [← mul_div_assoc]
      exact (div_lt_one (hden hs)).mpr (lt_add_of_pos_left _ hy)
    have hiE : Integrable (fun s ↦ 1-d*f s) ν := (integrable_const 1).sub (hi.const_mul d)
    have hp₀ : 0 ≤ᵐ[ν] (fun s ↦ 1-d*f s) := hp.mono fun _ hs ↦ hs.le
    have he : ∫ s, (1-d*f s) ∂ν = 1-d*J := by
      rw [integral_sub (integrable_const 1) (hi.const_mul d), integral_const_mul]
      simp [J, ν]
    rw [← he]
    by_contra! hnon
    have hae := (integral_eq_zero_iff_of_nonneg_ae hp₀ hiE).mp
      (le_antisymm hnon (integral_nonneg_of_ae hp₀))
    obtain ⟨s, hpos, heq⟩ := (hp.and hae).exists
    exact hpos.ne' heq
  let R (h : ℝ) := (t-h/t)/(1+u*(t-h/t))
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hT : Measurable (fun s : ℝ ↦ s/(s+y)) := by fun_prop
  have hA : 0 < 1+a := add_pos one_pos (mul_pos ht hu.1)
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 B) :
      u*R (s/(s+y)) = (a-(1-d)*f s)/(1+a) := by
    have hsy := add_pos_of_nonneg_of_pos hs.1 hy
    have he := hat_transform_denom (s := s) ht hu.1 hsy.ne'
    change y+d*s = (1+u*(t-s/(s+y)/t))*(s+y)/(1+a) at he
    have hD := (eq_div_iff hA.ne').mp he
    have hh : 1+u*(t-s/(s+y)/t) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hD
      exact (mul_pos (hden hs) hA).ne' hD
    exact hat_trial_fraction hh (hden hs).ne' hA.ne' hD
  have hI : u*(∫ h, R h ∂(companionHatLaw k y)) = (a-(1-d)*J)/(1+a) := calc
    _ = ∫ s, u*R (s/(s+y)) ∂ν := by
      rw [companionHatLaw, integral_map hT.aemeasurable hR.aestronglyMeasurable, integral_const_mul]
    _ = ∫ s, (a-(1-d)*f s)/(1+a) ∂ν := integral_congr_ae (hν.mono hpoint)
    _ = _ := by
      rw [integral_div,integral_sub (integrable_const _) (hi.const_mul _),
        integral_const_mul (1-d) f]
      simp [ν, J]
  apply dysonHat_scalar_algebra (J := J) hg hk hx hy ht hu.1 hJ hE hQ
  change t*x + (-g/u + ∫ h, R h ∂(companionHatLaw k y)) = 0 at hzero
  change g = x*a + (a-(1-d)*J)/(1+a)
  rw [← hI]
  dsimp only [a]
  field_simp [hu.1.ne'] at hzero
  linarith only [hzero]

end Papers.arxiv_2612_50207
