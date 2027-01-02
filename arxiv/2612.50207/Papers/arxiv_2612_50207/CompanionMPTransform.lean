/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMPTransformSubstitution
public import Papers.arxiv_2612_50207.CompanionMPTransformMeasure
public import Papers.arxiv_2612_50207.CompanionMPRationalIntegral
import Mathlib.Tactic

/-! # The real resolvent transform of the companion Marchenko–Pastur law -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set

private theorem companionMP_halfcircle_integral {a b y d : ℝ} (hab : a < b)
    (ha : 0 ≤ y+d*a) (hb : 0 < y+d*b) :
    (∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/(y+d*s)) =
      Real.pi*(b-a)^2 / (2*(Real.sqrt (y+d*a)+Real.sqrt (y+d*b))^2) := by
  rw [companionMP_integral_substitution hab ha hb]
  have h := (companionMP_rational_integral (Real.sqrt_nonneg (y+d*a)) (Real.sqrt_pos.mpr hb)).2
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb.le] at h
  rw [h]
  have hden := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (y+d*a)) (Real.sqrt_pos.mpr hb)
  field_simp [hden.ne']
  norm_num

/-- The companion law is normalized, also when its continuous density is singular at zero. -/
theorem companionMarchenkoPastur_isProbabilityMeasure {k : ℝ} (hk : 0 < k) :
    IsProbabilityMeasure (companionMarchenkoPastur k) := by
  let a := (1-Real.sqrt k)^2
  let b := (1+Real.sqrt k)^2
  have hg := Real.sqrt_pos.mpr hk
  have hg₂ := Real.sq_sqrt hk.le
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 < b := sq_pos_of_pos (by positivity)
  have hab : a < b := by dsimp [a,b]; nlinarith only [hg]
  have hhalf := companionMP_halfcircle_integral (y:=0) (d:=1) hab
    (by simpa using ha) (by simpa using hb)
  simp only [one_mul,zero_add] at hhalf
  have hden : 0 < Real.sqrt a+Real.sqrt b := add_pos_of_nonneg_of_pos
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hb)
  have hba : b-a = (Real.sqrt b-Real.sqrt a)*(Real.sqrt a+Real.sqrt b) := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  have hc : (∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)) =
      (Real.sqrt b-Real.sqrt a)^2/4 := by
    calc
      _ = (2*Real.pi)⁻¹ * ∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/s := by
        rw [← integral_const_mul]
        congr 1
        ext s
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ = _ := by rw [hhalf,hba]; field_simp [Real.pi_ne_zero,hden.ne']; ring
  have h := companionMarchenkoPastur_integral (k:=k) (fun _ ↦ 1) (integrable_const _)
  change (∫ _ : ℝ, (1:ℝ) ∂(companionMarchenkoPastur k)) =
    max (1-k) 0 * 1 + ∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)*1 at h
  simp only [mul_one,integral_const,smul_eq_mul] at h
  rw [hc] at h
  apply isProbabilityMeasure_iff_real.mpr
  rw [h]
  have habs : Real.sqrt a = |1-Real.sqrt k| := Real.sqrt_sq_eq_abs _
  have hbroot : Real.sqrt b = 1+Real.sqrt k := Real.sqrt_sq (by positivity)
  rw [habs,hbroot]
  by_cases hk₁ : Real.sqrt k ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr hk₁),max_eq_left (by nlinarith : 0 ≤ 1-k)]
    nlinarith only [hg₂]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hk₁)),max_eq_right (by nlinarith : 1-k ≤ 0)]
    ring

/-- The transform with numerator s has a single real formula on both exterior
intervals and at zero slope. The atom contributes zero. -/
theorem companionMarchenkoPastur_resolvent {k y d : ℝ} (hk : 0 < k) (hy : 0 < y)
    (hd : 0 < y+d*(1+Real.sqrt k)^2) :
    (∫ s, s/(y+d*s) ∂(companionMarchenkoPastur k)) =
      4*k/(Real.sqrt (y+d*(1-Real.sqrt k)^2)+Real.sqrt (y+d*(1+Real.sqrt k)^2))^2 := by
  let a := (1-Real.sqrt k)^2
  let b := (1+Real.sqrt k)^2
  have hg := Real.sqrt_pos.mpr hk
  have hg₂ := Real.sq_sqrt hk.le
  have ha : 0 ≤ a := sq_nonneg _
  have hab : a < b := by dsimp [a,b]; nlinarith only [hg]
  have hA := companionMP_linear_pos hy hd ⟨ha,hab.le⟩
  have h := companionMarchenkoPastur_integral (k:=k) (fun s ↦ s/(y+d*s))
    (companionMarchenkoPastur_resolvent_integrable hk hy hd)
  change (∫ s, s/(y+d*s) ∂(companionMarchenkoPastur k)) =
    max (1-k) 0 * (0/(y+d*0)) + ∫ s in Ioo a b,
      Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)*(s/(y+d*s)) at h
  simp only [zero_div,mul_zero,zero_add] at h
  rw [h]
  calc
    _ = (2*Real.pi)⁻¹ * ∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/(y+d*s) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have hs₀ := ha.trans_lt hs.1
      simp only [div_eq_mul_inv,mul_inv_rev]
      field_simp [hs₀.ne']
    _ = _ := by
      rw [companionMP_halfcircle_integral hab hA.le hd]
      change _ = 4*k/(Real.sqrt (y+d*a)+Real.sqrt (y+d*b))^2
      have hba : b-a = 4*Real.sqrt k := by dsimp [a,b]; ring
      rw [hba]
      have hden := add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hd)
      field_simp [Real.pi_ne_zero,hden.ne']
      nlinarith only [hg₂]

/-- Quadratic form of the real resolvent identity. -/
theorem companionMarchenkoPastur_resolvent_quadratic {k y d : ℝ} (hk : 0 < k) (hy : 0 < y)
    (hd : 0 < y+d*(1+Real.sqrt k)^2) :
    let J := ∫ s, s/(y+d*s) ∂(companionMarchenkoPastur k)
    d^2*J^2-(y+d*(k+1))*J+k=0 := by
  dsimp only
  rw [companionMarchenkoPastur_resolvent hk hy hd]
  let a := (1-Real.sqrt k)^2
  let b := (1+Real.sqrt k)^2
  let A := Real.sqrt (y+d*a)
  let B := Real.sqrt (y+d*b)
  have hab : a < b := by dsimp [a,b]; nlinarith only [Real.sqrt_pos.mpr hk]
  have hA := companionMP_linear_pos hy hd ⟨sq_nonneg (1-Real.sqrt k),hab.le⟩
  have hA₂ : A^2 = y+d*a := Real.sq_sqrt hA.le
  have hB₂ : B^2 = y+d*b := Real.sq_sqrt hd.le
  have hT : 0 < A+B := add_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hd)
  have hdiff : (B-A)*(A+B) = 4*d*Real.sqrt k := by
    calc (B-A)*(A+B) = B^2-A^2 := by ring
         _ = _ := by rw [hA₂,hB₂]; dsimp [a,b]; ring
  have hsum : A^2+B^2 = 2*(y+d*(k+1)) := by
    rw [hA₂,hB₂]
    dsimp [a,b]
    linear_combination (2*d)*(Real.sq_sqrt hk.le)
  have hd₂ : ((B-A)*(A+B))^2 = 16*d^2*k := by
    rw [hdiff]
    linear_combination (16*d^2)*(Real.sq_sqrt hk.le)
  change d^2*(4*k/(A+B)^2)^2-(y+d*(k+1))*(4*k/(A+B)^2)+k=0
  field_simp [hT.ne']
  linear_combination -k*hd₂ + 2*k*(A+B)^2*hsum

end Papers.arxiv_2612_50207
