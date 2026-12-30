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

public import Papers.arxiv_2612_42617.CleanCrossoverLimit
public import Papers.arxiv_2612_42617.GaussianDecayScale
public import Papers.arxiv_2612_42617.GaussianDecayCount

/-! # The clean crossover on Gaussian spectral decay families -/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

/-- At any fixed multiple of the clean scale the class count is of order √log n.
The dimension cap is discharged once for all nonempty subfamilies. -/
theorem gaussianDecay_classCount_at_scale {p : ℕ → ℕ} {η L U K ν φlo : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hK : 0 < K) (hν : 0 < ν) (hφ : 0 < φlo)
    (hdim : ∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ) / n) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Fin (p n) → ℝ), S.Nonempty →
      (∀ d ∈ S, HasGaussianDecaySpectrum d η L U) →
      let t := K*(Real.sqrt (Real.log n)/n)^ν⁻¹
      (Real.sqrt (ν⁻¹/η)/4)*Real.sqrt (Real.log n) ≤ classEigenvalueCount S t ∧
      (classEigenvalueCount S t : ℝ) ≤ (2*(Real.sqrt (ν⁻¹/η)))*Real.sqrt (Real.log n) := by
  let D := Real.sqrt (ν⁻¹/η)
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hν) hη)
  have hlow := (gaussianDecay_rank_div_sqrtLog_tendsto (ν:=ν)
    (η:=η) hL hK).eventually_const_le (half_lt_self hD)
  have hhigh := (gaussianDecay_rank_div_sqrtLog_tendsto (ν:=ν) (η:=η) hU hK).eventually_le_const
    (show D < 2*D by linarith)
  have hcap := gaussianDecay_rank_fits_eventually hL hK hν hη hφ hdim
  have hx := gaussianDecay_sqrtLog_div_nat_tendsto.rpow_const_nhds_zero (inv_pos.mpr hν)
  have hsmall : Tendsto (fun n : ℕ => K*(Real.sqrt (Real.log n)/n)^ν⁻¹) atTop (𝓝 0) := by
    simpa using hx.const_mul K
  have hlog := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hlow,hhigh,hcap,hsmall.eventually_le_const hU,
    hlog.eventually_ge_atTop (2/D), eventually_gt_atTop (1:ℕ)] with n
      hlow' hhigh' hcap' hsmall' hlog' hn
  intro S hne hd t
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hln := Real.sqrt_pos.mpr (Real.log_pos hn')
  have ht : 0<t := mul_pos hK (Real.rpow_pos_of_pos (div_pos hln (zero_lt_one.trans hn')) _)
  have hl := (le_div_iff₀ hln).mp hlow'
  have hu := (div_le_iff₀ hln).mp hhigh'
  change D/2*Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log (L/t)/η) at hl
  change (2/D) ≤ Real.sqrt (Real.log n) at hlog'
  have hone : 1 ≤ Real.sqrt (Real.log (L/t)/η) := by linarith [(div_le_iff₀ hD).mp hlog']
  have hcount := gaussianDecay_classCount_lower hne hd hη hL ht hone
  rw [min_eq_right hcap'] at hcount
  exact ⟨by dsimp [D] at hl; linarith, (gaussianDecay_classCount_upper hne hd hη hU ht
    hsmall').trans ((min_le_right ..).trans hu)⟩

/-- The true clean crossover for any nonempty part of the Gaussian decay family,
with constants independent of the dimension, family, and sequence. -/
theorem gaussianDecay_crossover_eventually {p : ℕ → ℕ} {η L U R ν σ φlo : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hν : 0 < ν)
    (hσ : 0 < σ) (hφ : 0 < φlo) (hdim : ∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ) / n) :
    let l := (σ*(Real.sqrt (ν⁻¹/η)/4)/R^2)^ν⁻¹
    let u := (σ*(4*Real.sqrt (ν⁻¹/η))/R^2)^ν⁻¹
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Fin (p n) → ℝ), S.Nonempty →
      (∀ d ∈ S, HasGaussianDecaySpectrum d η L U) →
      l*(Real.sqrt (Real.log n)/n)^ν⁻¹ ≤ cleanCrossoverScale n S R ν σ ∧
      cleanCrossoverScale n S R ν σ ≤ u*(Real.sqrt (Real.log n)/n)^ν⁻¹ := by
  intro l u
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  filter_upwards [gaussianDecay_classCount_at_scale hη hL hU hl hν hφ hdim,
    gaussianDecay_classCount_at_scale hη hL hU hu hν hφ hdim, eventually_gt_atTop (1:ℕ)]
    with n hlow hhigh hn
  intro S hne hs
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans hn'
  have hln := Real.sqrt_pos.mpr (Real.log_pos hn')
  let x := (Real.sqrt (Real.log n)/n)^ν⁻¹
  have hr := div_pos hln hn₀
  have hx : 0 < x := Real.rpow_pos_of_pos hr _
  have hxl := mul_pos hl hx
  have hxu := mul_pos hu hx
  have hlo := (hlow S hne hs).1
  have hup := (hhigh S hne hs).2
  let budget := {t : ℝ | 0 < t ∧ R^2*t^ν ≤ σ*classEigenvalueCount S t/n}
  have hmem : l*x ∈ budget := by
    refine ⟨hxl, ?_⟩
    calc
      R^2*(l*x)^ν = σ*((Real.sqrt (ν⁻¹/η)/4)*Real.sqrt (Real.log n))/n := by
        dsimp only [l,x]
        rw [Real.mul_rpow hl.le hx.le, Real.rpow_inv_rpow (by positivity) hν.ne',
          Real.rpow_inv_rpow hr.le hν.ne']
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hσ.le) hn₀.le
  have hbound : ∀ t ∈ budget, t ≤ u*x := by
    rintro t ⟨ht,hb⟩
    by_contra! hgt
    have hcnt : (classEigenvalueCount S t:ℝ) ≤ (classEigenvalueCount S (u*x):ℝ) := by
      exact_mod_cast classEigenvalueCount_antitone hne hgt.le
    have hcontrol := hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcnt.trans hup) hσ.le) hn₀.le)
    have heq : R^2*(u*x)^ν = σ*((4*(Real.sqrt (ν⁻¹/η)))*Real.sqrt (Real.log n))/n := by
      dsimp only [u,x]
      rw [Real.mul_rpow hu.le hx.le, Real.rpow_inv_rpow (by positivity) hν.ne',
        Real.rpow_inv_rpow hr.le hν.ne']
      field_simp
    have hmono := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hxu.le hgt hν) (sq_pos_of_pos hR)
    rw [heq] at hmono
    have hD : 0 < Real.sqrt (ν⁻¹/η) := Real.sqrt_pos.mpr (div_pos (inv_pos.mpr hν) hη)
    have hstep : σ*((2*(Real.sqrt (ν⁻¹/η)))*Real.sqrt (Real.log n))/n ≤
      σ*((4*(Real.sqrt (ν⁻¹/η)))*Real.sqrt (Real.log n))/n := by gcongr; norm_num
    exact (not_lt_of_ge (hcontrol.trans hstep)) hmono
  exact ⟨le_csSup ⟨_,hbound⟩ hmem, csSup_le ⟨_,hmem⟩ hbound⟩

end Papers.arxiv_2612_42617
