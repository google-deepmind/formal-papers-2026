/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.TorusSpaces

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# One-Sided Evolutionary Time Mollifiers (`Section 2.3.2` / `emol`)

This module formalizes the one-sided temporal mollifiers from Section 2.3.2
(*Weak-Strong Uniqueness for Second-Order Mean-Field Games*, `main_final.tex`,
`\label{emol}`):

* `zeroExtIoo T f`: extension of a function on `(0, T)` by `0` outside `(0, T)`.
* `fwdTimeKernel ρ` (`ψ_ρ`) and `bwdTimeKernel ρ` (`φ_ρ`): smooth nonnegative
  compactly supported 1D kernels on `(0, ρ)` and `(-ρ, 0)` with unit integral and
  reflection duality `ψ_ρ(-t) = φ_ρ(t)`.
* `fwdTimeMoll ρ` and `bwdTimeMoll ρ`: forward and backward temporal convolutions
  with adjointness, exact vanishing on `(-∞, 0]` / `[T, ∞)`, Young `L^p` contraction,
  strong `L^p` convergence as `ρ → 0+` (`1 ≤ p < ∞`), `‖∂_t (ψ_ρ ⋆ f)‖_{L^p} ≤ (C / ρ) ‖f‖_{L^p}`,
  and the exact 1D temporal integration-by-parts cancellation used in `\eqref{eq:justrho}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal NNReal

namespace Papers.arxiv_2604_00681

section EvolutionaryTimeMollifiers

/-- Zero extension of `f : ℝ → F` from `(0, T)` to `ℝ` (`\eqref{eq:defext0}`). -/
def zeroExtIoo (T : ℝ) {F : Type*} [Zero F] (f : ℝ → F) : ℝ → F :=
  Set.indicator (Set.Ioo 0 T) f

theorem zeroExtIoo_eq_self {T : ℝ} {F : Type*} [Zero F] {f : ℝ → F} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) : zeroExtIoo T f t = f t :=
  Set.indicator_of_mem ht f

theorem zeroExtIoo_eq_zero {T : ℝ} {F : Type*} [Zero F] {f : ℝ → F} {t : ℝ}
    (ht : t ∉ Set.Ioo 0 T) : zeroExtIoo T f t = 0 :=
  Set.indicator_of_notMem ht f

theorem zeroExtIoo_sub (T : ℝ) {F : Type*} [AddCommGroup F] (f g : ℝ → F) :
    zeroExtIoo T (f - g) = zeroExtIoo T f - zeroExtIoo T g := by
  funext t
  by_cases ht : t ∈ Set.Ioo 0 T <;> simp [zeroExtIoo, ht]

/-- Zero extension on `Ioo 0 T` written as a set indicator. -/
theorem zeroExtIoo_eq_ind {T : ℝ} {F : Type*} [Zero F] (f : ℝ → F) :
    zeroExtIoo T f = Set.indicator (Set.Ioo 0 T) f := by
  ext t
  by_cases ht : t ∈ Set.Ioo 0 T <;> simp [ht, zeroExtIoo_eq_self, zeroExtIoo_eq_zero]

private def stdTimeBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def timeKernel (r t : ℝ) : ℝ :=
  r⁻¹ * stdTimeBump.normed volume (r⁻¹ * t)

/-- Forward-shifted 1D time mollifier kernel `ψ_ρ(t) = ζ_{ρ/2}(t - ρ/2)` supported in
`(0, ρ)`. -/
def fwdTimeKernel (ρ t : ℝ) : ℝ :=
  timeKernel (ρ / 2) (t - ρ / 2)

/-- Backward-shifted 1D time mollifier kernel `φ_ρ(t) = ζ_{ρ/2}(t + ρ/2)` supported in
`(-ρ, 0)`. -/
def bwdTimeKernel (ρ t : ℝ) : ℝ :=
  timeKernel (ρ / 2) (t + ρ / 2)

/-- Forward-shifted 1D time mollification `ψ_ρ *_t f`. -/
def fwdTimeMoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) (f : ℝ → F) : ℝ → F :=
  fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- Backward-shifted 1D time mollification `φ_ρ *_t f`. -/
def bwdTimeMoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) (f : ℝ → F) : ℝ → F :=
  bwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem fwdTimeMoll_eq_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) (f : ℝ → F) :
    fwdTimeMoll ρ f = fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  rfl

theorem bwdTimeMoll_eq_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) (f : ℝ → F) :
    bwdTimeMoll ρ f = bwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  rfl

/-- Time-reversal duality `ψ_ρ(-t) = φ_ρ(t)`. -/
theorem fwdTimeKernel_neg (ρ t : ℝ) : fwdTimeKernel ρ (-t) = bwdTimeKernel ρ t := by
  simp only [fwdTimeKernel, bwdTimeKernel, timeKernel]
  congr 1
  have h : (ρ / 2)⁻¹ * (-t - ρ / 2) = -((ρ / 2)⁻¹ * (t + ρ / 2)) := by ring
  rw [h, stdTimeBump.normed_neg]

/-- Time-reversal duality `φ_ρ(-t) = ψ_ρ(t)`. -/
theorem bwdTimeKernel_neg (ρ t : ℝ) : bwdTimeKernel ρ (-t) = fwdTimeKernel ρ t := by
  simpa using (fwdTimeKernel_neg ρ (-t)).symm

private lemma timeKernel_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ timeKernel r t :=
  mul_nonneg (inv_nonneg.mpr hr.le) (stdTimeBump.nonneg_normed _)

theorem fwdTimeKernel_nonneg {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 0 ≤ fwdTimeKernel ρ t :=
  timeKernel_nonneg (half_pos hρ) _

theorem bwdTimeKernel_nonneg {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 0 ≤ bwdTimeKernel ρ t :=
  timeKernel_nonneg (half_pos hρ) _

theorem contDiff_fwdTimeKernel (ρ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fwdTimeKernel ρ) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stdTimeBump.normed volume) :=
    stdTimeBump.contDiff_normed (n := ⊤)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ (ρ / 2)⁻¹ * (t - ρ / 2)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul (h1.comp h2)

theorem contDiff_bwdTimeKernel (ρ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bwdTimeKernel ρ) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stdTimeBump.normed volume) :=
    stdTimeBump.contDiff_normed (n := ⊤)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ (ρ / 2)⁻¹ * (t + ρ / 2)) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  exact contDiff_const.mul (h1.comp h2)

theorem fwdTimeKernel_eq_zero_of_notMem_Ioo {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (ht : t ∉ Set.Ioo 0 ρ) : fwdTimeKernel ρ t = 0 := by
  have hnot : (ρ / 2)⁻¹ * (t - ρ / 2) ∉ Function.support (stdTimeBump.normed volume) := by
    rw [stdTimeBump.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    intro ⟨hl, hu⟩
    have hrOut : stdTimeBump.rOut = 1 := rfl
    rw [hrOut] at hl hu
    have hr2 : 0 < ρ / 2 := half_pos hρ
    have hmul_l := mul_lt_mul_of_pos_left hl hr2
    have hmul_u := mul_lt_mul_of_pos_left hu hr2
    rw [mul_neg_one, mul_inv_cancel_left₀ hr2.ne'] at hmul_l
    rw [mul_one, mul_inv_cancel_left₀ hr2.ne'] at hmul_u
    exact ht ⟨by linarith, by linarith⟩
  rw [Function.notMem_support] at hnot
  simp only [fwdTimeKernel, timeKernel, hnot, mul_zero]

theorem bwdTimeKernel_eq_zero_of_notMem_Ioo {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (ht : t ∉ Set.Ioo (-ρ) 0) : bwdTimeKernel ρ t = 0 := by
  have ht' : -t ∉ Set.Ioo 0 ρ := by
    simp only [Set.mem_Ioo] at ht ⊢
    intro h; exact ht ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [← fwdTimeKernel_neg]
  exact fwdTimeKernel_eq_zero_of_notMem_Ioo hρ ht'

theorem hasCompactSupport_fwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (fwdTimeKernel ρ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ ht ↦
    Set.Ioo_subset_Icc_self (by
      by_contra hnot
      exact ht (fwdTimeKernel_eq_zero_of_notMem_Ioo hρ hnot))

theorem hasCompactSupport_bwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (bwdTimeKernel ρ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ ht ↦
    Set.Ioo_subset_Icc_self (by
      by_contra hnot
      exact ht (bwdTimeKernel_eq_zero_of_notMem_Ioo hρ hnot))

theorem integral_fwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t, fwdTimeKernel ρ t ∂volume = 1 := by
  simp only [fwdTimeKernel, timeKernel]
  rw [integral_sub_right_eq_self (fun s ↦ (ρ / 2)⁻¹ * stdTimeBump.normed volume ((ρ / 2)⁻¹ * s))
    (ρ / 2), integral_const_mul,
    Measure.integral_comp_mul_left (stdTimeBump.normed volume) ((ρ / 2)⁻¹),
    inv_inv, smul_eq_mul, abs_of_pos (half_pos hρ), stdTimeBump.integral_normed, mul_one,
    inv_mul_cancel₀ (half_pos hρ).ne']

theorem integral_bwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t, bwdTimeKernel ρ t ∂volume = 1 := by
  rw [← integral_neg_eq_self _ volume]
  simpa only [bwdTimeKernel_neg] using integral_fwdTimeKernel hρ

theorem integrable_fwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) : Integrable (fwdTimeKernel ρ) volume :=
  (contDiff_fwdTimeKernel ρ).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_fwdTimeKernel hρ)

theorem integrable_bwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) : Integrable (bwdTimeKernel ρ) volume :=
  (contDiff_bwdTimeKernel ρ).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_bwdTimeKernel hρ)

private lemma eLpNorm_one_fwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (fwdTimeKernel ρ) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_fwdTimeKernel hρ).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_fwdTimeKernel hρ)]
  have hnorm : (fun t ↦ ‖fwdTimeKernel ρ t‖) = fwdTimeKernel ρ :=
    funext fun t ↦ Real.norm_of_nonneg (fwdTimeKernel_nonneg hρ t)
  rw [hnorm, integral_fwdTimeKernel hρ, ENNReal.ofReal_one]

private lemma eLpNorm_one_bwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    eLpNorm (bwdTimeKernel ρ) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_bwdTimeKernel hρ).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_bwdTimeKernel hρ)]
  have hnorm : (fun t ↦ ‖bwdTimeKernel ρ t‖) = bwdTimeKernel ρ :=
    funext fun t ↦ Real.norm_of_nonneg (bwdTimeKernel_nonneg hρ t)
  rw [hnorm, integral_bwdTimeKernel hρ, ENNReal.ofReal_one]

/-- Fixed normalized constant `C = 2 * ∫ ‖ζ'‖` governing `‖∂_t ψ_ρ‖_{L¹} = C / ρ`. -/
def timeDerivConst : ℝ :=
  2 * ∫ u : ℝ, ‖deriv (stdTimeBump.normed volume) u‖ ∂volume

theorem timeDerivConst_nonneg : 0 ≤ timeDerivConst :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma deriv_stdTimeBump_integrable :
    Integrable (fun u : ℝ ↦ ‖deriv (stdTimeBump.normed volume) u‖) volume := by
  have hcont : Continuous (deriv (stdTimeBump.normed volume)) :=
    (stdTimeBump.contDiff_normed (n := 2)).continuous_deriv (by norm_num)
  have hsupp : HasCompactSupport (deriv (stdTimeBump.normed volume)) :=
    (stdTimeBump.hasCompactSupport_normed (μ := volume)).deriv
  exact (hcont.integrable_of_hasCompactSupport hsupp).norm

theorem integral_norm_deriv_fwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t : ℝ, ‖deriv (fwdTimeKernel ρ) t‖ ∂volume = timeDerivConst / ρ := by
  let ζ := stdTimeBump.normed volume
  have hderiv_eq : ∀ t : ℝ, deriv (fwdTimeKernel ρ) t =
      (ρ / 2)⁻¹ * (ρ / 2)⁻¹ * deriv ζ ((ρ / 2)⁻¹ * (t - ρ / 2)) := fun t ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ (ρ / 2)⁻¹ * (s - ρ / 2)) ((ρ / 2)⁻¹) t := by
      simpa using (((hasDerivAt_id t).sub_const (ρ / 2)).const_mul ((ρ / 2)⁻¹))
    have houter : HasDerivAt ζ (deriv ζ ((ρ / 2)⁻¹ * (t - ρ / 2)))
        ((ρ / 2)⁻¹ * (t - ρ / 2)) :=
      ((stdTimeBump.contDiff_normed (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hcomp := (houter.comp t hinner).const_mul ((ρ / 2)⁻¹)
    have hfun : (fun y : ℝ ↦ (ρ / 2)⁻¹ * (ζ ∘ fun s ↦ (ρ / 2)⁻¹ * (s - ρ / 2)) y) =
        fwdTimeKernel ρ := rfl
    rw [hfun] at hcomp
    rw [hcomp.deriv]; ring
  simp_rw [hderiv_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hρ).le)]
  rw [integral_sub_right_eq_self (fun s ↦ (ρ / 2)⁻¹ * (ρ / 2)⁻¹ * ‖deriv ζ ((ρ / 2)⁻¹ * s)‖)
    (ρ / 2), integral_const_mul,
    Measure.integral_comp_mul_left (fun u ↦ ‖deriv ζ u‖) ((ρ / 2)⁻¹),
    inv_inv, smul_eq_mul, abs_of_pos (half_pos hρ)]
  have hne : ρ ≠ 0 := hρ.ne'
  dsimp only [timeDerivConst, ζ]
  field_simp [hne]

theorem integral_norm_deriv_bwdTimeKernel {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t : ℝ, ‖deriv (bwdTimeKernel ρ) t‖ ∂volume = timeDerivConst / ρ := by
  have hneg : ∀ t : ℝ, deriv (bwdTimeKernel ρ) t = - deriv (fwdTimeKernel ρ) (-t) := fun t ↦ by
    have heq : bwdTimeKernel ρ = fun s ↦ fwdTimeKernel ρ (-s) :=
      funext fun s ↦ (fwdTimeKernel_neg ρ s).symm
    rw [heq]
    have hd := ((contDiff_fwdTimeKernel ρ).differentiable (by simp) (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)
    simpa [Function.comp_def] using hd.deriv
  simp_rw [hneg, norm_neg]
  rw [integral_neg_eq_self (fun t ↦ ‖deriv (fwdTimeKernel ρ) t‖) volume]
  exact integral_norm_deriv_fwdTimeKernel hρ

/-- Adjointness on `ℝ` (`\label{emol}`): `∫ f * (φ_ρ *_t g) = ∫ (ψ_ρ *_t f) * g`. -/
theorem integral_mul_bwdTimeMoll_eq {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ t, f t * bwdTimeMoll ρ g t ∂volume = ∫ t, fwdTimeMoll ρ f t * g t ∂volume := by
  let K := bwdTimeKernel ρ
  have hK_c : Continuous K := (contDiff_bwdTimeKernel ρ).continuous
  have hK_hcs : HasCompactSupport K := hasCompactSupport_bwdTimeKernel hρ
  obtain ⟨CK, hCK⟩ := hK_c.bounded_above_of_compact_support hK_hcs
  have hCK0 : 0 ≤ CK := le_trans (norm_nonneg (K 0)) (hCK 0)
  have hK_bdd : ∀ s, ‖K s‖ ≤ CK := hCK
  let f₀ := hf.aestronglyMeasurable.mk f
  let g₀ := hg.aestronglyMeasurable.mk g
  have hf₀_m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_m : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_int : Integrable f₀ volume := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ volume := hg.congr hg.aestronglyMeasurable.ae_eq_mk
  let Φ : ℝ × ℝ → ℝ := fun p ↦ K p.2 * f₀ p.1 * g₀ (p.1 - p.2)
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) :=
    (((hK_c.measurable.comp measurable_snd).mul (hf₀_m.comp measurable_fst)).mul
      (hg₀_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    constructor
    · refine ae_of_all _ fun t ↦ ?_
      have hmeas_s : AEStronglyMeasurable (fun s ↦ Φ (t, s)) volume := by
        dsimp only [Φ]
        exact ((hK_c.measurable.mul (measurable_const (a := f₀ t))).mul
          (hg₀_m.comp (measurable_id.const_sub t))).aestronglyMeasurable
      have hg_s : Integrable (fun s ↦ CK * ‖f₀ t‖ * ‖g₀ (t - s)‖) volume :=
        ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
          (measurableEmbedding_subLeft t) |>.mpr hg₀_int.norm).const_mul (CK * ‖f₀ t‖)
      refine Integrable.mono' hg_s hmeas_s (ae_of_all _ fun s ↦ ?_)
      simp only [Φ, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hK_bdd s) (norm_nonneg _)) (norm_nonneg _)
    · let Ig : ℝ := ∫ u, ‖g₀ u‖ ∂volume
      refine Integrable.mono' ((hf₀_int.norm.const_mul CK).mul_const Ig)
        hΦ_meas.norm.integral_prod_right' (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hg_s : Integrable (fun s ↦ CK * ‖f₀ t‖ * ‖g₀ (t - s)‖) volume :=
        ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
          (measurableEmbedding_subLeft t) |>.mpr hg₀_int.norm).const_mul (CK * ‖f₀ t‖)
      calc ∫ s, ‖Φ (t, s)‖ ∂volume
          ≤ ∫ s, CK * ‖f₀ t‖ * ‖g₀ (t - s)‖ ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hg_s
              (ae_of_all _ fun s ↦ ?_)
            simp only [Φ, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hK_bdd s) (norm_nonneg _)) (norm_nonneg _)
        _ = CK * ‖f₀ t‖ * Ig := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun u ↦ ‖g₀ u‖) volume t]
  have hLHS : ∫ t, f t * bwdTimeMoll ρ g t ∂volume =
      ∫ p : ℝ × ℝ, Φ p ∂(volume.prod volume) := by
    rw [integral_prod _ hΦ_int]
    refine integral_congr_ae ?_
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with t ht
    have hcon : (fun s ↦ K s * g (t - s)) =ᵐ[volume] fun s ↦ K s * g₀ (t - s) :=
      ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
        hg.aestronglyMeasurable.ae_eq_mk).mono fun s hs ↦ by dsimp only; rw [hs]
    have hbm : bwdTimeMoll ρ g t = ∫ s, K s * g₀ (t - s) ∂volume := by
      simp only [bwdTimeMoll, K, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact integral_congr_ae hcon
    rw [hbm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [Φ, ht]; ring
  have hswap : ∫ p : ℝ × ℝ, Φ p ∂(volume.prod volume) =
      ∫ s, K s * ∫ t, f₀ t * g₀ (t - s) ∂volume ∂volume := by
    rw [integral_prod_symm _ hΦ_int]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [Φ]; ring)
  have hshift : ∀ s : ℝ, ∫ t, f₀ t * g₀ (t - s) ∂volume =
      ∫ t, f₀ (t + s) * g₀ t ∂volume := fun s ↦ by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun t ↦ f₀ t * g₀ (t - s)) s).symm
  have hneg : ∫ s, K s * ∫ t, f₀ t * g₀ (t - s) ∂volume ∂volume =
      ∫ s, fwdTimeKernel ρ s * ∫ t, f₀ (t - s) * g₀ t ∂volume ∂volume := by
    simp_rw [hshift]
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp [K, bwdTimeKernel_neg, sub_eq_add_neg]
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ fwdTimeKernel ρ p.2 * f₀ (p.1 - p.2) * g₀ p.1
  have hΨ_int : Integrable Ψ (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2)) (volume.prod volume)
        (volume.prod volume) :=
      (MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)
    have hΨ_m : AEStronglyMeasurable Ψ (volume.prod volume) :=
      ((((contDiff_fwdTimeKernel ρ).continuous.measurable.comp measurable_snd).mul
        (hf₀_m.comp (measurable_fst.sub measurable_snd))).mul
        (hg₀_m.comp measurable_fst)).aestronglyMeasurable
    rw [integrable_prod_iff hΨ_m]
    constructor
    · refine ae_of_all _ fun t ↦ ?_
      have hf_s : Integrable (fun s ↦ CK * ‖g₀ t‖ * ‖f₀ (t - s)‖) volume :=
        ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
          (measurableEmbedding_subLeft t) |>.mpr hf₀_int.norm).const_mul (CK * ‖g₀ t‖)
      have hmeas_s : AEStronglyMeasurable (fun s ↦ Ψ (t, s)) volume := by
        dsimp only [Ψ]
        exact ((((contDiff_fwdTimeKernel ρ).continuous.measurable.mul
          (hf₀_m.comp (measurable_id.const_sub t))).mul
          (measurable_const (a := g₀ t)))).aestronglyMeasurable
      refine Integrable.mono' hf_s hmeas_s (ae_of_all _ fun s ↦ ?_)
      simp only [Ψ, norm_mul]
      have hfs : ‖fwdTimeKernel ρ s‖ ≤ CK := by
        simpa [K, bwdTimeKernel_neg] using hK_bdd (-s)
      calc ‖fwdTimeKernel ρ s‖ * ‖f₀ (t - s)‖ * ‖g₀ t‖
          ≤ CK * ‖f₀ (t - s)‖ * ‖g₀ t‖ := by gcongr
        _ = CK * ‖g₀ t‖ * ‖f₀ (t - s)‖ := by ring
    · let If : ℝ := ∫ u, ‖f₀ u‖ ∂volume
      refine Integrable.mono' ((hg₀_int.norm.const_mul CK).mul_const If)
        hΨ_m.norm.integral_prod_right' (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hf_s : Integrable (fun s ↦ CK * ‖g₀ t‖ * ‖f₀ (t - s)‖) volume :=
        ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
          (measurableEmbedding_subLeft t) |>.mpr hf₀_int.norm).const_mul (CK * ‖g₀ t‖)
      calc ∫ s, ‖Ψ (t, s)‖ ∂volume
          ≤ ∫ s, CK * ‖g₀ t‖ * ‖f₀ (t - s)‖ ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hf_s
              (ae_of_all _ fun s ↦ ?_)
            simp only [Ψ, norm_mul]
            have hfs : ‖fwdTimeKernel ρ s‖ ≤ CK := by
              simpa [K, bwdTimeKernel_neg] using hK_bdd (-s)
            calc ‖fwdTimeKernel ρ s‖ * ‖f₀ (t - s)‖ * ‖g₀ t‖
                ≤ CK * ‖f₀ (t - s)‖ * ‖g₀ t‖ := by gcongr
              _ = CK * ‖g₀ t‖ * ‖f₀ (t - s)‖ := by ring
        _ = CK * ‖g₀ t‖ * If := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun u ↦ ‖f₀ u‖) volume t]
  have hRHS : ∫ s, fwdTimeKernel ρ s * ∫ t, f₀ (t - s) * g₀ t ∂volume ∂volume =
      ∫ t, fwdTimeMoll ρ f t * g t ∂volume := by
    have hsw : ∫ s, fwdTimeKernel ρ s * ∫ t, f₀ (t - s) * g₀ t ∂volume ∂volume =
        ∫ p : ℝ × ℝ, Ψ p ∂(volume.prod volume) := by
      rw [integral_prod_symm _ hΨ_int]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [Ψ]; ring)
    rw [hsw, integral_prod _ hΨ_int]
    refine integral_congr_ae ?_
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk] with t ht
    have hcon : (fun s ↦ fwdTimeKernel ρ s * f (t - s)) =ᵐ[volume]
        fun s ↦ fwdTimeKernel ρ s * f₀ (t - s) :=
      ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
        hf.aestronglyMeasurable.ae_eq_mk).mono fun s hs ↦ by dsimp only; rw [hs]
    have hfm : fwdTimeMoll ρ f t = ∫ s, fwdTimeKernel ρ s * f₀ (t - s) ∂volume := by
      simp only [fwdTimeMoll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact integral_congr_ae hcon
    rw [hfm, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [Ψ, g₀]; rw [ht]
  exact hLHS.trans (hswap.trans (hneg.trans hRHS))

/-- Boundary vanishing on `t ≤ 0` for `fwdTimeMoll ρ` when `f` vanishes on `(-∞, 0]`. -/
theorem fwdTimeMoll_eq_zero_of_le_zero {ρ : ℝ} (hρ : 0 < ρ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (hf : ∀ s ≤ 0, f s = 0)
    {t : ℝ} (ht : t ≤ 0) : fwdTimeMoll ρ f t = 0 := by
  simp only [fwdTimeMoll, convolution_def, ContinuousLinearMap.lsmul_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hs : s ≤ 0
  · rw [fwdTimeKernel_eq_zero_of_notMem_Ioo hρ (fun h ↦ hs.not_gt h.1), zero_smul]
  · push Not at hs
    rw [hf (t - s) (by linarith), smul_zero]

/-- Boundary vanishing on `t ≥ T` for `bwdTimeMoll ρ` when `f` vanishes on `[T, ∞)`. -/
theorem bwdTimeMoll_eq_zero_of_ge {T ρ : ℝ} (hρ : 0 < ρ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (hf : ∀ s, T ≤ s → f s = 0)
    {t : ℝ} (ht : T ≤ t) : bwdTimeMoll ρ f t = 0 := by
  simp only [bwdTimeMoll, convolution_def, ContinuousLinearMap.lsmul_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hs : 0 ≤ s
  · rw [bwdTimeKernel_eq_zero_of_notMem_Ioo hρ (fun h ↦ hs.not_gt h.2), zero_smul]
  · push Not at hs
    rw [hf (t - s) (by linarith), smul_zero]

theorem fwdTimeMoll_zeroExtIoo_eq_zero_of_le_zero {T ρ : ℝ} (hρ : 0 < ρ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) {t : ℝ} (ht : t ≤ 0) :
    fwdTimeMoll ρ (zeroExtIoo T f) t = 0 :=
  fwdTimeMoll_eq_zero_of_le_zero hρ (fun _ hs ↦ zeroExtIoo_eq_zero fun h ↦ hs.not_gt h.1) ht

theorem bwdTimeMoll_zeroExtIoo_eq_zero_of_ge {T ρ : ℝ} (hρ : 0 < ρ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) {t : ℝ} (ht : T ≤ t) :
    bwdTimeMoll ρ (zeroExtIoo T f) t = 0 :=
  bwdTimeMoll_eq_zero_of_ge hρ (fun _ hs ↦ zeroExtIoo_eq_zero fun h ↦ hs.not_gt h.2) ht

theorem fwdTimeMoll_double_zeroExtIoo_eq_zero_of_le_zero {T ρ : ℝ} (hρ : 0 < ρ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) {t : ℝ} (ht : t ≤ 0) :
    fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo T f)) t = 0 :=
  fwdTimeMoll_eq_zero_of_le_zero hρ
    (fun _ hs ↦ fwdTimeMoll_zeroExtIoo_eq_zero_of_le_zero hρ f hs) ht

theorem bwdTimeMoll_double_zeroExtIoo_eq_zero_of_ge {T ρ : ℝ} (hρ : 0 < ρ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) {t : ℝ} (ht : T ≤ t) :
    bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T f)) t = 0 :=
  bwdTimeMoll_eq_zero_of_ge hρ
    (fun _ hs ↦ bwdTimeMoll_zeroExtIoo_eq_zero_of_ge hρ f hs) ht

/-- Young's `L^p(ℝ)` contraction (`≤ 1`) for `fwdTimeMoll`. -/
theorem eLpNorm_fwdTimeMoll_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fwdTimeMoll ρ f) p volume ≤ eLpNorm f p volume := by
  calc eLpNorm (fwdTimeMoll ρ f) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (fwdTimeKernel ρ) 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
          (integrable_fwdTimeKernel hρ).aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_lsmul_le)
        · exact (eLpNorm_one_fwdTimeKernel hρ).le
    _ = eLpNorm f p volume := by simp

/-- Young's `L^p(ℝ)` contraction (`≤ 1`) for `bwdTimeMoll`. -/
theorem eLpNorm_bwdTimeMoll_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (bwdTimeMoll ρ f) p volume ≤ eLpNorm f p volume := by
  calc eLpNorm (bwdTimeMoll ρ f) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (bwdTimeKernel ρ) 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
          (integrable_bwdTimeKernel hρ).aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_lsmul_le)
        · exact (eLpNorm_one_bwdTimeKernel hρ).le
    _ = eLpNorm f p volume := by simp

/-- Shared strong `L^p(ℝ)` convergence helper for compactly supported positive unit-integral
1D time kernels (`1 ≤ p < ∞`). -/
private lemma tendsto_timeKernel_convolution_eLpNorm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (K : ℝ → ℝ → ℝ) (hKc : ∀ ρ, 0 < ρ → Continuous (K ρ))
    (hKhcs : ∀ ρ, 0 < ρ → HasCompactSupport (K ρ))
    (hKnn : ∀ ρ, 0 < ρ → ∀ s, 0 ≤ K ρ s) (hKi : ∀ ρ, 0 < ρ → ∫ s, K ρ s ∂volume = 1)
    (hKs : ∀ ρ, 0 < ρ → ∀ s, s ∉ ball (0 : ℝ) ρ → K ρ s = 0) {f : ℝ → F}
    (hf : MemLp f p volume) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      eLpNorm ((K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) p volume ≤ ε := by
  intro ε hε
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  set r := p.toReal
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable hp
  have : Fact (1 ≤ p) := ⟨hp⟩
  have htr : Continuous fun h : ℝ ↦ (volume : Measure ℝ).translateLp p h (hf.toLp f) :=
    Measure.continuous_translateLp hp_top (hf.toLp f)
  let εr : ℝ := if ε = ∞ then 1 else min 1 (ε.toReal / 2)
  have hεr_pos : 0 < εr := by
    by_cases htop : ε = ∞
    · simp [εr, htop]
    · simp only [εr, htop, ↓reduceIte, lt_min_iff, zero_lt_one, true_and]
      exact half_pos (ENNReal.toReal_pos hε.ne' htop)
  have hεr_le : ENNReal.ofReal εr ≤ ε := by
    by_cases htop : ε = ∞
    · simp [εr, htop]
    · simp only [εr, htop, ↓reduceIte]
      calc ENNReal.ofReal (min 1 (ε.toReal / 2)) ≤ ENNReal.ofReal (ε.toReal / 2) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = ε := ENNReal.ofReal_toReal htop
  obtain ⟨ρ₀, hρ₀, hcont⟩ := Metric.continuous_iff.mp htr 0 εr hεr_pos
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ_lt ↦ ?_⟩
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let G : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ‖K ρ s‖ₑ * ‖f₀ t - f₀ (t - s)‖ₑ
  have hG_m : AEMeasurable (Function.uncurry G) (volume.prod volume) :=
    (((hKc ρ hρ).measurable.eNorm.comp measurable_snd).mul
      ((hf₀_sm.comp_measurable measurable_fst).sub
        (hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd))).eNorm).aemeasurable
  have hKm : AEStronglyMeasurable ((K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f)
      volume :=
    (((hKhcs ρ hρ).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hKc ρ hρ) hf_loc).aestronglyMeasurable).sub hf.aestronglyMeasurable
  have hpt : ∀ᵐ t ∂volume, ‖((K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) t‖ₑ ≤
      ∫⁻ s, G t s ∂volume := by
    filter_upwards [hf_ae] with t ht
    have hin := enorm_sub_convolution_lsmul_le (hKc ρ hρ) (hKhcs ρ hρ) (hKi ρ hρ) hf_loc t
    have hchg : ∫⁻ w, ‖K ρ (t - w)‖ₑ * ‖f t - f w‖ₑ ∂volume =
        ∫⁻ s, G t s ∂volume := by
      have hmp : MeasurePreserving (fun s ↦ t - s) volume volume :=
        Measure.measurePreserving_sub_left volume t
      have hm_y : Measurable fun w ↦ ‖K ρ (t - w)‖ₑ * ‖f₀ t - f₀ w‖ₑ :=
        ((hKc ρ hρ).measurable.comp (measurable_const.sub measurable_id)).eNorm.mul
          (stronglyMeasurable_const.sub hf₀_sm).eNorm
      have hae1 : (fun w ↦ ‖K ρ (t - w)‖ₑ * ‖f t - f w‖ₑ) =ᵐ[volume]
          fun w ↦ ‖K ρ (t - w)‖ₑ * ‖f₀ t - f₀ w‖ₑ :=
        hf_ae.mono fun w hw ↦ by dsimp only; rw [ht, hw]
      have hae2 : (fun s ↦ ‖K ρ s‖ₑ * ‖f₀ t - f₀ (t - s)‖ₑ) =ᵐ[volume]
          fun s ↦ G t s := ae_of_all _ fun _ ↦ rfl
      rw [lintegral_congr_ae hae1, ← hmp.lintegral_comp hm_y]
      simp [G, sub_sub_cancel]
    calc ‖((K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) t‖ₑ
        = ‖f t - (K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) t‖ₑ := by
          rw [Pi.sub_apply, ← ofReal_norm, ← ofReal_norm, norm_sub_rev]
      _ ≤ ∫⁻ w, ‖K ρ (t - w)‖ₑ * ‖f t - f w‖ₑ ∂volume := hin
      _ = ∫⁻ s, G t s ∂volume := hchg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hKm]
  have hstep1 : ∫⁻ t, ‖((K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) t‖ₑ ^ r ∂volume ≤
      ∫⁻ t, (∫⁻ s, G t s ∂volume) ^ r ∂volume :=
    lintegral_mono_ae (hpt.mono fun t ht ↦ ENNReal.rpow_le_rpow ht hr0.le)
  have hmink : (∫⁻ t, (∫⁻ s, G t s ∂volume) ^ r ∂volume) ^ (1 / r) ≤
      ∫⁻ s, (∫⁻ t, G t s ^ r ∂volume) ^ (1 / r) ∂volume :=
    TauCeti.lintegral_Lp_lintegral_le hG_m hr
  have hcol_le : ∀ s : ℝ, (∫⁻ t, G t s ^ r ∂volume) ^ (1 / r) ≤
      ‖K ρ s‖ₑ * ENNReal.ofReal εr := fun s ↦ by
    by_cases hs : s ∈ ball (0 : ℝ) ρ
    · have hs_n : ‖-s‖ < ρ₀ := by
        simpa [dist_zero_right, norm_neg] using (Metric.mem_ball.mp hs).trans hρ_lt
      have htr_s : eLpNorm (fun t ↦ f (t + (-s)) - f t) p volume ≤ ENNReal.ofReal εr := by
        have heq_tr : eLpNorm (fun t ↦ f (t + (-s)) - f t) p volume =
            ‖(volume : Measure ℝ).translateLp p (-s) (hf.toLp f) - hf.toLp f‖ₑ := by
          rw [Measure.enorm_translateLp_sub (-s) (hf.toLp f)]
          have hmp := (measurePreserving_add_right volume (-s)).quasiMeasurePreserving
          have hae : (fun t ↦ (hf.toLp f) (t + (-s)) - (hf.toLp f) t) =ᵐ[volume]
              fun t ↦ f (t + (-s)) - f t := by
            filter_upwards [hmp.ae hf.coeFn_toLp, hf.coeFn_toLp] with t ht1 ht2
            rw [ht1, ht2]
          exact (eLpNorm_congr_ae hae).symm
        rw [heq_tr, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlt := hcont (-s) (by simpa [dist_zero_right] using hs_n)
        simpa [dist_eq_norm, Measure.translateLp_zero] using hlt.le
      have hsub_ae : (fun t ↦ G t s ^ r) =ᵐ[volume]
          fun t ↦ ‖K ρ s‖ₑ ^ r * ‖f (t + (-s)) - f t‖ₑ ^ r := by
        have hmp := (measurePreserving_add_right volume (-s)).quasiMeasurePreserving
        filter_upwards [hf_ae, hmp.ae hf_ae] with t ht ht2
        simp only [G]
        have hrev : ‖f t - f (t + (-s))‖ₑ = ‖f (t + (-s)) - f t‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, show t - s = t + (-s) by ring,
          ← ht, ← ht2, hrev]
      rw [lintegral_congr_ae hsub_ae]
      have hm_f : AEMeasurable (fun t ↦ ‖f (t + (-s)) - f t‖ₑ ^ r) volume :=
        (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (-s)).quasiMeasurePreserving).sub
          hf.aestronglyMeasurable).eNorm).pow_const r
      rw [lintegral_const_mul'' _ hm_f, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      calc ‖K ρ s‖ₑ * (∫⁻ t, ‖f (t + (-s)) - f t‖ₑ ^ r ∂volume) ^ (1 / r)
          = ‖K ρ s‖ₑ * eLpNorm (fun t ↦ f (t + (-s)) - f t) p volume := by
            have hm_tr : AEStronglyMeasurable (fun t ↦ f (t + (-s)) - f t) volume :=
              (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
                (measurePreserving_add_right volume (-s)).quasiMeasurePreserving).sub
                hf.aestronglyMeasurable
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_tr]
        _ ≤ ‖K ρ s‖ₑ * ENNReal.ofReal εr := by gcongr
    · have hzero : ∫⁻ t, G t s ^ r ∂volume = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t ↦ ?_)
        change G t s ^ r = 0
        simp only [G, hKs ρ hρ s hs, eNorm_zero, zero_mul, ENNReal.zero_rpow_of_pos hr0]
      rw [hzero, one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr0)]
      exact bot_le
  have hK_int : Integrable (K ρ) volume :=
    (hKc ρ hρ).integrable_of_hasCompactSupport (hKhcs ρ hρ)
  have hK_lint : ∫⁻ s, ‖K ρ s‖ₑ ∂volume = 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hK_int]
    have hnorm : (fun s ↦ ‖K ρ s‖) = K ρ := funext fun s ↦ Real.norm_of_nonneg (hKnn ρ hρ s)
    rw [hnorm, hKi ρ hρ, ENNReal.ofReal_one]
  calc (∫⁻ t, ‖((K ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) t‖ₑ ^ r ∂volume) ^ (1 / r)
      ≤ (∫⁻ t, (∫⁻ s, G t s ∂volume) ^ r ∂volume) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hstep1 (by positivity)
    _ ≤ ∫⁻ s, (∫⁻ t, G t s ^ r ∂volume) ^ (1 / r) ∂volume := hmink
    _ ≤ ∫⁻ s, ‖K ρ s‖ₑ * ENNReal.ofReal εr ∂volume := lintegral_mono hcol_le
    _ = (∫⁻ s, ‖K ρ s‖ₑ ∂volume) * ENNReal.ofReal εr :=
        lintegral_mul_const'' _ (hKc ρ hρ).measurable.eNorm.aemeasurable
    _ = ENNReal.ofReal εr := by rw [hK_lint, one_mul]
    _ ≤ ε := hεr_le

/-- Strong `L^p(ℝ)` convergence `fwdTimeMoll ρ f → f` as `ρ → 0+` (`1 ≤ p < ∞`). -/
theorem tendsto_fwdTimeMoll_eLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → F}
    (hf : MemLp f p volume) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      eLpNorm (fwdTimeMoll ρ f - f) p volume ≤ ε :=
  tendsto_timeKernel_convolution_eLpNorm hp hp_top fwdTimeKernel
    (fun ρ _ ↦ (contDiff_fwdTimeKernel ρ).continuous)
    (fun ρ hρ ↦ hasCompactSupport_fwdTimeKernel hρ)
    (fun ρ hρ ↦ fwdTimeKernel_nonneg hρ)
    (fun ρ hρ ↦ integral_fwdTimeKernel hρ)
    (fun ρ hρ s hs ↦ fwdTimeKernel_eq_zero_of_notMem_Ioo hρ fun ⟨h1, h2⟩ ↦ hs (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, h2⟩))
    hf

/-- Strong `L^p(ℝ)` convergence `bwdTimeMoll ρ f → f` as `ρ → 0+` (`1 ≤ p < ∞`). -/
theorem tendsto_bwdTimeMoll_eLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → F}
    (hf : MemLp f p volume) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      eLpNorm (bwdTimeMoll ρ f - f) p volume ≤ ε :=
  tendsto_timeKernel_convolution_eLpNorm hp hp_top bwdTimeKernel
    (fun ρ _ ↦ (contDiff_bwdTimeKernel ρ).continuous)
    (fun ρ hρ ↦ hasCompactSupport_bwdTimeKernel hρ)
    (fun ρ hρ ↦ bwdTimeKernel_nonneg hρ)
    (fun ρ hρ ↦ integral_bwdTimeKernel hρ)
    (fun ρ hρ s hs ↦ bwdTimeKernel_eq_zero_of_notMem_Ioo hρ fun ⟨h1, h2⟩ ↦ hs (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact ⟨h1, by linarith⟩))
    hf

theorem contDiff_fwdTimeMoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fwdTimeMoll ρ f) :=
  (hasCompactSupport_fwdTimeKernel hρ).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_fwdTimeKernel ρ) hf

theorem contDiff_bwdTimeMoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bwdTimeMoll ρ f) :=
  (hasCompactSupport_bwdTimeKernel hρ).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_bwdTimeKernel ρ) hf

theorem deriv_fwdTimeMoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F} (hf : LocallyIntegrable f volume) :
    deriv (fwdTimeMoll ρ f) =
      deriv (fwdTimeKernel ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext t
  exact ((hasCompactSupport_fwdTimeKernel hρ).hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    ((contDiff_fwdTimeKernel ρ).of_le (WithTop.coe_le_coe.mpr le_top)) hf t).deriv

theorem deriv_bwdTimeMoll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F} (hf : LocallyIntegrable f volume) :
    deriv (bwdTimeMoll ρ f) =
      deriv (bwdTimeKernel ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext t
  exact ((hasCompactSupport_bwdTimeKernel hρ).hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    ((contDiff_bwdTimeKernel ρ).of_le (WithTop.coe_le_coe.mpr le_top)) hf t).deriv

/-- Fixed-`ρ` `L^p(ℝ)` derivative estimate `‖∂_t (ψ_ρ *_t f)‖_{L^p} ≤ (C / ρ) ‖f‖_{L^p}`. -/
theorem eLpNorm_deriv_fwdTimeMoll_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F}
    (hf : MemLp f p volume) :
    eLpNorm (deriv (fwdTimeMoll ρ f)) p volume ≤
      ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p volume := by
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable hp
  rw [deriv_fwdTimeMoll hρ hf_loc]
  have hd_cont : Continuous (deriv (fwdTimeKernel ρ)) :=
    (contDiff_fwdTimeKernel ρ).continuous_deriv (by simp)
  have hd_hcs : HasCompactSupport (deriv (fwdTimeKernel ρ)) :=
    (hasCompactSupport_fwdTimeKernel hρ).deriv
  have hd_int : Integrable (deriv (fwdTimeKernel ρ)) volume :=
    hd_cont.integrable_of_hasCompactSupport hd_hcs
  have hl1 : eLpNorm (deriv (fwdTimeKernel ρ)) 1 volume =
      ENNReal.ofReal (timeDerivConst / ρ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hd_int, integral_norm_deriv_fwdTimeKernel hρ]
  calc eLpNorm (deriv (fwdTimeKernel ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (deriv (fwdTimeKernel ρ)) 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ) hd_int.aestronglyMeasurable
          hf.aestronglyMeasurable hp
    _ ≤ 1 * ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p volume := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.opNorm_lsmul_le
        · exact hl1.le
    _ = ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p volume := by rw [one_mul]

/-- Fixed-`ρ` `L^p(ℝ)` derivative estimate `‖∂_t (φ_ρ *_t f)‖_{L^p} ≤ (C / ρ) ‖f‖_{L^p}`. -/
theorem eLpNorm_deriv_bwdTimeMoll_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → F}
    (hf : MemLp f p volume) :
    eLpNorm (deriv (bwdTimeMoll ρ f)) p volume ≤
      ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p volume := by
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable hp
  rw [deriv_bwdTimeMoll hρ hf_loc]
  have hd_cont : Continuous (deriv (bwdTimeKernel ρ)) :=
    (contDiff_bwdTimeKernel ρ).continuous_deriv (by simp)
  have hd_hcs : HasCompactSupport (deriv (bwdTimeKernel ρ)) :=
    (hasCompactSupport_bwdTimeKernel hρ).deriv
  have hd_int : Integrable (deriv (bwdTimeKernel ρ)) volume :=
    hd_cont.integrable_of_hasCompactSupport hd_hcs
  have hl1 : eLpNorm (deriv (bwdTimeKernel ρ)) 1 volume =
      ENNReal.ofReal (timeDerivConst / ρ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hd_int, integral_norm_deriv_bwdTimeKernel hρ]
  calc eLpNorm (deriv (bwdTimeKernel ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (deriv (bwdTimeKernel ρ)) 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ) hd_int.aestronglyMeasurable
          hf.aestronglyMeasurable hp
    _ ≤ 1 * ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p volume := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.opNorm_lsmul_le
        · exact hl1.le
    _ = ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p volume := by rw [one_mul]

/-- **1D temporal integration-by-parts cancellation** (`\eqref{eq:justrho}`):
for `f, g ∈ L¹(0, T)`, their zero extensions convolved twice with `ψ_ρ` and `φ_ρ` obey
`∫_0^T (f ∂_t (φ_ρ * φ_ρ * ḡ) + g ∂_t (ψ_ρ * ψ_ρ * f̄)) = 0`. -/
theorem integral_time_moll_ibp_cancel {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 T) volume) (hg : IntegrableOn g (Set.Ioo 0 T) volume) :
    ∫ t in Set.Ioo 0 T,
      (f t * deriv (bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T g))) t +
        g t * deriv (fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo T f))) t) = 0 := by
  have hf_ext : Integrable (zeroExtIoo T f) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hg_ext : Integrable (zeroExtIoo T g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  let u := fwdTimeMoll ρ (zeroExtIoo T f)
  let v := bwdTimeMoll ρ (zeroExtIoo T g)
  have hu_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    contDiff_fwdTimeMoll hρ hf_ext.locallyIntegrable
  have hv_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v :=
    contDiff_bwdTimeMoll hρ hg_ext.locallyIntegrable
  have hu_hcs : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := T + ρ))
      fun t ht ↦ ?_
    have hge : 0 ≤ t := by
      by_contra hlt
      exact ht (fwdTimeMoll_zeroExtIoo_eq_zero_of_le_zero hρ f (not_le.mp hlt).le)
    have hle : t ≤ T + ρ := by
      by_contra hgt
      apply ht
      simp only [u, fwdTimeMoll, convolution_def, ContinuousLinearMap.lsmul_apply]
      refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only [Pi.zero_apply]
      by_cases hs : s < ρ
      · rw [zeroExtIoo_eq_zero (fun h ↦ hgt (by linarith [h.2])), smul_zero]
      · rw [fwdTimeKernel_eq_zero_of_notMem_Ioo hρ (fun h ↦ hs h.2), zero_smul]
    exact ⟨hge, hle⟩
  have hv_hcs : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ρ) (b := T))
      fun t ht ↦ ?_
    have hle : t ≤ T := by
      by_contra hgt
      exact ht (bwdTimeMoll_zeroExtIoo_eq_zero_of_ge hρ g (not_le.mp hgt).le)
    have hge : -ρ ≤ t := by
      by_contra hlt
      apply ht
      simp only [v, bwdTimeMoll, convolution_def, ContinuousLinearMap.lsmul_apply]
      refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only [Pi.zero_apply]
      by_cases hs : -ρ < s
      · rw [zeroExtIoo_eq_zero (fun h ↦ hlt (by linarith [h.1])), smul_zero]
      · rw [bwdTimeKernel_eq_zero_of_notMem_Ioo hρ (fun h ↦ hs h.1), zero_smul]
    exact ⟨hge, hle⟩
  have hdu_int : Integrable (deriv u) volume :=
    (hu_sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport hu_hcs.deriv
  have hdv_int : Integrable (deriv v) volume :=
    (hv_sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport hv_hcs.deriv
  have hdrv_u : deriv (fwdTimeMoll ρ u) = fwdTimeMoll ρ (deriv u) := by
    funext t
    exact (hu_hcs.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_fwdTimeKernel hρ).locallyIntegrable
      (hu_sm.of_le (WithTop.coe_le_coe.mpr le_top)) t).deriv
  have hdrv_v : deriv (bwdTimeMoll ρ v) = bwdTimeMoll ρ (deriv v) := by
    funext t
    exact (hv_hcs.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_bwdTimeKernel hρ).locallyIntegrable
      (hv_sm.of_le (WithTop.coe_le_coe.mpr le_top)) t).deriv
  have hu_int : Integrable u volume := hu_sm.continuous.integrable_of_hasCompactSupport hu_hcs
  have hv_int : Integrable v volume := hv_sm.continuous.integrable_of_hasCompactSupport hv_hcs
  obtain ⟨Cv, hCv⟩ := hv_sm.continuous.bounded_above_of_compact_support hv_hcs
  obtain ⟨Cu, hCu⟩ := hu_sm.continuous.bounded_above_of_compact_support hu_hcs
  have hdu_bv : Integrable (fun t ↦ v t * deriv u t) volume :=
    hdu_int.bdd_mul hv_sm.continuous.aestronglyMeasurable (ae_of_all _ hCv)
  have hdv_au : Integrable (fun t ↦ u t * deriv v t) volume :=
    hdv_int.bdd_mul hu_sm.continuous.aestronglyMeasurable (ae_of_all _ hCu)
  have hsplit : ∫ t in Set.Ioo 0 T,
      (f t * deriv (bwdTimeMoll ρ v) t + g t * deriv (fwdTimeMoll ρ u) t) =
      ∫ t, zeroExtIoo T f t * bwdTimeMoll ρ (deriv v) t ∂volume +
        ∫ t, zeroExtIoo T g t * fwdTimeMoll ρ (deriv u) t ∂volume := by
    have ha : Integrable (fun t ↦ zeroExtIoo T f t * bwdTimeMoll ρ (deriv v) t) volume := by
      have hbm_cont : Continuous (bwdTimeMoll ρ (deriv v)) :=
        (contDiff_bwdTimeMoll hρ hdv_int.locallyIntegrable).continuous
      obtain ⟨C, hC⟩ :=
        hbm_cont.bounded_above_of_compact_support
          ((hasCompactSupport_bwdTimeKernel hρ).convolution
            (ContinuousLinearMap.lsmul ℝ ℝ) hv_hcs.deriv)
      simpa only [mul_comm] using hf_ext.bdd_mul hbm_cont.aestronglyMeasurable (ae_of_all _ hC)
    have hb : Integrable (fun t ↦ zeroExtIoo T g t * fwdTimeMoll ρ (deriv u) t) volume := by
      have hfm_cont : Continuous (fwdTimeMoll ρ (deriv u)) :=
        (contDiff_fwdTimeMoll hρ hdu_int.locallyIntegrable).continuous
      obtain ⟨C, hC⟩ :=
        hfm_cont.bounded_above_of_compact_support
          ((hasCompactSupport_fwdTimeKernel hρ).convolution
            (ContinuousLinearMap.lsmul ℝ ℝ) hu_hcs.deriv)
      simpa only [mul_comm] using hg_ext.bdd_mul hfm_cont.aestronglyMeasurable (ae_of_all _ hC)
    rw [hdrv_v, hdrv_u, ← integral_add ha hb]
    have hrew : (fun t ↦ zeroExtIoo T f t * bwdTimeMoll ρ (deriv v) t +
          zeroExtIoo T g t * fwdTimeMoll ρ (deriv u) t) =
        (Set.Ioo 0 T).indicator fun t ↦ f t * bwdTimeMoll ρ (deriv v) t +
          g t * fwdTimeMoll ρ (deriv u) t := by
      ext t
      by_cases ht : t ∈ Set.Ioo 0 T
      · simp [zeroExtIoo_eq_self ht, Set.indicator_of_mem ht]
      · simp [zeroExtIoo_eq_zero ht, Set.indicator_of_notMem ht]
    rw [hrew, integral_indicator measurableSet_Ioo]
  have hIBP : ∫ t, u t * deriv v t + v t * deriv u t ∂volume = 0 := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ u s * v s)
        (deriv u t * v t + u t * deriv v t) t := fun t ↦
      (hu_sm.differentiable (by simp) t).hasDerivAt.mul
        (hv_sm.differentiable (by simp) t).hasDerivAt
    have hind : (fun t ↦ u t * deriv v t + v t * deriv u t) =
        (Set.Icc 0 T).indicator (fun t ↦ deriv (fun s ↦ u s * v s) t) := by
      ext t
      by_cases ht : t ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem ht, (hderiv t).deriv]
        ring
      · rw [Set.indicator_of_notMem ht]
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht0 | htT
        · have hu0 : u t = 0 := fwdTimeMoll_zeroExtIoo_eq_zero_of_le_zero hρ f ht0.le
          have hfeq : u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs ↦
              fwdTimeMoll_zeroExtIoo_eq_zero_of_le_zero hρ f hs.le
          have hdu0 : deriv u t = 0 := hfeq.deriv_eq.trans (deriv_const t (0 : ℝ))
          simp [hu0, hdu0]
        · have hv0 : v t = 0 := bwdTimeMoll_zeroExtIoo_eq_zero_of_ge hρ g htT.le
          have hfeq : v =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds htT) fun s hs ↦
              bwdTimeMoll_zeroExtIoo_eq_zero_of_ge hρ g hs.le
          have hdv0 : deriv v t = 0 := hfeq.deriv_eq.trans (deriv_const t (0 : ℝ))
          simp [hv0, hdv0]
    have huv_cont : Continuous (fun t ↦ deriv (fun s ↦ u s * v s) t) :=
      (hu_sm.mul hv_sm).continuous_deriv (by simp)
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hderiv t).deriv ▸ hderiv t) (huv_cont.intervalIntegrable 0 T)]
    have hu0 : u 0 = 0 := fwdTimeMoll_zeroExtIoo_eq_zero_of_le_zero hρ f le_rfl
    have hvT : v T = 0 := bwdTimeMoll_zeroExtIoo_eq_zero_of_ge hρ g le_rfl
    simp [hu0, hvT]
  have hterm2 : ∫ t, zeroExtIoo T g t * fwdTimeMoll ρ (deriv u) t ∂volume =
      ∫ t, v t * deriv u t ∂volume := by
    calc ∫ t, zeroExtIoo T g t * fwdTimeMoll ρ (deriv u) t ∂volume
        = ∫ t, fwdTimeMoll ρ (deriv u) t * zeroExtIoo T g t ∂volume :=
          integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      _ = ∫ t, deriv u t * bwdTimeMoll ρ (zeroExtIoo T g) t ∂volume :=
          (integral_mul_bwdTimeMoll_eq hρ hdu_int hg_ext).symm
      _ = ∫ t, v t * deriv u t ∂volume :=
          integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hsplit, integral_mul_bwdTimeMoll_eq hρ hf_ext hdv_int, hterm2,
    ← integral_add hdv_au hdu_bv, hIBP]

end EvolutionaryTimeMollifiers

end Papers.arxiv_2604_00681
