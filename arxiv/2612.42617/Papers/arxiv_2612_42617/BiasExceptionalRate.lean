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

public import Papers.arxiv_2612_42617.SourceBiasBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exponential exceptional events at a subexponential crossover scale -/

@[expose] public section

open Filter Asymptotics
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- If the inverse tuning scale grows subexponentially, an exponentially rare event
is negligible even after multiplication by fixed powers of the sample size and the
inverse tuning scale. The comparison allows any fixed power of the scale. -/
theorem exceptional_isLittleO_scale {t : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0))
    (k m a : ℝ) :
    (fun n : ℕ => (n : ℝ)^k * Real.exp (-δ*n) / (t n)^m) =o[atTop] (fun n => (t n)^a) := by
  have hnlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let slope (n : ℕ) := k * (Real.log (n : ℝ) / n) + (m+a) * (Real.log ((t n)⁻¹) / n) - δ
  have hsl : Tendsto slope atTop (𝓝 (-δ)) := by
    simpa [slope] using ((hnlog.const_mul k).add (hlog.const_mul (m+a))).sub_const δ
  have hexp := Real.tendsto_exp_atBot.comp (hsl.neg_mul_atTop (neg_lt_zero.mpr hδ)
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply isLittleO_of_tendsto' (ht.mono fun n hpos hzero =>
    ((Real.rpow_pos_of_pos hpos a).ne' hzero).elim)
  apply hexp.congr'
  filter_upwards [ht, eventually_gt_atTop 0] with n ht' hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.exp (slope n * n) = _ / (t n)^a
  rw [Real.rpow_def_of_pos hn', Real.rpow_def_of_pos ht', Real.rpow_def_of_pos ht',
    ← Real.exp_add, ← Real.exp_sub, ← Real.exp_sub]
  congr 1
  dsimp [slope]
  rw [Real.log_inv]
  field_simp [hn'.ne']
  ring

/-- A lower benchmark of order t^(ν+1) absorbs the exceptional bias and variance
contributions, including an inverse power of the regularization parameter. -/
theorem exceptional_isLittleO_of_scale_lower {t rate : ℕ → ℝ} {δ ν C : ℝ}
    (hδ : 0 < δ) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0))
    (hC : 0 < C) (hlower : ∀ᶠ n in atTop, C*(t n)^(ν+1) ≤ rate n) (k m : ℝ) :
    (fun n : ℕ => (n : ℝ)^k * Real.exp (-δ*n) / (t n)^m) =o[atTop] rate := by
  apply (exceptional_isLittleO_scale hδ ht hlog k m (ν+1)).trans_isBigO
  apply IsBigO.of_bound C⁻¹
  filter_upwards [ht, hlower] with n ht' hr
  have hp := (Real.rpow_pos_of_pos ht' (ν+1)).le
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg ((mul_nonneg hC.le hp).trans hr)]
  calc (t n)^(ν+1) = C⁻¹ * (C * (t n)^(ν+1)) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hC.le)

/-- A finite-sample lower bound for the actual supremum of the structured rate when
the clean crossover is at most one and the measurement variance is bounded. -/
theorem classStructuredRate_ge_small_crossover {n p : ℕ} {spectra : Set (Fin p → ℝ)}
    (hne : spectra.Nonempty) {t ν R : ℝ} (c σsq cMax : ℝ≥0) (hc : c ≤ cMax)
    (hν : 0 ≤ ν) (ht : 0 < t) (ht₁ : t ≤ 1)
    (htdef : t = cleanCrossoverScale n spectra R ν σsq) :
    (R^2 / ((1+(cMax : ℝ)) * (2:ℝ)^(ν+1))) * t^(ν+1) ≤
      classStructuredRate n spectra c σsq ν R := by
  have hscale := crossover_source_le_classStructuredRate hne c σsq hν ht htdef
  have htwo : 0 < (2:ℝ)^(ν+1) := by positivity
  have hden : 0 < t + c := add_pos_of_pos_of_nonneg ht c.val_nonneg
  have hle : t + (c:ℝ) ≤ 1 + (cMax:ℝ) := add_le_add ht₁ hc
  calc _ = (R^2 * t^(ν+1) / (1 + (cMax : ℝ))) / (2:ℝ)^(ν+1) := by rw [← div_div]; ring
       _ ≤ (R^2 * t^(ν+1) / (t+c)) / (2:ℝ)^(ν+1) := by
         exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
           (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)) hden hle) htwo.le
       _ ≤ _ := (div_le_iff₀ htwo).mpr (by simpa only [mul_comm] using hscale)

/-- The paper's exponential negligibility claim at the *perturbed* structured rate.
The proof allows c/t to diverge and absorbs fixed powers of n and of inverse t. -/
theorem exceptional_isLittleO_classStructuredRate {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {t : ℕ → ℝ}
    (cMax σsq : ℝ≥0) {R ν δ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hδ : 0 < δ)
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty)
    (hc : ∀ᶠ n in atTop, c n ≤ cMax)
    (htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0))
    (k m : ℝ) :
    (fun n : ℕ => (n : ℝ)^k * Real.exp (-δ*n) / (t n)^m) =o[atTop]
      (fun n => classStructuredRate n (spectra n) (c n) σsq ν R) := by
  have h₁ : ∀ᶠ n in atTop, t n < 1 := hlim.eventually_lt_const zero_lt_one
  apply exceptional_isLittleO_of_scale_lower (ν := ν) hδ ht hlog
    (show 0 < R^2 / ((1+(cMax:ℝ))*(2:ℝ)^(ν+1)) by positivity)
  filter_upwards [hne, hc, htdef, ht, h₁] with n hn hcn hdef htn hsmall
  exact classStructuredRate_ge_small_crossover hn (c n) σsq cMax hcn hν htn hsmall.le hdef

end Papers.arxiv_2612_42617
