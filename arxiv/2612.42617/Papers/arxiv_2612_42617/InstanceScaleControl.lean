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

public import Papers.arxiv_2612_42617.InstanceScaleLog
public import Papers.arxiv_2612_42617.InstanceScaleDimension
public import Papers.arxiv_2612_42617.InstanceScalePower
import Papers.arxiv_2612_42617.InstanceMeasurementLower

/-! # Which sample sizes require a lower bound on bulk spectral mass? -/

@[expose] public section

open Filter Matrix Set
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

/-- The positive-noise indices satisfying both thresholds in the paper's perturbation
scale lemma. Zero measurement variance is handled on the complement. -/
def instanceBulkIndices {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
    (c : ℕ → ℝ≥0) (t : ℕ → ℝ) : Set ℕ :=
  {n | 0 < c n ∧ Real.log ((c n : ℝ)⁻¹) ≤ instanceScaleLogThreshold n (t n) ∧
    effectiveDimension (diagonal (d n)) (c n) ≤ (n : ℝ)*(t n)^(1/4 : ℝ)}

/-- The two conclusions needed on the bulk indices and the three negligible
quantities on the remaining indices. The restricted limits allow arbitrary
switching between regimes, including sample sizes with zero measurement error. -/
structure InstancePerturbationScaleControl {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
    (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (t : ℕ → ℝ) (ν : ℝ) : Prop where
  bulkCount : Tendsto (fun n => (eigenvalueCountAt (d n) ((t n)^(1/8 : ℝ) * c n) : ℝ)/n)
    (atTop ⊓ 𝓟 (instanceBulkIndices d c t)) (𝓝 0)
  bulkLog : Tendsto (fun n => Real.log ((c n : ℝ)⁻¹)/n)
    (atTop ⊓ 𝓟 (instanceBulkIndices d c t)) (𝓝 0)
  measurement : Tendsto (fun n => instancePerturbationRate (d n) (θ n) (c n)/(t n)^ν)
    (atTop ⊓ 𝓟 (instanceBulkIndices d c t)ᶜ) (𝓝 0)
  squaredRatio : Tendsto (fun n => ((c n : ℝ)/t n)^2/(t n)^ν)
    (atTop ⊓ 𝓟 (instanceBulkIndices d c t)ᶜ) (𝓝 0)
  ratio : Tendsto (fun n => (c n : ℝ)/t n)
    (atTop ⊓ 𝓟 (instanceBulkIndices d c t)ᶜ) (𝓝 0)

/-- The perturbation scale lemma at the actual unit-radius crossover.
The effective-dimension hypothesis is used at twice the crossover, and the
signal requires only an eventual bound on its norm. -/
theorem instancePerturbation_scale_control {p : ℕ → ℕ}
    (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {t : ℕ → ℝ} {ν B E t₁ : ℝ}
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) (hθ : ∀ᶠ n in atTop, ‖θ n‖ ≤ B)
    (hν : 1 ≤ ν) (hσ : 0 < σsq) (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁)
    (hdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)) :
    InstancePerturbationScaleControl d θ c t ν := by
  let A := instanceBulkIndices d c t
  have ht₈ : Tendsto (fun n => 2*(t n)^(1/8 : ℝ)) atTop (𝓝 0) := by
    simpa using (hlim.rpow_const_nhds_zero (by norm_num : 0 < (1/8 : ℝ))).const_mul 2
  have hcount : Tendsto (fun n => (eigenvalueCountAt (d n) ((t n)^(1/8 : ℝ)*c n) : ℝ)/n)
      (atTop ⊓ 𝓟 A) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
      (ht₈.mono_left inf_le_left)
    apply eventually_inf_principal.mpr
    filter_upwards [hd, ht, hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 0]
      with n hdn htn hone hn
    intro hnA
    exact instance_lowDimension_count_le (d n) hdn htn hone hnA.1 hn hnA.2.2
  have hbulkLog : Tendsto (fun n => Real.log ((c n : ℝ)⁻¹)/n) (atTop ⊓ 𝓟 A) (𝓝 0) := by
    apply squeeze_zero' _ _ ((instanceScaleLogThreshold_div_tendsto_zero
      hlog).mono_left inf_le_left)
    · apply eventually_inf_principal.mpr
      filter_upwards [hc.eventually_le_const zero_lt_one] with n hone
      intro hnA
      exact div_nonneg (Real.log_nonneg ((one_le_inv₀ (show 0 < (c n : ℝ) from hnA.1)).2 hone))
        (Nat.cast_nonneg n)
    · apply eventually_inf_principal.mpr
      exact Eventually.of_forall fun n hnA => div_le_div_of_nonneg_right hnA.2.1 (Nat.cast_nonneg n)
  obtain ⟨K, _, hhigh⟩ := instance_highDimension_eventually_scale_le d hd hν hσ hE ht₁
    hdef ht hlim heff
  have htiny := eventually_le_rpow_of_threshold_lt_log_inv ht hlim hlog (m := ν+3/4) (by linarith)
  have hpower : ∀ᶠ n in atTop ⊓ 𝓟 Aᶜ,
      0 ≤ (c n : ℝ) ∧ (c n : ℝ) ≤ max 1 K * (t n)^(ν+3/4) := by
    apply eventually_inf_principal.mpr
    filter_upwards [ht, hhigh, htiny] with n htn hdn hln
    intro hnot
    have hp := Real.rpow_nonneg htn.le (ν+3/4)
    refine ⟨(c n).val_nonneg, ?_⟩
    rcases eq_zero_or_pos (c n) with hz | hpos
    · rw [hz, NNReal.coe_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left ..)) hp
    by_cases hlg : Real.log ((c n : ℝ)⁻¹) ≤ instanceScaleLogThreshold n (t n)
    · have hdim : (n : ℝ)*(t n)^(1/4 : ℝ) < effectiveDimension (diagonal (d n)) (c n) :=
        lt_of_not_ge fun h => hnot ⟨hpos, hlg, h⟩
      exact (hdn (c n) hpos hdim).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)
    · exact (hln (c n) hpos (lt_of_not_ge hlg)).trans
        (le_mul_of_one_le_left hp (le_max_left ..))
  have hsignal : ∀ᶠ n in atTop, 0 ≤ instancePerturbationRate (d n) (θ n) (c n) ∧
      instancePerturbationRate (d n) (θ n) (c n) ≤ B^2*(c n : ℝ) := by
    filter_upwards [hd, hθ] with n hdn hnorm
    refine ⟨instancePerturbationRate_nonneg (d n) hdn (θ n) (c n), ?_⟩
    calc _ ≤ (c n : ℝ)*‖θ n‖^2 := instancePerturbationRate_le_mul_norm_sq (d n) hdn (θ n) (c n)
      _ ≤ (c n : ℝ)*B^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (norm_nonneg _) hnorm _) (c n).val_nonneg
      _ = _ := mul_comm ..
  obtain ⟨hW, hsq, hratio⟩ := instanceScalePower_limits (zero_le_one.trans (le_max_left 1 K)) hν
    (hlim.mono_left inf_le_left) (ht.filter_mono inf_le_left) hpower
      (hsignal.filter_mono inf_le_left)
  exact ⟨hcount, hbulkLog, hW, hsq, hratio⟩

end Papers.arxiv_2612_42617
