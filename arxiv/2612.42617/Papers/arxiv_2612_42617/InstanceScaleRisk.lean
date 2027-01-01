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

public import Papers.arxiv_2612_42617.InstanceMeasurementLower
public import Papers.arxiv_2612_42617.InstanceScaleControl

/-! # Absorbing negligible measurement error in the fixed-instance lower bound -/

@[expose] public section

open Asymptotics Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- Along any set of sample sizes on which c/t tends to zero, the clean
crossover supplies a lower bound of order t^ν for the perturbed structured rate.
Thus a measurement term negligible at t^ν is negligible at the actual rate. -/
theorem instancePerturbationRate_isLittleO_structured {p : ℕ → ℕ}
    (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {ν : ℝ} (hν : 0 ≤ ν) {t : ℕ → ℝ} {A : Set ℕ}
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq)
    (hct : Tendsto (fun n => (c n : ℝ) / t n) (atTop ⊓ 𝓟 A) (𝓝 0))
    (hW : Tendsto (fun n => instancePerturbationRate (d n) (θ n) (c n) / (t n) ^ ν)
      (atTop ⊓ 𝓟 A) (𝓝 0)) :
    (fun n => instancePerturbationRate (d n) (θ n) (c n)) =o[atTop ⊓ 𝓟 A]
      (fun n => classStructuredRate n {d n} (c n) σsq ν 1) := by
  have htA := ht.filter_mono (inf_le_left (b := 𝓟 A))
  refine (isLittleO_of_tendsto' (htA.mono fun n htn hzero =>
    ((Real.rpow_pos_of_pos htn ν).ne' hzero).elim) hW).trans_isBigO ?_
  apply IsBigO.of_bound (2*(2 : ℝ)^(ν+1))
  filter_upwards [htA, hdef.filter_mono (inf_le_left (b := 𝓟 A)),
    hct.eventually_le_const zero_lt_one] with n htn hdefn hcn
  have hscale := crossover_clean_le_classStructuredRate (singleton_nonempty (d n)) (c n)
    σsq hν htn hdefn ((div_le_one htn).mp hcn)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg htn.le _),
    Real.norm_of_nonneg (classStructuredRate_nonneg (singleton_nonempty (d n)) (c n) σsq ν 1)]
  simpa only [one_pow, one_mul] using hscale

/-- On any indices where measurement error is negligible under the scale lemma,
the structured lower bound alone gives the full rate. This comparison requires
no spectral window, aspect ratio, or choice of cutoff. -/
theorem instanceSpectralRisk_lower_on_negligible_indices {p : ℕ → ℕ}
    (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {ν L H B : ℝ} {t : ℕ → ℝ} {A : Set ℕ}
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i)
    (hsource : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν L H B)
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq)
    (hct : Tendsto (fun n => (c n : ℝ) / t n) (atTop ⊓ 𝓟 A) (𝓝 0))
    (hW : Tendsto (fun n => instancePerturbationRate (d n) (θ n) (c n) / (t n) ^ ν)
      (atTop ⊓ 𝓟 A) (𝓝 0)) (M : ℝ≥0) (lo hi : ℝ) :
    ∀ᶠ n in atTop ⊓ 𝓟 A, ∀ (U : Covariance (p n)), U*Uᵀ = 1 →
      ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ (U*diagonal (d n)*Uᵀ) (c n) σsq →
      ENNReal.ofReal ((min L 1 / 4) *
        (classStructuredRate n {d n} (c n) σsq ν 1 + instancePerturbationRate (d n) (θ n) (c n))) ≤
        instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) (rotateFeature U (θ n)) (c n) M lo hi := by
  obtain ⟨_, hs₀⟩ := hsource.exists
  have hsmall := instancePerturbationRate_isLittleO_structured d θ c σsq
    (show 0 ≤ ν by linarith [hs₀.smoothness]) ht hdef hct hW
  filter_upwards [hsmall.bound zero_lt_one, hd.filter_mono inf_le_left,
    hsource.filter_mono inf_le_left, (eventually_gt_atTop 0).filter_mono inf_le_left]
    with n hbound hdn hsn hn
  intro U hU μ hadm
  let S := classStructuredRate n {d n} (c n) σsq ν 1
  let W := instancePerturbationRate (d n) (θ n) (c n)
  have hle : W ≤ S := by
    simpa [W, S, Real.norm_of_nonneg (instancePerturbationRate_nonneg (d n) hdn (θ n) (c n)),
      Real.norm_of_nonneg (classStructuredRate_nonneg (singleton_nonempty (d n))
        (c n) σsq ν 1)] using hbound
  have hcomp : (min L 1 / 4)*(S+W) ≤ (min L 1 / 2)*S := by
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤
      min L 1 by positivity [hsn.positiveLower])]
  exact (ENNReal.ofReal_le_ofReal hcomp).trans
    (instanceSpectralRisk_structured_lower hn (d n) hdn U hU hsn (c n) σsq hadm M lo hi)

/-- The paper's two-term fixed-instance lower bound, assuming only the remaining
Gaussian coordinate estimate on the bulk indices. The same constant works on
both regimes and on zero-noise indices. The coordinate constant a and the
window are fixed before the sample size and the infimum over filters. -/
theorem instanceSpectralRisk_eventually_lower_of_bulk_coordinateMass {p : ℕ → ℕ}
    (d : (n : ℕ) → Fin (p n) → ℝ) (θ : (n : ℕ) → Feature (p n))
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {ν L H B Ceff t₁ : ℝ} {t : ℕ → ℝ}
    (hd : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i)
    (hsource : ∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν L H B)
    (hσ : 0 < σsq) (hC : 0 ≤ Ceff) (ht₁ : 0 < t₁)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} Ceff t₁)
    (hdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hlim : Tendsto t atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    {M : ℝ≥0} {lo hi E δ a φ : ℝ} (hδ : 0 < δ) (hleft : 0 < E-δ)
    (hJ : Icc (E-δ) (E+δ) ⊆ Icc lo hi) (hr : (M : ℝ)*δ ≤ 1/4)
    (ha : 0 < a) (hφ : 0 < φ) (haspect : ∀ᶠ n in atTop, φ*n ≤ p n)
    (hcoord : ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t), ∀ i,
      a/(1 + d n i/(c n : ℝ)) ≤ ∫ X, coordinateWindowMass
        ((c n : ℝ)⁻¹ • sampleCovariance X) i (Icc (E-δ) (E+δ))
        ∂gaussianRows n (diagonal fun j => (c n : ℝ) + d n j)) :
    ∀ᶠ n in atTop, ∀ (U : Covariance (p n)), U*Uᵀ = 1 →
      ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ (U*diagonal (d n)*Uᵀ) (c n) σsq →
      ENNReal.ofReal ((min (min L 1 / 2) (min (a/16) (a*(φ/2)/(4*(E+δ)))) / 2) *
        (classStructuredRate n {d n} (c n) σsq ν 1 + instancePerturbationRate (d n) (θ n) (c n))) ≤
        instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) (rotateFeature U (θ n)) (c n) M lo hi := by
  let A := instanceBulkIndices d c t
  let S n := classStructuredRate n {d n} (c n) σsq ν 1
  let W n := instancePerturbationRate (d n) (θ n) (c n)
  let s := min L 1 / 2
  let k := min s (min (a/16) (a*(φ/2)/(4*(E+δ))))
  obtain ⟨n₀, hs₀⟩ := hsource.exists
  have hsc := instancePerturbation_scale_control d θ c σsq hd
    (hsource.mono fun n h => h.norm_lt.le) hs₀.smoothness.le hσ hC ht₁ heff hdef ht hlim hlog hc
  have hoff := instanceSpectralRisk_lower_on_negligible_indices d θ c σsq hd hsource
    ht hdef hsc.ratio hsc.measurement M lo hi
  have ht₄ := (hlim.rpow_const_nhds_zero (by norm_num : 0 < (1/4 : ℝ))).eventually_le_const
    (show 0 < φ/2 by positivity)
  filter_upwards [eventually_inf_principal.mp hcoord, eventually_inf_principal.mp hoff,
    ht₄, haspect, hd, hsource,
    eventually_gt_atTop 0] with n hmass hoffn hquarter hp hdn hsn hn
  intro U hU μ hadm
  by_cases hbulk : n ∈ A
  · have heffn := hbulk.2.2.trans
      (mul_le_mul_of_nonneg_left hquarter (Nat.cast_nonneg n))
    rw [show (n : ℝ)*(φ/2) = φ*n/2 by ring] at heffn
    exact instanceSpectralRisk_total_lower_of_coordinateMass hn (d n) hdn U hU hsn (c n) σsq
      hbulk.1 hadm hδ hleft hJ hr ha hφ hp heffn (hmass hbulk)
  · have hk : k/2 ≤ min L 1 / 4 := by
      have hkle : k ≤ s := min_le_left ..
      dsimp [s] at hkle
      linarith only [hkle]
    have hsum : 0 ≤ S n + W n := add_nonneg
      (classStructuredRate_nonneg (singleton_nonempty (d n)) (c n) σsq ν 1)
      (instancePerturbationRate_nonneg (d n) hdn (θ n) (c n))
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk hsum)).trans
      (hoffn hbulk U hU μ hadm)

end Papers.arxiv_2612_42617
