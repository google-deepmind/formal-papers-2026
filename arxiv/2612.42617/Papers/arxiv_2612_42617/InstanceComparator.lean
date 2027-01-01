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

public import Papers.arxiv_2612_42617.SpectralEstimator
public import Papers.arxiv_2612_42617.MinimaxModel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # The fixed-instance spectral comparator in the paper -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2612_42617

/-- Every Borel filter on the half-line has a Borel representative on the real line. -/
theorem exists_measurable_filterExtension {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ t : ℝ≥0, g t = f t :=
  ⟨fun t => f t.toNNReal, hf.comp (by fun_prop), fun t => by simp⟩

/-- Choices of extension on negative eigenvalues give exactly the same estimator. -/
theorem spectralEstimator_eq_of_eqOn_nonneg {n p : ℕ} {f g : ℝ → ℝ}
    (h : EqOn f g (Ici 0)) : spectralEstimator (n := n) (p := p) f = spectralEstimator g := by
  have hweights : spectralWeights (n := n) (p := p) f = spectralWeights g := by
    funext X
    have hsample : cfc f (sampleCovariance X) = cfc g (sampleCovariance X) := by
      apply cfc_congr
      intro t ht
      exact h (spectrum_nonneg_of_nonneg (sampleCovariance_posSemidef X).nonneg ht)
    simp only [spectralWeights, hsample]
  rw [spectralEstimator, spectralEstimator, hweights]

/-- Response of a scalar spectral filter. Sample eigenvalues are nonnegative. -/
def filterResponse (f : ℝ → ℝ) (t : ℝ) : ℝ := t * f t

/-- Real Borel representatives of the paper's finite-valued filters. At positive noise,
use the derivative within the closed measurement window, hence one-sided derivatives
at its endpoints. At zero noise the rescaled response is the constant zero, so every
Borel filter is admitted under the rescaled-window convention. -/
def locallyRegularSpectralClass (lo hi : ℝ) (M c : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | Measurable f ∧ (0 < c →
    let window := Icc ((c : ℝ) * lo) ((c : ℝ) * hi)
    ContDiffOn ℝ 1 (filterResponse f) window ∧
      ∀ t ∈ window, |derivWithin (filterResponse f) window t| ≤ (M : ℝ) / c)}

@[simp] theorem mem_locallyRegularSpectralClass_zero (lo hi : ℝ) (M : ℝ≥0) (f : ℝ → ℝ) :
    f ∈ locallyRegularSpectralClass lo hi M 0 ↔ Measurable f := by
  simp [locallyRegularSpectralClass]

/-- The inclusive threshold is strictly above the entire positive measurement window.
This establishes membership at each sample size, including the noiseless convention. -/
theorem thresholdTikhonov_mem_locallyRegularSpectralClass (q : ℕ) (r : ℝ)
    {lo hi b : ℝ} (hb : hi < b) (M c : ℝ≥0) :
    thresholdTikhonov q r (b * c) ∈ locallyRegularSpectralClass lo hi M c := by
  refine ⟨measurable_thresholdTikhonov _ _ _, ?_⟩
  intro hc
  let window := Icc ((c : ℝ) * lo) ((c : ℝ) * hi)
  have hz : EqOn (filterResponse (thresholdTikhonov q r (b * c))) (0 : ℝ → ℝ) window := by
    intro t ht
    have hlt : t < b * (c : ℝ) := by
      simpa [mul_comm b] using ht.2.trans_lt (mul_lt_mul_of_pos_left hb (show 0 < (c : ℝ) from hc))
    simp [filterResponse, thresholdTikhonov, not_le.mpr hlt]
  refine ⟨contDiffOn_const.congr hz, ?_⟩
  intro t ht
  rw [derivWithin_congr hz (hz ht)]
  simpa using (div_nonneg M.val_nonneg c.val_nonneg)

/-- The paper's prescribed cutoff lies strictly above each compact bulk interval. -/
theorem bulk_upper_lt_cutoff {hi φ φMax b : ℝ} (hφ : φ ≤ φMax)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hb : 2 * (2 + Real.sqrt φMax) ^ 2 < b) : hi < b := by
  have h₁ : (1 + Real.sqrt φ)^2 ≤ (1 + Real.sqrt φMax)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hφ]) 2
  exact hhi.trans_le (h₁.trans (by nlinarith [Real.sqrt_nonneg φMax, sq_nonneg (Real.sqrt φMax)]))

/-- Mean value bound in the paper's rescaled coordinate, uniformly in the noise level. -/
theorem rescaled_filterResponse_sub_le {f : ℝ → ℝ} {lo hi u v : ℝ} {M c : ℝ≥0}
    (hf : f ∈ locallyRegularSpectralClass lo hi M c) (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi) :
    |filterResponse f (c * u) - filterResponse f (c * v)| ≤ (M : ℝ) * |u-v| := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp only [NNReal.coe_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg M.val_nonneg (abs_nonneg _)
  obtain ⟨hC, hd⟩ := hf.2 hc
  have hscaled (x : ℝ) (hx : x ∈ Icc lo hi) :
      (c : ℝ) * x ∈ Icc ((c : ℝ) * lo) ((c : ℝ) * hi) :=
    ⟨mul_le_mul_of_nonneg_left hx.1 c.val_nonneg, mul_le_mul_of_nonneg_left hx.2 c.val_nonneg⟩
  have h := (convex_Icc ((c : ℝ)*lo) ((c : ℝ)*hi)).norm_image_sub_le_of_norm_derivWithin_le
    (hC.differentiableOn (by norm_num)) (fun x hx => by simpa only [Real.norm_eq_abs] using hd x hx)
    (hscaled v hv) (hscaled u hu)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ (c : ℝ) from c.val_nonneg),
    ← mul_assoc, div_mul_cancel₀ _ (show (c : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hc).ne')] at h
  exact h

/-- A single interval works for every comparator. On it either the squared-bias
residual or the variance response is bounded away from zero before squaring. -/
theorem filterResponse_window_dichotomy {f : ℝ → ℝ} {lo hi E δ : ℝ} {M c : ℝ≥0}
    (hf : f ∈ locallyRegularSpectralClass lo hi M c) (hδ : 0 ≤ δ)
    (hJ : Icc (E - δ) (E + δ) ⊆ Icc lo hi) (hr : (M : ℝ) * δ ≤ 1 / 4) :
    (∀ u ∈ Icc (E-δ) (E+δ), 1/4 ≤ |1 - filterResponse f (c*u)|) ∨
    (∀ u ∈ Icc (E-δ) (E+δ), 1/4 ≤ |filterResponse f (c*u)|) := by
  have hE : E ∈ Icc (E-δ) (E+δ) := ⟨by linarith, by linarith⟩
  have hdiff (u : ℝ) (hu : u ∈ Icc (E-δ) (E+δ)) :
      |filterResponse f (c*u) - filterResponse f (c*E)| ≤ 1/4 := by
    have huδ : |u-E| ≤ δ := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (rescaled_filterResponse_sub_le hf (hJ hu) (hJ hE)).trans
      ((mul_le_mul_of_nonneg_left huδ M.val_nonneg).trans hr)
  by_cases hsmall : |filterResponse f (c*E)| ≤ 1/2
  · left
    intro u hu
    have hupper := (abs_le.mp (hdiff u hu)).2
    linarith [(abs_le.mp hsmall).2, le_abs_self (1 - filterResponse f (c*u))]
  · right
    intro u hu
    by_contra! ht
    have h₁ := abs_sub_abs_le_abs_sub (filterResponse f (c*E)) (filterResponse f (c*u))
    rw [abs_sub_comm (filterResponse f (c*E))] at h₁
    linarith [hdiff u hu, lt_of_not_ge hsmall]

/-- A nondegenerate comparison window contains a fixed positive-width interval for
the dichotomy, chosen before the filter or measurement variance. -/
theorem exists_fixed_filterResponse_window {lo hi : ℝ} (hU : lo < hi) (M : ℝ≥0) :
    ∃ E δ : ℝ, 0 < δ ∧ Icc (E-δ) (E+δ) ⊆ Icc lo hi ∧
      ∀ (c : ℝ≥0) (f : ℝ → ℝ), f ∈ locallyRegularSpectralClass lo hi M c →
        (∀ u ∈ Icc (E-δ) (E+δ), 1/4 ≤ |1 - filterResponse f (c*u)|) ∨
        (∀ u ∈ Icc (E-δ) (E+δ), 1/4 ≤ |filterResponse f (c*u)|) := by
  let E := (lo+hi)/2
  let δ := min ((hi-lo)/4) (1/(4*((M : ℝ)+1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hsize : δ ≤ (hi-lo)/4 := min_le_left ..
  have hJ : Icc (E-δ) (E+δ) ⊆ Icc lo hi := by
    intro u hu
    rcases hu with ⟨hl, hr⟩
    dsimp [E] at hl hr
    exact ⟨by linarith, by linarith⟩
  have hr : (M : ℝ)*δ ≤ 1/4 := by
    have hlen : δ * (4*((M : ℝ)+1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  exact ⟨E, δ, hδ, hJ, fun _ _ hf => filterResponse_window_dichotomy hf hδ.le hJ hr⟩

/-- Infimum of learning risk over deterministic locally regular spectral filters
at this fixed covariance, signal and training law. -/
noncomputable def instanceSpectralRisk {n p : ℕ} (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (c M : ℝ≥0) (lo hi : ℝ) : ℝ≥0∞ :=
  ⨅ f : locallyRegularSpectralClass lo hi M c,
    modelLearningRisk (observedTrainingLaw μ θ) D c θ (spectralEstimator f.val)

/-- For a fixed covariance and signal the spectral oracle risk is the same for
all response laws with the stipulated conditional moments. -/
theorem instanceSpectralRisk_congr_admissible {n p : ℕ} {μ₁ μ₂ : Measure (LatentTraining n p)}
    {D : Covariance p} (hD : D.PosSemidef) {c σsq : ℝ≥0}
    (h₁ : AdmissibleTraining μ₁ D c σsq) (h₂ : AdmissibleTraining μ₂ D c σsq)
    (θ : Feature p) (M : ℝ≥0) (lo hi : ℝ) :
    instanceSpectralRisk μ₁ D θ c M lo hi = instanceSpectralRisk μ₂ D θ c M lo hi := by
  unfold instanceSpectralRisk
  apply iInf_congr
  intro f
  have hf : Measurable f.val := f.property.1
  rcases eq_zero_or_pos c with rfl | hc
  · rw [noiselessSpectralLearningRisk hD h₁ θ hf, noiselessSpectralLearningRisk hD h₂ θ hf]
  · rw [modelLearningRisk_of_pos _ _ hc, modelLearningRisk_of_pos _ _ hc,
      spectralLearningRisk hD hc h₁ θ hf, spectralLearningRisk hD hc h₂ θ hf]

theorem instanceSpectralRisk_le_thresholdTikhonov {n p : ℕ} (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (c M : ℝ≥0) {lo hi b : ℝ} (hb : hi < b)
    (q : ℕ) (r : ℝ) :
    instanceSpectralRisk μ D θ c M lo hi ≤ modelLearningRisk (observedTrainingLaw μ θ) D c θ
      (spectralEstimator (thresholdTikhonov q r (b*c))) :=
  iInf_le (fun f : locallyRegularSpectralClass lo hi M c =>
    modelLearningRisk (observedTrainingLaw μ θ) D c θ (spectralEstimator f.val))
    ⟨_, thresholdTikhonov_mem_locallyRegularSpectralClass q r hb M c⟩

end Papers.arxiv_2612_42617
