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

public import Papers.arxiv_2612_42617.GaussianBulkWindow
public import Papers.arxiv_2612_42617.InstanceScaleRisk

/-! # The two-term lower bound for locally regular spectral estimators -/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- The lower half of the paper's spectral instance optimality theorem under the Gaussian
measurement model. One positive constant works for all spectral and signal sequences
with the given source lower constant, limiting aspect ratio and filter interval.
The onset of the bound may depend on the sequence. -/
theorem instanceSpectralRisk_eventually_lower {φ L lo hi : ℝ} (M : ℝ≥0)
    (hφ : 0 < φ) (hL : 0 < L) (hU : lo < hi)
    (hlo : (1 - Real.sqrt φ) ^ 2 < lo) (hhi : hi < (1 + Real.sqrt φ) ^ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {ν H B Ceff t₁ : ℝ},
      let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν L H B) →
      0 < σsq → 0 ≤ Ceff → 0 < t₁ →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} Ceff t₁) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)),
          AdmissibleTraining μ (U*diagonal (d n)*Uᵀ) (c n) σsq →
          ENNReal.ofReal (K * (classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationRate (d n) (θ n) (c n))) ≤
            instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) (rotateFeature U (θ n)) (c n) M lo hi := by
  let E := (lo+hi)/2
  let δ := min ((hi-lo)/4) (1/(4*((M : ℝ)+1)))
  have hlo₀ : 0 < lo := (sq_nonneg _).trans_lt hlo
  have hE : 0 < E := by dsimp [E]; linarith
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hsize : δ ≤ (hi-lo)/4 := min_le_left ..
  have hleft : 0 < E-δ := by dsimp [E]; linarith
  have hJ : Icc (E-δ) (E+δ) ⊆ Icc lo hi := by
    rintro u ⟨hul, hur⟩
    dsimp [E] at hul hur
    exact ⟨by linarith, by linarith⟩
  have hr : (M : ℝ)*δ ≤ 1/4 := by
    have hlen : δ * (4*((M : ℝ)+1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  have hbulk : (1-Real.sqrt φ)^2 < E ∧ E < (1+Real.sqrt φ)^2 := by
    dsimp [E]
    constructor <;> linarith
  obtain ⟨a, ha, hwindow⟩ := gaussian_bulk_coordinateWindowMass hφ hE hδ hbulk
  let K := min (min L 1 / 2) (min (a/16) (a*((φ/2)/2)/(4*(E+δ)))) / 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro p d θ c σsq ν H B Ceff t₁ t hd hsource hσ hC ht₁ heff ht hlim hlog hc haspect
  have hdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n {d n} 1 ν σsq :=
    Eventually.of_forall fun _ => rfl
  obtain ⟨_, hs⟩ := hsource.exists
  have hsc := instancePerturbation_scale_control d θ c σsq hd
    (hsource.mono fun _ h => h.norm_lt.le) hs.smoothness.le hσ hC ht₁ heff hdef ht hlim hlog hc
  have hcoord := hwindow hsc hlim ht hd haspect
  have hp : ∀ᶠ n : ℕ in atTop, (φ/2)*(n : ℝ) ≤ (p n : ℝ) := by
    filter_upwards [haspect.eventually_const_le (show φ/2 < φ by linarith), eventually_gt_atTop 0]
      with n hn hn₀
    exact (le_div_iff₀ (by exact_mod_cast hn₀ : 0 < (n : ℝ))).mp hn
  exact instanceSpectralRisk_eventually_lower_of_bulk_coordinateMass d θ c σsq hd hsource
    hσ hC ht₁ heff hdef ht hlim hlog hc hδ hleft hJ hr ha (half_pos hφ) hp hcoord

end Papers.arxiv_2612_42617
