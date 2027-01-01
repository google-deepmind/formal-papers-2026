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

public import Papers.arxiv_2612_42617.InstanceSpectralLower
public import Papers.arxiv_2612_42617.InstanceEstimatorRisk

/-! # Two-sided spectral instance optimality under measurement noise -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Strict slack at the limiting aspect ratio gives a larger finite-sample
aspect bound that still admits the same cutoff. -/
theorem exists_larger_aspect_at_cutoff {φ b : ℝ} (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ ψ > φ, 2 * (2 + Real.sqrt ψ)^2 < b := by
  have hcont : Continuous (fun x : ℝ => 2 * (2 + Real.sqrt x)^2) := by fun_prop
  exact (hcont.continuousAt.eventually_lt_const hb).exists_gt

/-- The locally regular spectral oracle and thresholded iterated Tikhonov attain
the same fixed-signal rate. The constants precede the sequences. The sufficient
cutoff here comes from the certified Gaussian weak-block estimate. -/
theorem spectralInstanceOptimality (k : ℕ) (M σsq : ℝ≥0) {φ lo hi ℓ H B D E L ν t₂ b : ℝ}
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hE : 0 ≤ E) (hL : 0 ≤ L) (ht₂ : 0 < t₂)
    (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0) {t₁ : ℝ},
      let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
      0 < t₁ → (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, HasScaleRegularity {d n} L t₂) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let θ' := rotateFeature U (θ n)
          let f := thresholdTikhonov (k+1) (A*max (t n) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationRate (d n) (θ n) (c n)
          let oracle := instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n) M lo hi
          let estimatorRisk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ estimatorRisk ∧
              estimatorRisk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨φMax, hcap, hcut⟩ := exists_larger_aspect_at_cutoff hb
  have hpos := hφ.trans hcap
  have htol : 0 < biasComparisonTolerance := by norm_num [biasComparisonTolerance]
  let A₀ := 2+2*φMax/biasComparisonTolerance
  have hA₀ : 2 ≤ A₀ := by
    exact le_add_of_nonneg_right (div_nonneg (by positivity) htol.le)
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA
  have hA₂ := hA₀.trans hA
  have hAp : 0 < A := by linarith
  have hhalf : φMax/A ≤ biasComparisonTolerance/2 := by
    apply (div_le_iff₀ hAp).mpr
    have hsmall : 2*φMax ≤ (A-2)*biasComparisonTolerance := by
      apply (div_le_iff₀ htol).mp
      change 2+2*φMax/biasComparisonTolerance ≤ A at hA
      linarith
    calc
      φMax = (2*φMax)/2 := by ring
      _ ≤ ((A-2)*biasComparisonTolerance)/2 := div_le_div_of_nonneg_right hsmall (by norm_num)
      _ ≤ (A*biasComparisonTolerance)/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self A (by norm_num)) htol.le) (by norm_num)
      _ = _ := by ring
  have hbudget : φMax/A < biasComparisonTolerance := hhalf.trans_lt (by linarith)
  have hgeo : φMax/(1+A) ≤ biasComparisonTolerance/2 :=
    (div_le_div_of_nonneg_left hpos.le hAp (by linarith : A ≤ 1+A)).trans hhalf
  obtain ⟨K₁, hK₁, hlower⟩ := instanceSpectralRisk_eventually_lower M hφ hℓ hlohi hlo hhi
  obtain ⟨K₂, hK₂, hupper⟩ := gaussian_orientedInstanceLearningRate_uniform (B := B) (D := D)
    k σsq hσ hA₂ hcut hAp hE hL hpos.le hν hq hH ht₂ hbudget hgeo
  have hhiCut : hi < b := by
    nlinarith [Real.sqrt_nonneg φ, sq_nonneg (Real.sqrt φ)]
  refine ⟨K₁, hK₁, K₂, hK₂, ?_⟩
  intro p d θ c t₁ t ht₁ hd hD hs heff hscale ht hlim hlog hc haspect
  have hl := hlower d θ c σsq hd hs hσ hE ht₁ heff ht hlim hlog hc haspect
  have hu := hupper d θ c t ht₁ (Eventually.of_forall fun _ => rfl) ht hlim hlog hc
    (haspect.eventually_le_const hcap) heff hscale hd hD hs
  filter_upwards [hl, hu] with n hln hun
  intro U hU μ hμ
  exact ⟨thresholdTikhonov_mem_locallyRegularSpectralClass _ _ hhiCut _ _,
    hln U hU μ hμ, instanceSpectralRisk_le_thresholdTikhonov _ _ _ _ _ hhiCut _ _, hun U hU μ hμ⟩

end Papers.arxiv_2612_42617
