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

public import Papers.arxiv_2612_42617.MatchingRateComparison
public import Papers.arxiv_2612_42617.ClassUpperRate

/-! # Matching minimax learning risk under measurement error -/

@[expose] public section

open Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- The lower inequality at finite sample size assumes a uniform weak-coordinate
count only when the measurement term dominates at that same spectrum. -/
theorem matching_minimax_lower_bound (ν R dMax cMax κ : ℝ) (σsq : ℝ≥0)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hσ : 0 < σsq) (hdMax : 0 ≤ dMax)
    (hcMax : 0 ≤ cMax) (hκ : 0 < κ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n p : ℕ), 0 < n → 2 ≤ κ * n →
      ∀ (spectra : Set (Fin p → ℝ)), (∀ d ∈ spectra, ∀ i, 0 ≤ d i ∧ d i ≤ dMax) →
      ∀ c : ℝ≥0, (c : ℝ) ≤ cMax → HasWeakDirectionBound n spectra c σsq ν R κ →
        ENNReal.ofReal m * classMatchingRate n spectra c σsq ν R ≤
          minimaxLearningRisk n spectra ν R c σsq := by
  obtain ⟨g, hg, hgeneral⟩ := general_minimax_lower_bound ν R dMax cMax σsq hν hR hdMax hcMax hσ
  have hfrac : 0 < min 1 (κ / 2) / 2 := div_pos (lt_min one_pos (half_pos hκ)) zero_lt_two
  refine ⟨g * (min 1 (κ / 2) / 2), mul_pos hg hfrac, ?_⟩
  intro n p hn hnκ spectra hD c hc hweak
  have hcompare := classMatchingRate_le_generalLowerRate c σsq hn hκ hnκ hν
    (fun d hd i => (hD d hd i).1) hweak
  rw [ENNReal.ofReal_mul hg.le, mul_assoc]
  exact (mul_le_mul_right hcompare _).trans (hgeneral n p hn spectra hD c hc)

/-- Asymptotic hypotheses on the sequence of allowed spectra and on the noise.
The model includes every orthogonal orientation of each spectrum. The comparison
at a single spectrum determines when the weak-coordinate count applies. -/
structure MatchingRateConditions {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
    (c : ℕ → ℝ≥0) (t : ℕ → ℝ) (σsq : ℝ≥0) (ν R dMax φ E L κ : ℝ) : Prop where
  boundedSpectra : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ dMax
  aspectRatio : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ
  noiseVanishing : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)
  effectiveDimension : ∃ t₁ > 0, ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁
  scaleRegularity : ∃ t₂ > 0, ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂
  crossover : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq
  crossoverPositive : ∀ᶠ n in atTop, 0 < t n
  crossoverVanishing : Tendsto t atTop (𝓝 0)
  crossoverSubexponential : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0)
  weakDirections : ∀ᶠ n in atTop, HasWeakDirectionBound n (spectra n) (c n) σsq ν R κ

/-- The paper's two-sided matching rate, with the specified iterated Tikhonov estimator
between the minimax risk and the upper bound. Both positive constants are
uniform over sequences satisfying the fixed class parameters. -/
theorem thresholdTikhonov_minimax_matching_rate (k : ℕ) {A b E L φ dMax κ ν R : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R) (hν : 1 ≤ ν) (hκ : 0 < κ)
    (hD : 0 ≤ dMax) (hφ : 0 ≤ φ) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hA : 2 ≤ A) (hAφ : φ / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ), MatchingRateConditions spectra c t σsq ν R dMax φ E L κ →
      ∀ᶠ n in atTop,
        let rate := classMatchingRate n (spectra n) (c n) σsq ν R
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        let f := thresholdTikhonov (k+1) (A * max (t n) (c n : ℝ)) (b * c n)
        let worst := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m, hm, hlower⟩ := matching_minimax_lower_bound ν R dMax 1
    κ σsq hν hR.le hσ hD zero_le_one hκ
  obtain ⟨M, hM, hupper⟩ := thresholdTikhonov_minimax_upper_rate (D := dMax)
    k σsq hσ hR hA hb hE hL hφ hν hq hAφ
  refine ⟨m, M, hm, hM, ?_⟩
  intro dim spectra c t h
  obtain ⟨t₁, ht₁, heff⟩ := h.effectiveDimension
  obtain ⟨t₂, ht₂, hscale⟩ := h.scaleRegularity
  have hhi := hupper spectra c t ht₁ ht₂ h.crossover h.crossoverPositive h.crossoverVanishing
    h.crossoverSubexponential h.noiseVanishing h.aspectRatio heff hscale
    (h.boundedSpectra.mono fun _ hd d hmem i => (hd d hmem i).2)
  have hnκ : ∀ᶠ n : ℕ in atTop, 2 / κ ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hhi, h.boundedSpectra, h.weakDirections, hnκ, eventually_gt_atTop 0,
    h.noiseVanishing.eventually_lt_const zero_lt_one] with n hhi' hd hw hnκ' hn hc
  exact ⟨hlower n (dim n) hn (by simpa only [mul_comm] using (div_le_iff₀ hκ).mp hnκ')
    (spectra n) hd (c n) hc.le hw, hhi'⟩

/-- The minimax rate itself has no estimator tuning parameters.
A single admissible choice of order, regularization and cutoff witnesses the upper inequality. -/
theorem minimax_matching_rate {ν R dMax φ E L κ : ℝ} (σsq : ℝ≥0)
    (hσ : 0 < σsq) (hR : 0 < R) (hν : 1 ≤ ν) (hκ : 0 < κ)
    (hD : 0 ≤ dMax) (hφ : 0 ≤ φ) (hE : 0 ≤ E) (hL : 0 ≤ L) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ), MatchingRateConditions spectra c t σsq ν R dMax φ E L κ →
      ∀ᶠ n in atTop,
        let rate := classMatchingRate n (spectra n) (c n) σsq ν R
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ ENNReal.ofReal M * rate := by
  obtain ⟨k, hk⟩ := exists_nat_ge ν
  let δ := biasComparisonTolerance
  have hδ : 0 < δ := by norm_num [δ, biasComparisonTolerance]
  let A := 2 + φ / δ
  have hA : 2 ≤ A := le_add_of_nonneg_right (div_nonneg hφ hδ.le)
  have hAφ : φ / A < δ := by
    apply (div_lt_iff₀ (by linarith : 0 < A)).2
    dsimp only [A]
    rw [mul_add, show δ * (φ / δ) = φ by field_simp]
    linarith
  have hq : ν ≤ 2 * ((k+1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨m, M, hm, hM, h⟩ := thresholdTikhonov_minimax_matching_rate
    (b := 2 * (2 + Real.sqrt φ)^2 + 1) k σsq hσ hR hν hκ hD hφ hE hL hA hAφ (by linarith) hq
  exact ⟨m, M, hm, hM, fun spectra c t hc =>
    (h spectra c t hc).mono fun _ hn => ⟨hn.1, hn.2.1.trans hn.2.2⟩⟩

end Papers.arxiv_2612_42617
