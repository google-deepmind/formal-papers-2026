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

public import Papers.arxiv_2612_42617.LatentComplexity
public import Papers.arxiv_2612_42617.SourceExpectedBias

/-!
# Covariance comparison at the measurement error scale (Lemma E.4)

The cutoff test uses the effective dimension of the observed covariance at γc.
All constants are chosen before the spectrum, its orientation and the positive
measurement variance. The two little-o estimates use the ε definition, uniformly
on the large effective dimension branch, even if the branch changes with n.
-/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The paper normalizes the latent trace by p. The upper aspect ratio bound
suffices to pass to the normalization by n in the clean crossover theorem. -/
theorem hasVanishingTrace_of_trace_div_dimension {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {φ : ℝ} (hφ : 0 < φ)
    (hp : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ)
    (htr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ spectra n,
      (∑ i, d i) / (dim n : ℝ) ≤ ε) : HasVanishingTrace spectra := by
  intro ε hε
  filter_upwards [hp, htr (ε / φ) (div_pos hε hφ)] with n hn ht
  intro d hd
  by_cases hz : dim n = 0
  · have hempty : IsEmpty (Fin (dim n)) := by rw [hz]; infer_instance
    simpa using hε.le
  have hdim : (dim n : ℝ) ≠ 0 := by exact_mod_cast hz
  calc
    (∑ i, d i) / (n : ℝ) = ((∑ i, d i) / dim n) * ((dim n : ℝ) / n) := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hdim]
    _ ≤ (ε / φ) * ((dim n : ℝ) / n) := mul_le_mul_of_nonneg_right (ht d hd) (by positivity)
    _ ≤ (ε / φ) * φ := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = ε := div_mul_cancel₀ _ hφ.ne'

/-- Ψ_D(c) for the latent covariance D. -/
noncomputable def measurementScalePsi (n : ℕ) (D : Covariance p) (γ : ℝ) (c : ℝ≥0) : ℝ :=
  effectiveDimension (observedCovariance D c) (γ * c) / n

/-- The eigenvalue expression for Ψ_D(c) in any orthonormal eigenbasis. -/
theorem measurementScalePsi_eq_sum (n : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0} (hc : 0 < c) :
    measurementScalePsi n (U * diagonal d * Uᵀ) γ c =
      (∑ i, ((c : ℝ) + d i) / ((1 + γ) * c + d i)) / n := by
  rw [measurementScalePsi, effectiveDimension_observed_oriented d hd U hU c
    (mul_pos hγ (show 0 < (c : ℝ) from hc))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul, one_mul, add_right_comm]

/-- The event in part (i) is the two-sided matrix comparison itself. -/
theorem measurementScale_sandwich {D : Covariance p} (hD : D.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0} (hc : 0 < c) (hn : 0 < n)
    (hu : 1 ≤ biasComparisonTolerance * n)
    (hsmall : measurementScalePsi n D γ c ≤ biasComparisonTolerance) :
    let K := observedCovariance D c
    let r := γ * (c : ℝ)
    1 - ENNReal.ofReal (Real.exp (-(biasComparisonTolerance * n))) ≤
      gaussianRows n K {X | (1 / 2 : ℝ) • regularizedPopulation K r ≤
        regularizedPopulation (sampleCovariance X) r ∧
        regularizedPopulation (sampleCovariance X) r ≤ (3 / 2 :
          ℝ) • regularizedPopulation K r} := by
  have hu' : biasComparisonTolerance * n = (n : ℝ) / (32 * 7200^2) := by
    rw [biasComparisonTolerance, div_mul_eq_mul_div, one_mul]
  rw [hu'] at hu ⊢
  exact regularizedSample_sandwich_highProbability gaussianEffectiveRankTail (by norm_num)
    hn (observedCovariance_posSemidef_of_nonneg hD c)
    (mul_pos hγ (show 0 < (c : ℝ) from hc)) hsmall hu

/-- Transfer an arbitrarily small bound relative to t^ν to the actual class
rate. We use the lower bound on the rate only after establishing c ≤ t. -/
private theorem ratio_sq_le_latent {spectra : Set (Fin p → ℝ)} (hne : spectra.Nonempty)
    {t R ν ε : ℝ} {c σsq : ℝ≥0} (hν : 0 ≤ ν) (hε : 0 < ε)
    (ht : 0 < t) (htdef : t = cleanCrossoverScale n spectra R ν σsq) (hc : (c : ℝ) ≤ t)
    (h : ((c : ℝ) / t) ^ 2 ≤ ε * R ^ 2 / (2 * (2 : ℝ) ^ (ν + 1)) * t ^ ν) :
    ((c : ℝ) / t)^2 ≤ ε * classStructuredRate n spectra c σsq ν R := by
  have hrate := crossover_clean_le_classStructuredRate hne c σsq hν ht htdef hc
  let L := 2 * (2 : ℝ)^(ν+1)
  have hL : 0 < L := by unfold L; positivity
  apply h.trans
  calc
    ε * R^2 / L * t^ν = ε / L * (R^2 * t^ν) := by ring
    _ ≤ ε / L * (L * classStructuredRate n spectra c σsq ν R) :=
      mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = ε * classStructuredRate n spectra c σsq ν R := by rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']

/-- Lemma E.4. The constants and the threshold in n are independent of the
covariance, basis and c. The upper aspect ratio bound is enough. The proof
works for any positive ν and does not need a rate of decay for c. Equality
at δ belongs to the probability branch. The last two inequalities express
the two uniform little-o conclusions for arbitrary ε > 0. -/
theorem measurementScaleComparison (σsq : ℝ≥0) {ν R E φ : ℝ}
    (hσ : 0 < σsq) (hν : 0 < ν) (hR : 0 < R) (hE : 0 ≤ E) (hφ : 0 < φ) :
    ∃ δ γ C : ℝ, 0 < δ ∧ 0 < γ ∧ 0 < C ∧ φ / (1 + γ) ≤ δ / 2 ∧
      ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) {D t₁ : ℝ},
      0 < t₁ →
      (∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D) →
      (∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i) →
      (∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) →
      (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∑ i, d i) / (dim n : ℝ) ≤ a) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        let t := cleanCrossoverScale n (spectra n) R ν σsq
        ∀ d ∈ spectra n, ∀ U : Covariance (dim n), U * Uᵀ = 1 → ∀ c : ℝ≥0, 0 < c →
          let D₀ := U * diagonal d * Uᵀ
          let K := observedCovariance D₀ c
          let r := γ * (c : ℝ)
          let ψ := measurementScalePsi n D₀ γ c
          (ψ ≤ δ ∧
            1 - ENNReal.ofReal (Real.exp (-(δ * n))) ≤
              gaussianRows n K {X | (1 / 2 : ℝ) • regularizedPopulation K r ≤
                regularizedPopulation (sampleCovariance X) r ∧
                regularizedPopulation (sampleCovariance X) r ≤
                  (3 / 2 : ℝ) • regularizedPopulation K r}) ∨
          (δ < ψ ∧ (c : ℝ) ≤ C * t^(ν+1) ∧ (c : ℝ) ≤ t ∧
            ((c : ℝ) / t)^2 ≤ ε * t^ν ∧
            ((c : ℝ) / t)^2 ≤ ε * classStructuredRate n (spectra n) c σsq ν R) := by
  let δ := biasComparisonTolerance
  have hδ : 0 < δ := by norm_num [δ, biasComparisonTolerance]
  let γ := 1 + 2 * φ / δ
  have hγ : 0 < γ := by unfold γ; positivity
  have hγφ : φ / (1 + γ) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + γ)).mpr
    calc
      φ = (δ/2) * (2*φ/δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold γ; linarith) (by positivity)
  let κ := R^2 * (2 : ℝ)^ν / (σsq : ℝ)
  let C := 8 * E / (γ * δ) * κ
  refine ⟨δ, γ, max 1 C, hδ, hγ, lt_max_of_lt_left zero_lt_one, hγφ, ?_⟩
  intro dim spectra D t₁ ht₁ hd hnz hp heff htr ε hε
  let t n := cleanCrossoverScale n (spectra n) R ν σsq
  have hσ' : 0 < (σsq : ℝ) := hσ
  have htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq :=
    Eventually.of_forall fun _ => rfl
  obtain ⟨ht, hlim, _⟩ := crossover_limits_of_vanishingTrace hR hν hσ' ht₁ hd hnz hp heff
    (hasVanishingTrace_of_trace_div_dimension hφ hp htr)
  -- Make all deterministic thresholds uniform before choosing the instance.
  let η n := (classEigenvalueCount (spectra n) (2 * t n) : ℝ) / n
  have hη : Tendsto η atTop (𝓝 0) :=
    cleanCrossover_countRatio_tendsto_zero htdef ht hlim hν hσ'
  have hηE : Tendsto (fun n => E * η n) atTop (𝓝 0) := by simpa using hη.const_mul E
  have ht₂ : Tendsto (fun n => 2 * t n) atTop (𝓝 0) := by simpa using hlim.const_mul 2
  have hu : ∀ᶠ n : ℕ in atTop, 1 ≤ δ * n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/δ)]
      with n hn
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hn
  let a := ε * R^2 / (2 * (2 : ℝ)^(ν+1))
  have ha : 0 < a := by unfold a; positivity
  have hsmall := highAffectedDimension_eventually_small spectra hν hσ' hγ hδ hE ht₁
    htdef ht hlim (min ε a) (lt_min hε ha)
  filter_upwards [eventually_gt_atTop 0, hu, ht, hd, hp, heff, ht₂.eventually_le_const ht₁,
    hηE.eventually_le_const (by positivity : 0 < δ/4), hsmall]
    with n hn hun htn hdn hpn heffn ht₂n hηn hsmalln
  intro _ d hmem U hU c hc
  have hd' : ∀ i, 0 ≤ d i := fun i => (hdn d hmem i).1
  rcases le_or_gt (measurementScalePsi n (U * diagonal d * Uᵀ) γ c) δ with hlo | hhi
  · have hD : (U * diagonal d * Uᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_diagonal_iff.mpr hd').mul_mul_conjTranspose_same U
    exact Or.inl ⟨hlo, measurementScale_sandwich hD hγ hc hn hun hlo⟩
  · have hgeo := (div_le_div_of_nonneg_right hpn (show 0 ≤ 1+γ by positivity)).trans hγφ
    have hratio := highAffectedDimension_ratio_le hmem hd' U hU hc hγ hδ htn hn
      hE heffn ht₂n hgeo hηn hhi
    have hηt : η n ≤ κ * t n ^ ν := (cleanCrossover_countRatio_lt (n := n) rfl htn hσ').le
    have hct : (c : ℝ) / t n ≤ C * t n ^ ν := hratio.trans (by
      unfold C; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hηt (by positivity))
    have hpower : (c : ℝ) ≤ max 1 C * t n ^ (ν + 1) := by
      rw [Real.rpow_add_one htn.ne', ← mul_assoc]
      exact ((div_le_iff₀ htn).mp hct).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg htn.le _)) htn.le)
    obtain ⟨hct', hs⟩ := hsmalln d hmem hd' heffn U hU c hc hgeo hhi
    have hpow := Real.rpow_nonneg htn.le ν
    refine Or.inr ⟨hhi, hpower, hct', hs.trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) hpow), ?_⟩
    exact ratio_sq_le_latent ⟨d, hmem⟩ hν.le hε htn rfl hct'
      (hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow))

end Papers.arxiv_2612_42617
