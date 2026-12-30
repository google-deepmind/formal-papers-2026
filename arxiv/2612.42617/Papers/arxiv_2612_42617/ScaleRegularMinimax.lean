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

public import Papers.arxiv_2612_42617.MatchingMinimax
public import Papers.arxiv_2612_42617.PolynomialWeakDirections

/-! # Matching minimax rates from scale regularity

At any spectrum where measurement noise dominates, the number of eigenvalues
at or above the noise level is sublinear in the sample size, uniformly over
the covariance class. Proportional dimension then supplies the weak directions
used in the rotation lower bound. -/

@[expose] public section

open Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2612_42617

/-- A structured rate smaller than a fixed multiple of measurement variance forces
a sublinear count. The same comparison works for minimax and fixed-instance rates. -/
theorem smallStructuredRate_eigenvalueCount_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {ν R K L t₂ : ℝ} (hK : 0 < K) (hR : 0 < R) (hσ : 0 < σsq)
    (hL : 0 ≤ L) (ht₂ : 0 < t₂)
    (hscale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂)
    (hnoise : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d ∈ spectra n,
      classStructuredRate n {d} (c n) σsq ν R < K * (c n : ℝ) →
      (eigenvalueCountAt d (c n) : ℝ) ≤ ε * n := by
  have hσ' : 0 < (σsq : ℝ) := hσ
  let t := min t₂ ((σsq : ℝ) * ε / ((L + 1) * K))
  have ht : 0 < t := lt_min ht₂ (by positivity)
  have hbudget : L * t * K ≤ (σsq : ℝ) * ε := calc
    L * t * K ≤ t * ((L + 1) * K) := by nlinarith [mul_nonneg ht.le hK.le]
    _ ≤ (σsq : ℝ) * ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let B := R^2 * t^(ν+1) / (t+t)
  have hB : 0 < B := by dsimp [B]; positivity
  filter_upwards [hscale, hnoise.eventually_le_const ht,
    hnoise.eventually_le_const (div_pos hB hK), eventually_gt_atTop (0 : ℕ)]
    with n hs hct hcB hn
  intro d hmem hsmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < (c n : ℝ) := by
    have hpos := (classStructuredRate_nonneg (n := n) (Set.singleton_nonempty d)
      (c n) σsq ν R).trans_lt hsmall
    exact pos_of_mul_pos_right hpos hK.le
  have hbias : K * (c n : ℝ) ≤ R^2 * t^(ν+1) / (t + (c n : ℝ)) := calc
    K * (c n : ℝ) ≤ B := by simpa only [mul_comm] using (le_div_iff₀ hK).mp hcB
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hvar : (σsq : ℝ) * eigenvalueCountAt d t / n < K * (c n : ℝ) := by
    by_contra! h
    exact hsmall.not_ge ((le_min hbias h).trans
      (structuredRateAt_le_classStructuredRate (Set.mem_singleton d) (c n) σsq ν R ht))
  have htransport := hs d hmem (c n) t hc hct (min_le_left ..)
  apply le_of_mul_le_mul_left (a := (σsq : ℝ) * (c n : ℝ)) _ (mul_pos hσ' hc)
  calc
    (σsq : ℝ) * (c n : ℝ) * eigenvalueCountAt d (c n)
        ≤ L * t * ((σsq : ℝ) * eigenvalueCountAt d t) := by
            simpa only [mul_assoc, mul_left_comm, mul_comm] using
              mul_le_mul_of_nonneg_left htransport hσ'.le
    _ ≤ L * t * (K * (c n : ℝ) * n) :=
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn').mp hvar).le (mul_nonneg hL ht.le)
    _ = L * t * K * ((c n : ℝ) * n) := by ring
    _ ≤ ((σsq : ℝ) * ε) * ((c n : ℝ) * n) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = (σsq : ℝ) * (c n : ℝ) * (ε * n) := by ring

/-- Uniform sublinear count on the indices and spectra where noise dominates.
For each desired count fraction, use one fixed positive comparison scale. -/
theorem noiseDominance_eigenvalueCount_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {ν R dMax L t₂ : ℝ} (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq)
    (hD : 0 ≤ dMax) (hL : 0 ≤ L) (ht₂ : 0 < t₂)
    (hbound : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ dMax)
    (hscale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂)
    (hnoise : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d ∈ spectra n,
      classStructuredRate n {d} (c n) σsq ν R < sourcePerturbationRate d (c n) ν R →
      (eigenvalueCountAt d (c n) : ℝ) ≤ ε * n := by
  let K := R^2 * dMax^(ν-1) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hcount := smallStructuredRate_eigenvalueCount_eventually (ν :=
    ν) hK hR hσ hL ht₂ hscale hnoise hε
  filter_upwards [hbound, hcount] with n hd h
  intro d hmem hdom
  apply h d hmem
  refine hdom.trans_le ((sourcePerturbationRate_le_linear d (c n) hν hD (hd d hmem)).trans ?_)
  exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (c n).val_nonneg

/-- If the noise term dominates, at least half the lower aspect-ratio bound
times the sample size is available for the weak-coordinate count. -/
theorem weakDirections_eventually_of_scaleRegularity {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {ν R dMax L t₂ φlo : ℝ} (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq)
    (hD : 0 ≤ dMax) (hL : 0 ≤ L) (ht₂ : 0 < t₂) (hφlo : 0 < φlo)
    (haspect : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n)
    (hbound : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ dMax)
    (hscale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂)
    (hnoise : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, HasWeakDirectionBound n (spectra n) (c n) σsq ν R (φlo/2) := by
  have hcounts := noiseDominance_eigenvalueCount_eventually hν hR hσ hD hL ht₂
    hbound hscale hnoise (half_pos hφlo)
  filter_upwards [hcounts, haspect, eventually_gt_atTop (0 : ℕ)] with n hcount hp hn
  intro d hd hdom
  have hdim := (le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)).mp hp
  have hsub : (Finset.univ.filter fun j => ¬ d j ≤ (c n : ℝ)) ⊆
      Finset.univ.filter fun j => (c n : ℝ) ≤ d j := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge (Finset.mem_filter.mp hj).2).le⟩
  have hstrong : ((Finset.univ.filter fun j => ¬ d j ≤ (c n : ℝ)).card : ℝ)
      ≤ (φlo/2) * n :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount d hd hdom)
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => d j ≤ (c n : ℝ))
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hreal := congrArg (fun k : ℕ => (k : ℝ)) hsum
  push_cast at hreal
  linarith only [hstrong, hreal, hdim]

/-- Theorem 4.2 for bounded, scale-regular spectra in proportional dimension.
The rate constants are uniform; the starting sample size can depend on the
sequence. The proof derives the weak-direction count from the spectral hypotheses. -/
theorem thresholdTikhonov_minimax_matching_rate_of_scaleRegularity (k : ℕ)
    {A b E L φlo φhi dMax ν R : ℝ} (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R)
    (hν : 1 ≤ ν) (hD : 0 ≤ dMax) (hφlo : 0 < φlo) (hφ : φlo ≤ φhi)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hA : 2 ≤ A) (hAφ : φhi / A < biasComparisonTolerance)
    (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ),
      (∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ dMax) →
      (∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n ∧ (dim n : ℝ) / n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∃ t₁ > 0, ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) →
      (∃ t₂ > 0, ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂) →
      (∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹) / n) atTop (𝓝 0) →
      ∀ᶠ n in atTop,
        let rate := classMatchingRate n (spectra n) (c n) σsq ν R
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        let f := thresholdTikhonov (k+1) (A * max (t n) (c n : ℝ)) (b * c n)
        let worst := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m, M, hm, hM, hmatch⟩ := thresholdTikhonov_minimax_matching_rate k σsq hσ hR hν
    (half_pos hφlo) hD (hφlo.le.trans hφ) hE hL hA hAφ hb hq
  refine ⟨m, M, hm, hM, ?_⟩
  intro dim spectra c t hbound haspect hnoise heff hscale htdef htpos htzero htlog
  obtain ⟨t₂, ht₂, hreg⟩ := hscale
  have hweak := weakDirections_eventually_of_scaleRegularity hν hR hσ hD hL ht₂ hφlo
    (haspect.mono fun _ h => h.1) hbound hreg hnoise
  exact hmatch spectra c t {
    boundedSpectra := hbound
    aspectRatio := haspect.mono fun _ h => h.2
    noiseVanishing := hnoise
    effectiveDimension := heff
    scaleRegularity := ⟨t₂, ht₂, hreg⟩
    crossover := htdef
    crossoverPositive := htpos
    crossoverVanishing := htzero
    crossoverSubexponential := htlog
    weakDirections := hweak }

end Papers.arxiv_2612_42617
