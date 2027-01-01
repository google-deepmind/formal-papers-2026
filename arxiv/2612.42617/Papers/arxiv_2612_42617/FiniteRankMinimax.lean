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

public import Papers.arxiv_2612_42617.FiniteRankRate
public import Papers.arxiv_2612_42617.SpectralRadiusComparison

/-! # Learning risk for sublinear finite rank with a spectral gap -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Sequence assumptions for the paper's finite-rank corollary. Each nonzero clean
eigenvalue lies in the same positive band and the maximal rank is bounded by K. -/
structure FiniteRankModel {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
    (c : ℕ → ℝ≥0) (a D φlo φ : ℝ) (K : ℕ) : Prop where
  aspectRatio : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ)/n ∧ (dim n : ℝ)/n ≤ φ
  noiseVanishing : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)
  nonempty : ∀ᶠ n in atTop, (spectra n).Nonempty
  spectrum : ∀ᶠ n in atTop, ∀ d ∈ spectra n,
    (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧ (∃ i, 0 < d i) ∧
    (Finset.univ.filter fun i => 0 < d i).card ≤ K

/-- The maximal positive rank may vary with the sample size.
The count at the spectral gap is the maximum over the whole class. -/
structure GrowingRankModel {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
    (c : ℕ → ℝ≥0) (a D φlo φ : ℝ) : Prop where
  aspectRatio : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ)/n ∧ (dim n : ℝ)/n ≤ φ
  noiseVanishing : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)
  nonempty : ∀ᶠ n in atTop, (spectra n).Nonempty
  spectrum : ∀ᶠ n in atTop, ∀ d ∈ spectra n,
    (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧ ∃ i, 0 < d i
  rankFraction : Tendsto (fun n : ℕ => (classEigenvalueCount (spectra n) a : ℝ)/n) atTop (𝓝 0)

theorem rankFraction_tendsto_zero_of_bounded {r : ℕ → ℕ} {K : ℕ}
    (h : ∀ᶠ n in atTop, r n ≤ K) : Tendsto (fun n : ℕ => (r n : ℝ)/n) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
  exact h.mono fun n hn => div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg n)

theorem FiniteRankModel.toGrowing {dim : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (dim n) → ℝ)}
    {c : ℕ → ℝ≥0} {a D φlo φ : ℝ} {K : ℕ} (h : FiniteRankModel S c a D φlo φ K) (ha : 0 < a) :
    GrowingRankModel S c a D φlo φ := by
  refine ⟨h.aspectRatio,h.noiseVanishing,h.nonempty,h.spectrum.mono
    (fun n hs d hd => ⟨(hs d hd).1,(hs d hd).2.1⟩),rankFraction_tendsto_zero_of_bounded (K := K) ?_⟩
  filter_upwards [h.nonempty,h.spectrum] with n hne hs
  obtain ⟨d,hd,he⟩ := (finiteRank_classCount_isGreatest ha hne (fun d hd => (hs d hd).1)).1
  exact he ▸ (hs d hd).2.2

theorem GrowingRankModel.rankBounds {dim : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (dim n) → ℝ)}
    {c : ℕ → ℝ≥0} {a D φlo φ : ℝ} (h : GrowingRankModel S c a D φlo φ) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ d ∈ S n, (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧
      (∃ i, 0 < d i) ∧ (Finset.univ.filter fun i => 0 < d i).card ≤
        classEigenvalueCount (S n) a := by
  filter_upwards [h.spectrum] with n hs d hd
  exact ⟨(hs d hd).1,(hs d hd).2, (finiteRank_count_at_gap ha (hs d hd).1).symm.le.trans
    (eigenvalueCountAt_le_class hd a)⟩

/-- The minimax learning risk itself is of order maximal rank/n + c².
Both constants are fixed before the dimension, the classes and the noise sequence. -/
theorem growingRank_minimax_rate {a D φlo φ ν R : ℝ} (σsq : ℝ≥0)
    (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      GrowingRankModel spectra c a D φlo φ →
      ∀ᶠ n in atTop,
        let rate := ENNReal.ofReal ((classEigenvalueCount (spectra n) a : ℝ)/n + (c n : ℝ)^2)
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ ENNReal.ofReal M * rate := by
  obtain ⟨l, u, hl, hu, hfunctional⟩ := growingRank_classMatchingRate σsq ha haD hν hR hσ
  obtain ⟨m, M, hm, hM, hrisk⟩ := minimax_matching_rate σsq hσ hR hν (half_pos hφlo)
    (ha.le.trans haD) (hφlo.le.trans hφ) zero_le_one zero_le_one
  refine ⟨m*l, M*u, mul_pos hm hl, mul_pos hM hu, ?_⟩
  intro dim spectra c h
  have hconditions := growingRank_matchingRateConditions ha (ha.le.trans haD) hR
    (zero_lt_one.trans_le hν) hσ hφlo h.aspectRatio h.noiseVanishing
      h.nonempty h.rankFraction (h.rankBounds ha)
  filter_upwards [hfunctional spectra c _ h.rankFraction h.noiseVanishing
    h.nonempty (h.rankBounds ha),
    hrisk spectra c _ hconditions] with n hrate hlean
  dsimp only
  rw [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_mul hM.le, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_right hrate.1 _).trans hlean.1, hlean.2.trans (mul_le_mul_right hrate.2 _)⟩

/-- With unit source radius, the clean crossover eventually equals the rank formula
used by the printed filter. The spectral count at a is the maximal positive rank. -/
theorem growingRank_unitCrossover_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0}
    {a D φlo φ ν : ℝ} {σsq : ℝ≥0}
    (ha : 0 < a) (hν : 0 < ν) (hσ : 0 < σsq) (h : GrowingRankModel spectra c a D φlo φ) :
    ∀ᶠ n in atTop, cleanCrossoverScale n (spectra n) 1 ν σsq =
      ((σsq : ℝ) * classEigenvalueCount (spectra n) a / n)^ν⁻¹ := by
  have hbase : Tendsto (fun n : ℕ => (σsq :
    ℝ)*classEigenvalueCount (spectra n) a/n) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using h.rankFraction.const_mul (σsq : ℝ)
  have hlim := hbase.rpow_const_nhds_zero (inv_pos.mpr hν)
  filter_upwards [h.nonempty, h.spectrum, hlim.eventually_le_const ha,
    eventually_gt_atTop (0 : ℕ)] with
    n hne hs hsmall hn
  obtain ⟨d,hd⟩ := hne
  obtain ⟨i,hi⟩ := (hs d hd).2
  have hpos : 0 < eigenvalueCountAt d a := by
    rw [finiteRank_count_at_gap ha (hs d hd).1]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  simpa using finiteRank_cleanCrossoverScale (R := 1) ha zero_lt_one hν
    (show 0 < (σsq : ℝ) from hσ) hn ⟨d,hd⟩ (fun e he => (hs e he).1)
    (hpos.trans_le (eigenvalueCountAt_le_class hd a)) (by simpa using hsmall)

/-- The estimator with the exact tuning printed in the growing-rank corollary
attains the rate at every fixed source radius. Apply the general upper bound at
unit radius and then transfer the risk of this same filter to the requested ball. -/
theorem growingRank_thresholdTikhonov_matching_rate (k : ℕ) {a D φlo φ A b ν R : ℝ}
    (σsq : ℝ≥0) (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq)
    (hA : 2 ≤ A) (hAφ : φ / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      GrowingRankModel spectra c a D φlo φ →
      ∀ᶠ n in atTop,
        let maxRank := (classEigenvalueCount (spectra n) a : ℝ)
        let rate := ENNReal.ofReal (maxRank/n + (c n : ℝ)^2)
        let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*maxRank/n)^ν⁻¹) (c n : ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        let worst := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m, _, hm, _, hminimax⟩ := growingRank_minimax_rate σsq ha haD hφlo hφ hν hR hσ
  obtain ⟨_, u, _, hu, hfunctional⟩ := growingRank_classMatchingRate σsq ha haD hν zero_lt_one hσ
  obtain ⟨_, M, _, hM, hunit⟩ := thresholdTikhonov_minimax_matching_rate k σsq hσ zero_lt_one hν
    (half_pos hφlo) (ha.le.trans haD) (hφlo.le.trans hφ) zero_le_one zero_le_one hA hAφ hb hq
  let scale := (max 1 R)^2
  have hscale : 0 < scale := sq_pos_of_pos (lt_max_of_lt_left zero_lt_one)
  refine ⟨m, scale*(M*u), hm, mul_pos hscale (mul_pos hM hu), ?_⟩
  intro dim spectra c h
  have hcond := growingRank_matchingRateConditions ha (ha.le.trans haD) zero_lt_one
    (zero_lt_one.trans_le hν) hσ hφlo h.aspectRatio h.noiseVanishing
      h.nonempty h.rankFraction (h.rankBounds ha)
  filter_upwards [hminimax spectra c h, hfunctional spectra c _ h.rankFraction
    h.noiseVanishing h.nonempty (h.rankBounds ha),
    hunit spectra c _ hcond, growingRank_unitCrossover_eventually ha (zero_lt_one.trans_le hν) hσ h]
    with n hlow hdet hupper heq
  dsimp only at hupper ⊢
  rw [heq] at hupper
  let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*classEigenvalueCount (spectra n) a/n)^ν⁻¹)
    (c n : ℝ)) (b*c n)
  have hf : Measurable f := measurable_thresholdTikhonov ..
  refine ⟨hlow.1, minimaxLearningRisk_le_worstLearningRisk _ _ _
    (measurable_spectralEstimator hf), ?_⟩
  have htransfer := spectral_worstLearningRisk_le_unitRadius (n := n) (spectra n) ν R (c n) σsq hf
  rw [ENNReal.ofReal_mul hscale.le, ENNReal.ofReal_mul hM.le, mul_assoc, mul_assoc]
  exact htransfer.trans (mul_le_mul_right (hupper.2.2.trans (mul_le_mul_right hdet.2 _)) _)

/-! ## Uniformly bounded rank -/

theorem finiteRank_minimax_rate {a D φlo φ ν R : ℝ} (σsq : ℝ≥0) (K : ℕ)
    (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      FiniteRankModel spectra c a D φlo φ K →
      ∀ᶠ n in atTop,
        let rate := ENNReal.ofReal ((classEigenvalueCount (spectra n) a : ℝ)/n + (c n : ℝ)^2)
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m,M,hm,hM,h⟩ := growingRank_minimax_rate σsq ha haD hφlo hφ hν hR hσ
  exact ⟨m,M,hm,hM,fun S c model => h S c (model.toGrowing ha)⟩

theorem finiteRank_unitCrossover_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0}
    {a D φlo φ ν : ℝ} {σsq : ℝ≥0} {K : ℕ}
    (ha : 0 < a) (hν : 0 < ν) (hσ : 0 < σsq) (h : FiniteRankModel spectra c a D φlo φ K) :
    ∀ᶠ n in atTop, cleanCrossoverScale n (spectra n) 1 ν σsq =
      ((σsq : ℝ) * classEigenvalueCount (spectra n) a / n)^ν⁻¹ := by
  exact growingRank_unitCrossover_eventually ha hν hσ (h.toGrowing ha)

theorem finiteRank_thresholdTikhonov_matching_rate (k K : ℕ) {a D φlo φ A b ν R : ℝ}
    (σsq : ℝ≥0) (ha : 0 < a) (haD : a ≤ D) (hφlo : 0 < φlo) (hφ : φlo ≤ φ)
    (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq)
    (hA : 2 ≤ A) (hAφ : φ / A < biasComparisonTolerance) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b)
    (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      FiniteRankModel spectra c a D φlo φ K →
      ∀ᶠ n in atTop,
        let maxRank := (classEigenvalueCount (spectra n) a : ℝ)
        let rate := ENNReal.ofReal (maxRank/n + (c n : ℝ)^2)
        let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*maxRank/n)^ν⁻¹) (c n : ℝ)) (b*c n)
        let risk := minimaxLearningRisk n (spectra n) ν R (c n) σsq
        let worst := worstLearningRisk (n := n) (spectra n) ν R (c n) σsq (spectralEstimator f)
        ENNReal.ofReal m * rate ≤ risk ∧ risk ≤ worst ∧ worst ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m,M,hm,hM,h⟩ := growingRank_thresholdTikhonov_matching_rate
    k σsq ha haD hφlo hφ hν hR hσ hA hAφ hb hq
  exact ⟨m,M,hm,hM,fun S c model => h S c (model.toGrowing ha)⟩

end Papers.arxiv_2612_42617
