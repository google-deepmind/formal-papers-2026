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

public import Papers.arxiv_2612_42617.InstanceOrbitLower
public import Papers.arxiv_2612_42617.InstanceEstimatorRisk
public import Papers.arxiv_2612_42617.InstanceScalePower
public import Papers.arxiv_2612_42617.ScaleRegularMinimax
public import Papers.arxiv_2612_42617.PolynomialRegularity

/-! # Spectral instance optimality for every deterministic Borel filter -/

@[expose] public section

open Filter MeasureTheory Matrix
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- Uniform lower constant. When measurement error dominates, scale regularity gives
at least a fixed fraction of weak directions. The aspect ratio may oscillate. -/
theorem allSpectralInstanceRisk_eventually_lower {σ : ℝ≥0} {φ ℓ H B D E ν t₁ : ℝ}
    (hφ : 0 < φ) (hℓ : 0 < ℓ) (hσ : 0 < σ) (hE : 0 ≤ E) (ht₁ : 0 < t₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ (U*diagonal (d n)*Uᵀ) (c n) σ →
          ENNReal.ofReal (K*(classStructuredRate n {d n} (c n) σ ν 1 +
            instancePerturbationRate (d n) (θ n) (c n))) ≤
            allSpectralInstanceRisk μ (U*diagonal (d n)*Uᵀ) (rotateFeature U (θ n)) (c n) := by
  have hσr : 0 < (σ : ℝ) := hσ
  let C : ℝ := 3/2*(1+B^2/σ)
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min 1 (Real.log 2 / 64 / C)
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  let κ := min 1 (φ/2)
  have hκ : 0 < κ := lt_min zero_lt_one (half_pos hφ)
  let K := min (min ℓ 1/4) (ε/256*κ)
  have hK : 0 < K := lt_min (div_pos (lt_min hℓ zero_lt_one) (by norm_num)) (by positivity)
  refine ⟨K,hK,?_⟩
  intro p d θ c hd hD hs heff hc haspect
  have hscale : ∀ᶠ n in atTop, HasScaleRegularity {d n} (2*E) t₁ := by
    filter_upwards [hd,heff] with n hdn hef
    exact scaleRegularity_of_effectiveDimension (by simpa using hdn) hef
  have hcount := smallStructuredRate_eigenvalueCount_eventually (ν := ν) (R := 1)
    (show 0 < B^2+1 by positivity) zero_lt_one hσ (by positivity) ht₁ hscale hc (half_pos hφ)
  have hsize : ∀ᶠ n : ℕ in atTop, 4/(φ/2) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hd,hD,hs,hcount,haspect,hsize,hc.eventually_le_const
    zero_lt_one,eventually_gt_atTop 0]
    with n hdn hmax hsn hcnt hpn hsize' hc₁ hn
  intro U hU μ hμ
  let S := classStructuredRate n {d n} (c n) σ ν 1
  let W := instancePerturbationRate (d n) (θ n) (c n)
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _
  have hW : 0 ≤ W := instancePerturbationRate_nonneg (d n) hdn (θ n) (c n)
  by_cases hdom : W ≤ S
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left ..)
      (add_nonneg hS hW))).trans
      (allSpectralInstanceRisk_lower_of_latent_dominates hn (d n) hdn U hU hsn (c n) σ hμ hdom)
  have hcb : W ≤ (B^2+1)*(c n : ℝ) := calc
    W ≤ (c n : ℝ)*‖θ n‖^2 := instancePerturbationRate_le_mul_norm_sq (d n) hdn (θ n) (c n)
    _ ≤ (c n : ℝ)*B^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) hsn.norm_lt.le _) (c n).val_nonneg
    _ ≤ _ := by
      rw [mul_comm (c n : ℝ)]; exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (c n).val_nonneg
  have hcn : 0 < c n := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hWzero : W = 0 := by simp [W,hzero]
    exact hdom (hWzero ▸ hS)
  let T := Finset.univ.filter fun i => d n i ≤ (c n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hweak : φ/2*n ≤ (T.card : ℝ) := by
    have hstrong := hcnt (d n) rfl ((lt_of_not_ge hdom).trans_le hcb)
    have hsub : (Finset.univ.filter fun i => ¬ d n i ≤ (c n : ℝ)) ⊆
        Finset.univ.filter fun i => (c n : ℝ) ≤ d n i :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le⟩
    have hstrong' := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    have hparts := Finset.card_filter_add_card_filter_not (s :=
      Finset.univ) (fun i => d n i ≤ (c n : ℝ))
    rw [Finset.card_univ, Fintype.card_fin] at hparts
    have hparts' := congrArg (fun k : ℕ => (k : ℝ)) hparts
    change ((T.card + _ : ℕ) : ℝ) = _ at hparts'
    push_cast at hparts'
    unfold eigenvalueCountAt at hstrong
    linarith [(le_div_iff₀ hn').mp hpn]
  have hfour : 4 ≤ T.card := by
    have hh := (div_le_iff₀ (half_pos hφ)).mp hsize'
    exact_mod_cast (show (4 : ℝ) ≤ T.card by linarith)
  have hfrac : κ ≤ min 1 ((T.card : ℝ)/n) :=
    min_le_min_left _ ((le_div_iff₀ hn').mpr hweak)
  let β := predictiveCoefficient (diagonal (d n)) (c n) (θ n)
  let τ := gaussianResponseVariance (diagonal (d n)) (c n) (θ n) σ
  have hβ : ‖β‖^2 ≤ B^2 := by
    have hb := sourceObserved_norm_sq_le (d n) hdn hmax (c n).val_nonneg
      (ν := 1) le_rfl (θ n) hsn.norm_lt.le
    simpa [sourceObserved_eq_predictive (d n) hdn hcn, diagonalSource_one, β] using hb
  have hσle : (σ : ℝ) ≤ τ := by exact_mod_cast (show σ ≤ τ from le_add_of_nonneg_right zero_le)
  have hinfo : ε * (3/2*(1+(c n : ℝ)*‖β‖^2/(τ : ℝ))) ≤ Real.log 2/64 := by
    apply le_trans _ ((le_div_iff₀ hC).mp (min_le_right 1 (Real.log 2/64/C)))
    apply mul_le_mul_of_nonneg_left _ he.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (3/2 : ℝ))
    apply add_le_add_right
    exact div_le_div₀ (sq_nonneg B) ((mul_le_of_le_one_left (sq_nonneg _) hc₁).trans hβ) hσr hσle
  have hl := allSpectralInstanceRisk_measurement_lower hn (d n) hdn (θ n) hcn hσ hfour
    he (min_le_left ..) hinfo U hU hμ
  refine (ENNReal.ofReal_le_ofReal ?_).trans hl
  change K*(S+W) ≤ ε/128 * min 1 ((T.card : ℝ)/n) * W
  calc _ ≤ (ε/256*κ)*(S+W) := mul_le_mul_of_nonneg_right (min_le_right ..) (add_nonneg hS hW)
       _ ≤ (ε/128*κ)*W := by
         nlinarith only [mul_nonneg (mul_nonneg he.le hκ.le)
           (sub_nonneg.mpr (lt_of_not_ge hdom).le)]
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac
         (by positivity)) hW
/-- Theorem 4.3. Uniform constants precede the sequences, the
aspect ratio need only stay between positive finite bounds, and the comparator
ranges over every deterministic Borel spectral filter. -/
theorem allSpectralInstanceOptimality_of_effectiveDimension (k : ℕ) (σsq : ℝ≥0)
    {φlo φhi ℓ H B D E ν t₁ b : ℝ}
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hE : 0 ≤ E) (ht₁ : 0 < t₁)
    (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      let t := fun n => cleanCrossoverScale n {d n} 1 ν σsq
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      (∀ᶠ n in atTop, 0 < t n) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let θ' := rotateFeature U (θ n)
          let f := thresholdTikhonov (k+1) (A*max (t n) (c n : ℝ)) (b*c n)
          let rate := classStructuredRate n {d n} (c n) σsq ν 1 +
            instancePerturbationRate (d n) (θ n) (c n)
          let oracle := allSpectralInstanceRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n)
          let estimatorRisk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ estimatorRisk ∧
            estimatorRisk ≤ ENNReal.ofReal (K₂*rate) := by
  have hpos := hφ.trans_le hφs
  have htol : 0 < biasComparisonTolerance := by norm_num [biasComparisonTolerance]
  let A₀ := 2+2*φhi/biasComparisonTolerance
  have hA₀ : 2 ≤ A₀ := by
    exact le_add_of_nonneg_right (div_nonneg (by positivity) htol.le)
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA
  have hA₂ := hA₀.trans hA
  have hAp : 0 < A := by linarith
  have hhalf : φhi/A ≤ biasComparisonTolerance/2 := by
    apply (div_le_iff₀ hAp).mpr
    have hsmall : 2*φhi ≤ (A-2)*biasComparisonTolerance := by
      apply (div_le_iff₀ htol).mp
      change 2+2*φhi/biasComparisonTolerance ≤ A at hA
      linarith
    calc
      φhi = (2*φhi)/2 := by ring
      _ ≤ ((A-2)*biasComparisonTolerance)/2 := div_le_div_of_nonneg_right hsmall (by norm_num)
      _ ≤ (A*biasComparisonTolerance)/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self A (by norm_num)) htol.le) (by norm_num)
      _ = _ := by ring
  have hbudget : φhi/A < biasComparisonTolerance := hhalf.trans_lt (by linarith)
  have hgeo : φhi/(1+A) ≤ biasComparisonTolerance/2 :=
    (div_le_div_of_nonneg_left hpos.le hAp (by linarith : A ≤ 1+A)).trans hhalf
  obtain ⟨K₁,hK₁,hl⟩ := allSpectralInstanceRisk_eventually_lower (B := B) (D := D)
    (H := H) (ν := ν) hφ hℓ hσ hE ht₁
  obtain ⟨K₂,hK₂,hu⟩ := gaussian_orientedInstanceLearningRate_uniform (B := B) (D := D)
    k σsq hσ hA₂ hb hAp hE (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE)
    hpos.le hν hq hH ht₁ hbudget hgeo
  refine ⟨K₁,hK₁,K₂,hK₂,?_⟩
  intro p d θ c t hd hD hs heff ht hlim hlog hc haspect
  have hscale : ∀ᶠ n in atTop, HasScaleRegularity {d n} (2*E) t₁ := by
    filter_upwards [hd,heff] with n hn he
    exact scaleRegularity_of_effectiveDimension (by simpa using hn) he
  have hlo := hl d θ c hd hD hs heff hc (haspect.mono fun _ h => h.1)
  have hhi := hu d θ c t ht₁ (Eventually.of_forall fun _ => rfl) ht hlim hlog hc
    (haspect.mono fun _ h => h.2) heff hscale hd hD hs
  filter_upwards [hlo,hhi] with n hln hun
  intro U hU μ hμ
  exact ⟨hln U hU μ hμ, allSpectralInstanceRisk_le_filter _ _ _ _
    (measurable_thresholdTikhonov ..), hun U hU μ hμ⟩

/-- The lower source bound expresses the unrestricted oracle bound using only the spectrum. -/
theorem allSpectralInstanceRisk_spectrum_lower {σ : ℝ≥0} {φ ℓ H B D E ν t₁ : ℝ}
    (hφ : 0 < φ) (hℓ : 0 < ℓ) (hσ : 0 < σ) (hE : 0 ≤ E) (ht₁ : 0 < t₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
      (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, ∀ i, 0 ≤ d n i) → (∀ᶠ n in atTop, ∀ i, d n i ≤ D) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      (∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} E t₁) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ (U*diagonal (d n)*Uᵀ) (c n) σ →
          ENNReal.ofReal (K*(classStructuredRate n {d n} (c n) σ ν 1 +
            instancePerturbationSpectrum (d n) ν (c n))) ≤
            allSpectralInstanceRisk μ (U*diagonal (d n)*Uᵀ) (rotateFeature U (θ n)) (c n) := by
  obtain ⟨k,hk,hl⟩ := allSpectralInstanceRisk_eventually_lower (B := B) (D := D)
    (H := H) (ν := ν) hφ hℓ hσ hE ht₁
  refine ⟨k * min 1 ℓ, mul_pos hk (lt_min zero_lt_one hℓ), ?_⟩
  intro p d θ c hd hD hs heff hc hdim
  filter_upwards [hl d θ c hd hD hs heff hc hdim,hd,hs] with n hlow hn hsource
  intro V hV μ hμ
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hlow V hV μ hμ)
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hk.le; rw [mul_add]
  have hP : 0 ≤ instancePerturbationSpectrum (d n) ν (c n) :=
    Finset.sum_nonneg (fun i _ => by positivity [hn i])
  exact add_le_add (mul_le_of_le_one_left (classStructuredRate_nonneg
    (Set.singleton_nonempty _) _ _ _ _)
    (min_le_left ..)) ((mul_le_mul_of_nonneg_right (min_le_right ..) hP).trans
      (instancePerturbationRate_bounds hn hsource (c n)).1)

end Papers.arxiv_2612_42617
