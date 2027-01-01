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

public import Papers.arxiv_2612_42617.AllSpectralInstance
public import Papers.arxiv_2612_42617.SourceSumBounds
public import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # Lower bound on the latent part for each spectral estimator (Proposition F.1) -/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The fixed-instance latent functional in Section 4.2. The count includes ties.
There is no source radius factor in the first argument of the minimum. -/
noncomputable def instanceLatentRate (n : ℕ) (d : Fin p → ℝ) (c σsq : ℝ≥0) (ν : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ t : ℝ, 0 < t ∧
    v = min (t ^ (ν + 1) / (t + c)) ((σsq : ℝ) * eigenvalueCountAt d t / n)}

/-- The unit radius on a singleton spectrum in the previous certificate exactly
recovers the supremum over thresholds in the paper. -/
theorem instanceLatentRate_eq_class (n : ℕ) (d : Fin p → ℝ) (c σsq : ℝ≥0) (ν : ℝ) :
    instanceLatentRate n d c σsq ν = classStructuredRate n {d} c σsq ν 1 := by
  simp [instanceLatentRate, classStructuredRate, structuredRateAt, eigenvalueCountAt]

/-- The coefficient used in the paper is the minimum norm representative. Its energy
is unchanged if the latent signal has a component in the null space at c = 0. -/
theorem canonical_instance_energy (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (θ : Feature p) (c : ℝ≥0) (i : Fin p) :
    let β := rotateFeature Uᵀ
      (canonicalPredictiveCoefficient (U * diagonal d * Uᵀ) c (rotateFeature U θ))
    ((c : ℝ) + d i) * (β i)^2 = instanceCoordinateEnergy d θ c i := by
  dsimp only
  rw [canonicalPredictiveCoefficient_in_eigenbasis d hd U hU,
    ← observed_sq_mul_eigenvalue_eq_instanceEnergy d hd θ c i]
  rcases eq_zero_or_pos c with rfl | hc
  · simp only [canonicalPredictiveCoefficient, ite_true, noiselessCoefficient_diagonal_apply d hd,
      NNReal.coe_zero, sourceObserved_zero, diagonalSource_one]
    split_ifs with hi
    · simp [hi]
    · rfl
  · simp only [canonicalPredictiveCoefficient, ite_eq_right hc.ne',
      sourceObserved_eq_predictive d hd hc, diagonalSource_one]

/-- Restricting to the paper's half line gives the identical infimum over Borel
filters. Extending by the value at zero is only a convention for negative inputs. -/
theorem allSpectralInstanceRisk_eq_halfLine (μ : Measure (LatentTraining n p))
    (D : Covariance p) (θ : Feature p) (c : ℝ≥0) :
    allSpectralInstanceRisk μ D θ c =
      ⨅ f : {g : ℝ≥0 → ℝ // Measurable g},
        modelLearningRisk (observedTrainingLaw μ θ) D c θ
          (spectralEstimator (fun x => f.val x.toNNReal)) := by
  refine le_antisymm (le_iInf fun f =>
    allSpectralInstanceRisk_le_filter μ D θ c (f.property.comp (by fun_prop))) ?_
  unfold allSpectralInstanceRisk
  refine le_iInf fun g => ?_
  let f : {g : ℝ≥0 → ℝ // Measurable g} :=
    ⟨fun x => g.val x, g.property.comp (by fun_prop)⟩
  have h : Set.EqOn (fun x : ℝ => f.val x.toNNReal) g.val (Set.Ici 0) := by
    intro x hx
    exact congrArg g.val (Real.coe_toNNReal x (Set.mem_Ici.mp hx))
  apply (iInf_le (fun k : {g : ℝ≥0 → ℝ // Measurable g} =>
    modelLearningRisk (observedTrainingLaw μ θ) D c θ
      (spectralEstimator (fun x => k.val x.toNNReal))) f).trans
  rw [spectralEstimator_eq_of_eqOn_nonneg h]

/-- The coordinate form of the source inequality and the energy form agree
on every positive eigenvalue. No constraint is imposed at a zero eigenvalue. -/
theorem lower_source_energy_iff {x ν L N u : ℝ} (hx : 0 < x) :
    L * x ^ (ν - 1) / N ≤ u^2 ↔ L * x^ν / N ≤ x * u^2 := by
  have he : x * x^(ν-1) = x^ν := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [← mul_le_mul_iff_right₀ hx, ← mul_div_assoc, mul_left_comm, he]

/-- Each direction above the threshold has the stated energy floor. The factor
x^ν and the attenuation x/(x+c) both increase, and the closed count decreases. -/
theorem instanceEnergy_at_threshold {d : Fin p → ℝ} {θ : Feature p} {ν L : ℝ}
    (hν : 0 ≤ ν) (hL : 0 < L)
    (hs : ∀ i, 0 < d i → L * d i ^ (ν - 1) / eigenvalueCountAt d (d i) ≤ (θ i) ^ 2)
    (c : ℝ≥0) {t : ℝ} (ht : 0 < t) {i : Fin p} (hi : t ≤ d i) :
    L * (t^(ν+1) / (t+c)) / eigenvalueCountAt d t ≤ instanceCoordinateEnergy d θ c i := by
  have hp := ht.trans_le hi
  have he := (lower_source_energy_iff hp).mp (hs i hp)
  have hn : 0 < eigenvalueCountAt d (d i) := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hrat : t / (t + c) ≤ d i / (d i + c) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hi c.coe_nonneg]
  have hweight : L * t^ν / eigenvalueCountAt d t ≤ d i * (θ i)^2 := by
    refine le_trans ?_ he
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hi hν) hL.le)
      (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (eigenvalueCountAt_antitone d hi))
  calc
    _ = (t / (t+c)) * (L * t^ν / eigenvalueCountAt d t) := by
      rw [Real.rpow_add_one ht.ne']
      ring
    _ ≤ (d i / (d i+c)) * (d i * (θ i)^2) :=
      mul_le_mul hrat hweight (by positivity) (by positivity)
    _ = _ := by unfold instanceCoordinateEnergy; ring

/-- The harmonic expression is increasing in both arguments. Keeping the
asymmetry of the two floors yields L/(1+L), attained at a = Lw and v = w. -/
theorem harmonic_lower_of_floors {a v L w : ℝ} (hL : 0 < L) (hw : 0 ≤ w)
    (ha : L * w ≤ a) (hv : w ≤ v) :
    L / (1 + L) * w ≤ a * v / (a + v) := by
  have ha₀ := (mul_nonneg hL.le hw).trans ha
  have hv₀ := hw.trans hv
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    positivity
  have hd : 0 < a + v := add_pos_of_nonneg_of_pos ha₀ (hp.trans_le hv)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hd]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hv₀,
    mul_nonneg (mul_nonneg hL.le ha₀) (sub_nonneg.mpr hv)]

/-- Sum the optimized coordinate lower bounds, then take the supremum over
positive thresholds. Here v can include the additional measurement variance. -/
theorem instanceLatentRate_le_harmonic_sum (n : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {θ : Feature p} {ν L : ℝ} (hν : 0 ≤ ν) (hL : 0 < L)
    (hs : ∀ i, 0 < d i → L * d i ^ (ν - 1) / eigenvalueCountAt d (d i) ≤ (θ i) ^ 2)
    (c σsq : ℝ≥0) {v : ℝ} (hv : (σsq : ℝ) / n ≤ v) :
    let α := instanceCoordinateEnergy d θ c
    L / (1 + L) * instanceLatentRate n d c σsq ν ≤
      ∑ i, α i * v / (α i + v) := by
  intro α
  let K := L / (1 + L)
  have hK : 0 < K := by unfold K; positivity
  have hv₀ : 0 ≤ v := le_trans (by positivity) hv
  let loss (i : Fin p) := α i * v / (α i + v)
  have hloss (i) : 0 ≤ loss i := by
    have hα : 0 ≤ α i := by unfold α instanceCoordinateEnergy; positivity [hd i]
    unfold loss
    positivity
  change K * instanceLatentRate n d c σsq ν ≤ ∑ i, loss i
  rw [mul_comm, ← le_div_iff₀ hK]
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [le_div_iff₀ hK, mul_comm _ K]
  let T := Finset.univ.filter (fun i => t ≤ d i)
  let m : ℝ := T.card
  let A := t ^ (ν+1) / (t+c)
  let u := min A ((σsq : ℝ) * m / n)
  have hm : 0 ≤ m := by unfold m; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  change K * u ≤ ∑ i, loss i
  rcases hm.eq_or_lt with hz | hp
  · simp [u, ← hz, min_eq_right hA, Finset.sum_nonneg fun i _ => hloss i]
  let w := u / m
  have hw : 0 ≤ w := by unfold w u; positivity
  have hwv : w ≤ v := by
    refine (div_le_iff₀ hp).mpr ((min_le_right _ _).trans ?_)
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hv hm
  have hactive (i : Fin p) (hi : i ∈ T) : K * w ≤ loss i := by
    refine harmonic_lower_of_floors hL hw ?_ hwv
    apply le_trans _ (instanceEnergy_at_threshold hν hL hs c ht (Finset.mem_filter.mp hi).2)
    rw [show L * w = L * u / m by unfold w; rw [mul_div_assoc]]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le) hm
  calc
    _ = m * (K * w) := by unfold w; field_simp
    _ = ∑ _i ∈ T, K * w := by simp [m]
    _ ≤ ∑ i ∈ T, loss i := Finset.sum_le_sum hactive
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => hloss i

/-- Proposition F.1 for each deterministic Borel filter. Only the lower coordinate
inequality is used. Neither the upper source inequality nor a bound on ‖θ‖ enters.
The risk takes values in [0, ∞], with no finiteness assumption. -/
theorem fixedInstance_latent_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L : ℝ} (hν : 0 ≤ ν) (hL : 0 < L)
    (hs : ∀ i, 0 < d i → L * d i ^ (ν - 1) / eigenvalueCountAt d (d i) ≤ (θ i) ^ 2)
    (c σsq : ℝ≥0) (hμ : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ENNReal.ofReal (L / (1 + L) * instanceLatentRate n d c σsq ν) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ))
        (U * diagonal d * Uᵀ) c (rotateFeature U θ) (spectralEstimator f) := by
  have hΔ : 0 ≤ measurementLoss (diagonal d) c θ := by
    rcases eq_zero_or_pos c with rfl | hc
    · simp
    rw [measurementLoss_diagonal_eq_sum d hd hc]
    exact Finset.sum_nonneg fun i _ => by positivity [hd i]
  have hv := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hΔ : (σsq : ℝ) ≤ σsq + measurementLoss (diagonal d) c θ)
    (Nat.cast_nonneg n)
  exact (ENNReal.ofReal_le_ofReal (instanceLatentRate_le_harmonic_sum
    n d hd hν hL hs c σsq hv)).trans
    (fixedInstance_coordinate_risk_lower hn d hd U hU θ c σsq hμ hf)

/-- The printed setting of Proposition F.1, with a filter on [0,∞) and the
two-sided source hypothesis used in Theorem 4.3. -/
theorem spectral_latent_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L H B : ℝ} (hs : TwoSidedInstanceSource d θ ν L H B)
    (c σsq : ℝ≥0) (hμ : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq)
    {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ENNReal.ofReal (L / (1 + L) * instanceLatentRate n d c σsq ν) ≤
      modelLearningRisk (observedTrainingLaw μ (rotateFeature U θ))
        (U * diagonal d * Uᵀ) c (rotateFeature U θ)
        (spectralEstimator (fun x => f x.toNNReal)) := by
  exact fixedInstance_latent_lower hn d hd U hU (zero_le_one.trans hs.smoothness.le)
    hs.positiveLower (fun i hi => (lower_source_energy_iff hi).mpr (hs.energy i hi).1)
    c σsq hμ (hf.comp (by fun_prop))

/-- The constant holds uniformly over the whole class in the spectral benchmark. -/
theorem allSpectralInstanceRisk_latent_lower {μ : Measure (LatentTraining n p)}
    (hn : 0 < n) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (U : Covariance p) (hU : U * Uᵀ = 1)
    {θ : Feature p} {ν L : ℝ} (hν : 0 ≤ ν) (hL : 0 < L)
    (hs : ∀ i, 0 < d i → L * d i ^ (ν - 1) / eigenvalueCountAt d (d i) ≤ (θ i) ^ 2)
    (c σsq : ℝ≥0) (hμ : AdmissibleTraining μ (U * diagonal d * Uᵀ) c σsq) :
    ENNReal.ofReal (L / (1 + L) * instanceLatentRate n d c σsq ν) ≤
      allSpectralInstanceRisk μ (U * diagonal d * Uᵀ) (rotateFeature U θ) c :=
  le_iInf fun f => fixedInstance_latent_lower hn d hd U hU hν hL hs c σsq hμ f.property

/-- Replacing the response noise law preserves each filter's risk when the
conditional moments agree, also for infinite risk and at zero measurement error. -/
theorem spectralLearningRisk_congr_admissible {μ₁ μ₂ : Measure (LatentTraining n p)}
    {D : Covariance p} (hD : D.PosSemidef) {c σsq : ℝ≥0}
    (h₁ : AdmissibleTraining μ₁ D c σsq) (h₂ : AdmissibleTraining μ₂ D c σsq)
    (θ : Feature p) {f : ℝ → ℝ} (hf : Measurable f) :
    modelLearningRisk (observedTrainingLaw μ₁ θ) D c θ (spectralEstimator f) =
      modelLearningRisk (observedTrainingLaw μ₂ θ) D c θ (spectralEstimator f) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [noiselessSpectralLearningRisk hD h₁ θ hf, noiselessSpectralLearningRisk hD h₂ θ hf]
  · rw [modelLearningRisk_of_pos _ _ hc, modelLearningRisk_of_pos _ _ hc,
      spectralLearningRisk hD hc h₁ θ hf, spectralLearningRisk hD hc h₂ θ hf]

/-- The unrestricted oracle in Section 3.2 has the same response law invariance. -/
theorem allSpectralInstanceRisk_congr_admissible {μ₁ μ₂ : Measure (LatentTraining n p)}
    {D : Covariance p} (hD : D.PosSemidef) {c σsq : ℝ≥0}
    (h₁ : AdmissibleTraining μ₁ D c σsq) (h₂ : AdmissibleTraining μ₂ D c σsq)
    (θ : Feature p) :
    allSpectralInstanceRisk μ₁ D θ c = allSpectralInstanceRisk μ₂ D θ c := by
  unfold allSpectralInstanceRisk
  exact iInf_congr fun f => spectralLearningRisk_congr_admissible hD h₁ h₂ θ f.property

end Papers.arxiv_2612_42617
