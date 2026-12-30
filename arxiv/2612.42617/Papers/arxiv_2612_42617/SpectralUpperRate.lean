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

public import Papers.arxiv_2612_42617.SpectralBiasRotation
public import Papers.arxiv_2612_42617.ExpectedVarianceRate
public import Papers.arxiv_2612_42617.UniformExpectedBias

/-! # Uniform learning risk of the proposed spectral estimator -/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Coordinate contributions to the excess oracle loss from measurement. -/
theorem measurementLoss_diagonal_eq_sum (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {c : ℝ≥0}
    (hc : 0 < c) (θ : Feature p) :
    measurementLoss (diagonal d) c θ = ∑ i, ((c : ℝ)*d i/(c+d i))*(θ i)^2 := by
  have hinv : (observedCovariance (diagonal d) c)⁻¹ = diagonal (fun i => ((c : ℝ)+d i)⁻¹) := by
    rw [observedCovariance_diagonal]
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (add_pos_of_pos_of_nonneg
      (show 0 < (c : ℝ) from hc) (hd i)).ne')
  simp only [measurementLoss, hinv, diagonal_mul_diagonal, quadraticLoss, mulVec_diagonal,
    dotProduct, Finset.mul_sum, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A uniform upper bound for the observed residual variance over the latent source ball. -/
theorem source_residualVariance_bounds (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {D ν R : ℝ} (hD : ∀ i, d i ≤ D) (hν : 1 ≤ ν) (w : Feature p) (hw : ‖w‖ ≤ R)
    (c σsq : ℝ≥0) :
    let v := if c = 0 then (σsq:ℝ) else σsq + measurementLoss (diagonal d) c (diagonalSource d ν w)
    0 ≤ v ∧ v ≤ σsq + max 0 D * ((max 0 D)^(ν-1)*R^2) := by
  intro v
  have hbound : 0 ≤ (max 0 D)^(ν-1)*R^2 := by positivity
  have hnorm := sourceObserved_norm_sq_le d hd hD (c := 0) (by norm_num) hν w hw
  rw [sourceObserved_zero] at hnorm
  by_cases hz : c = 0
  · simp only [v, ite_eq_left hz]
    exact ⟨σsq.val_nonneg, le_add_of_nonneg_right (mul_nonneg (le_max_left ..) hbound)⟩
  · have hc : 0 < (c : ℝ) := (show 0 < c from pos_iff_ne_zero.mpr hz)
    let θ := diagonalSource d ν w
    let a (i : Fin p) := (c : ℝ) * d i / ((c : ℝ) + d i)
    have hden (i : Fin p) : 0 < (c : ℝ) + d i := add_pos_of_pos_of_nonneg hc (hd i)
    have hm (i : Fin p) : 0 ≤ a i ∧ a i ≤ max 0 D := by
      refine ⟨div_nonneg (mul_nonneg hc.le (hd i)) (hden i).le, ?_⟩
      apply le_trans _ ((hD i).trans (le_max_right ..))
      apply (div_le_iff₀ (hden i)).2
      nlinarith [sq_nonneg (d i)]
    have he : measurementLoss (diagonal d) c θ = ∑ i, a i * (θ i)^2 :=
      measurementLoss_diagonal_eq_sum d hd hc θ
    have hlow : 0 ≤ measurementLoss (diagonal d) c θ := by
      rw [he]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i).1 (sq_nonneg _)
    have hu : measurementLoss (diagonal d) c θ ≤ max 0 D*((max 0 D)^(ν-1)*R^2) := by
      rw [he]
      calc _ ≤ ∑ i, max 0 D*(θ i)^2 := Finset.sum_le_sum fun i _ =>
             mul_le_mul_of_nonneg_right (hm i).2 (sq_nonneg _)
           _ = max 0 D * ‖θ‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
           _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (le_max_left ..)
    simp only [v, ite_eq_right hz]
    constructor
    · exact add_nonneg σsq.val_nonneg hlow
    · gcongr

/-- Supremum of the sum of the structured and measurement rates at one common spectrum. -/
noncomputable def classMatchingRate (n : ℕ) (spectra : Set (Fin p → ℝ)) (c σsq : ℝ≥0)
    (ν R : ℝ) : ℝ≥0∞ :=
  ⨆ d ∈ spectra, ENNReal.ofReal (classStructuredRate n {d} c σsq ν R +
    sourcePerturbationRate d c ν R)

/-- Optimizing the two rate terms at different spectra costs at most a factor of two. -/
theorem classStructuredRate_add_perturbation_le_matching {spectra : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hmem : d ∈ spectra) (c σsq : ℝ≥0) (ν R : ℝ) :
    ENNReal.ofReal (classStructuredRate n spectra c σsq ν R + sourcePerturbationRate d c ν R) ≤
      2 * classMatchingRate n spectra c σsq ν R := by
  let J := classMatchingRate n spectra c σsq ν R
  have member (a : Fin p → ℝ) (ha : a ∈ spectra) :
      ENNReal.ofReal (classStructuredRate n {a} c σsq ν R + sourcePerturbationRate a c ν R) ≤ J :=
    le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  have hP (a : Fin p → ℝ) : 0 ≤ sourcePerturbationRate a c ν R := by
    unfold sourcePerturbationRate; positivity
  have hSc := classStructuredRate_nonneg (n := n) ⟨d,hmem⟩ c σsq ν R
  have hleft : ENNReal.ofReal (classStructuredRate n spectra c σsq ν R) ≤ J := by
    by_cases hi : J = ∞
    · rw [hi]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hi]
    apply csSup_le
    · exact ⟨_, d, hmem, 1, one_pos, rfl⟩
    · rintro _ ⟨a, ha, s, hs, rfl⟩
      have hs' := structuredRateAt_le_classStructuredRate (n :=
        n) (Set.mem_singleton a) c σsq ν R hs
      exact hs'.trans ((le_add_of_nonneg_right (hP a)).trans
        ((ENNReal.ofReal_le_iff_le_toReal hi).mp (member a ha)))
  have hr := classStructuredRate_nonneg (n := n) (Set.singleton_nonempty d) c σsq ν R
  rw [ENNReal.ofReal_add hSc (hP d), two_mul]
  exact add_le_add hleft ((ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left hr)).trans (member d hmem))

/-- The paper's thresholded iterated Tikhonov rule achieves a uniform upper rate in the actual
latent measurement experiment at a sufficient cutoff. The bound applies for every
orthogonal orientation and every response error law with the stipulated conditional moments. -/
theorem gaussian_orientedSpectralLearningRate_uniform_band (k : ℕ) {A Ahi b γ E L φ D ν R : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A) (hAhi : A ≤ Ahi)
    (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) (hγ : 0 < γ) (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ)
    (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) (hAφ : φ / A < biasComparisonTolerance)
    (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t α : ℕ → ℝ) {t₁ t₂ : ℝ} (_ht₁ : 0 < t₁) (_ht₂ : 0 < t₂)
      (_htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ht : ∀ᶠ n in atTop, 0 < t n) (_hlim : Tendsto t atTop (𝓝 0))
      (_hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
      (_hDim : ∀ᶠ n in atTop, (dim n:ℝ)/n ≤ φ)
      (_hEff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
      (_hScale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂) (_hband :
        ∀ᶠ n in atTop, A ≤ α n ∧ α n ≤ Ahi),
      ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
        ∀ (U : Covariance (dim n)), U*Uᵀ = 1 → ∀ w : Feature (dim n), ‖w‖ ≤ R →
        ∀ μ : Measure (LatentTraining n (dim n)), AdmissibleTraining μ (U*diagonal d*Uᵀ) (c n) σsq →
          let θ := rotateFeature U (diagonalSource d ν w)
          let f := thresholdTikhonov (k+1) (α n*max (t n) (c n:ℝ)) (b*c n)
          modelLearningRisk (observedTrainingLaw μ θ) (U*diagonal d*Uᵀ)
            (c n) θ (spectralEstimator f) ≤
            ENNReal.ofReal (C * (classStructuredRate n (spectra n) (c n) σsq ν R +
              sourcePerturbationRate d (c n) ν R)) := by
  let V := (σsq:ℝ) + max 0 D * ((max 0 D)^(ν-1)*R^2)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  obtain ⟨B, hB, hBias⟩ := gaussian_thresholdBias_uniform_band (D := D) k σsq hσ hR hA hAhi
    ((show 0 ≤ 2 * (2 + Real.sqrt φ)^2 by positivity).trans hb.le) hγ hE hφ hν hq hAφ hγφ
  obtain ⟨W, hW, hVar⟩ := gaussian_thresholdVariance_band (D := D) (k+1) σsq hσ hR hA hAhi
    hb hE hL hV hφ (by linarith : 0 < ν) hAφ
  refine ⟨B+W, add_pos hB hW, ?_⟩
  intro dim spectra c t α t₁ t₂ ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale hband
  filter_upwards [hBias spectra c t α ht₁ htdef ht hlim hlog hc hDim hEff hband,
    hVar spectra c t α ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale hband] with n hbn hvn
  intro d hmem hd hD U hU w hw μ hadm θ f
  let S := classStructuredRate n (spectra n) (c n) σsq ν R
  let P := sourcePerturbationRate d (c n) ν R
  have hS : 0 ≤ S := classStructuredRate_nonneg ⟨d,hmem⟩ (c n) σsq ν R
  have hP : 0 ≤ P := by dsimp [P,sourcePerturbationRate]; positivity
  have hv := source_residualVariance_bounds d hd hD hν w hw (c n) σsq
  have hK := observedCovariance_posSemidef_of_nonneg (posSemidef_diagonal_iff.mpr hd) (c n)
  have hf : Measurable f := measurable_thresholdTikhonov ..
  rw [orientedSource_spectralLearningRisk d hd U hU ν w (c n) σsq hadm hf,
    lintegral_spectralRiskAtDesign hf hK _ hv.1]
  apply (add_le_add (hbn d hmem hd hD w hw) (hvn d hmem hd hD _ hv.1 hv.2)).trans
  change ENNReal.ofReal (B*(S+P)) + ENNReal.ofReal (W*S) ≤ ENNReal.ofReal ((B+W)*(S+P))
  rw [← ENNReal.ofReal_add (mul_nonneg hB.le (add_nonneg hS hP)) (mul_nonneg hW.le hS)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg hW.le hP]

/-- Uniform oriented learning risk at a fixed multiplier. -/
theorem gaussian_orientedSpectralLearningRate_uniform (k : ℕ) {A b γ E L φ D ν R : ℝ}
    (σsq : ℝ≥0) (hσ : 0 < σsq) (hR : 0 < R) (hA : 2 ≤ A)
    (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) (hγ : 0 < γ) (hE : 0 ≤ E) (hL : 0 ≤ L) (hφ : 0 ≤ φ)
    (hν : 1 ≤ ν) (hq : ν ≤ 2 * ((k + 1 : ℕ) : ℝ)) (hAφ : φ / A < biasComparisonTolerance)
    (hγφ : φ / (1 + γ) ≤ biasComparisonTolerance / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ))
      (c : ℕ → ℝ≥0) (t : ℕ → ℝ) {t₁ t₂ : ℝ} (_ht₁ : 0 < t₁) (_ht₂ : 0 < t₂)
      (_htdef : ∀ᶠ n in atTop, t n = cleanCrossoverScale n (spectra n) R ν σsq)
      (_ht : ∀ᶠ n in atTop, 0 < t n) (_hlim : Tendsto t atTop (𝓝 0))
      (_hlog : Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0))
      (_hc : Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0))
      (_hDim : ∀ᶠ n in atTop, (dim n:ℝ)/n ≤ φ)
      (_hEff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
      (_hScale : ∀ᶠ n in atTop, HasScaleRegularity (spectra n) L t₂),
      ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) →
        ∀ (U : Covariance (dim n)), U*Uᵀ = 1 → ∀ w : Feature (dim n), ‖w‖ ≤ R →
        ∀ μ : Measure (LatentTraining n (dim n)), AdmissibleTraining μ (U*diagonal d*Uᵀ) (c n) σsq →
          let θ := rotateFeature U (diagonalSource d ν w)
          let f := thresholdTikhonov (k+1) (A*max (t n) (c n:ℝ)) (b*c n)
          modelLearningRisk (observedTrainingLaw μ θ) (U*diagonal d*Uᵀ)
            (c n) θ (spectralEstimator f) ≤
            ENNReal.ofReal (C * (classStructuredRate n (spectra n) (c n) σsq ν R +
              sourcePerturbationRate d (c n) ν R)) := by
  obtain ⟨C,hC,h⟩ := gaussian_orientedSpectralLearningRate_uniform_band (D:=D) k σsq hσ hR
    hA le_rfl hb hγ hE hL hφ hν hq hAφ hγφ
  refine ⟨C,hC,?_⟩
  intro dim spectra c t t₁ t₂ ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale
  exact h spectra c t (fun _ => A) ht₁ ht₂ htdef ht hlim hlog hc hDim hEff hScale
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

end Papers.arxiv_2612_42617
