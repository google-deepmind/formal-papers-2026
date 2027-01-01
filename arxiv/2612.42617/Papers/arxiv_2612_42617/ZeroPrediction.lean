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

public import Papers.arxiv_2612_42617.MeasurementConsistency
public import Papers.arxiv_2612_42617.InstanceMeasurementBound
public import Papers.arxiv_2612_42617.InstanceSumBounds

/-! # Zero prediction and the role of the spectral scale in the introduction -/

@[expose] public section

open MeasureTheory Matrix Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- Above the clean oracle, the zero predictor pays exactly the latent signal energy. -/
theorem zero_predictor_clean_excess (ρ : Measure (ObservedTraining n p)) [IsProbabilityMeasure ρ]
    {D : Covariance p} (hD : D.PosSemidef) (c : ℝ≥0) (θ : Feature p) :
    ENNReal.ofReal (measurementLoss D c θ) + modelLearningRisk ρ D c θ (fun _ => 0) =
      ENNReal.ofReal (quadraticLoss D θ) := by
  have hneg (K : Covariance p) (v : Feature p) : quadraticLoss K (-v) = quadraticLoss K v := by
    simp [quadraticLoss, WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
  rcases eq_zero_or_pos c with rfl | hc
  · simp [modelLearningRisk, hneg]
  let K := observedCovariance D c
  let β := predictiveCoefficient D c θ
  have hK := observedCovariance_posDef hD hc
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  have hβ : K *ᵥ β.ofLp = D *ᵥ θ.ofLp := by
    change K *ᵥ (K⁻¹ * D) *ᵥ θ.ofLp = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have hres : D *ᵥ θ.ofLp = D *ᵥ β.ofLp + (c : ℝ) • β.ofLp := by
    simpa only [K, observedCovariance, isotropicCovariance, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] using hβ.symm
  have hΔ : measurementLoss D c θ = (c : ℝ) * (θ.ofLp ⬝ᵥ β.ofLp) := by
    have hcomm : K⁻¹ * D = D * K⁻¹ := by
      have hh := (Matrix.nonsing_inv_mul _ hu).trans (Matrix.mul_nonsing_inv _ hu).symm
      simpa [K, observedCovariance, isotropicCovariance, Matrix.mul_add, Matrix.add_mul] using hh
    change (c : ℝ) * (θ.ofLp ⬝ᵥ (D * K⁻¹) *ᵥ θ.ofLp) =
      (c : ℝ) * (θ.ofLp ⬝ᵥ (K⁻¹ * D) *ᵥ θ.ofLp)
    rw [hcomm]
  have hid : measurementLoss D c θ + quadraticLoss K β = quadraticLoss D θ := by
    rw [hΔ, quadraticLoss, hβ, dotProduct_mulVec β.ofLp D, ← mulVec_transpose,
      hD.isHermitian.isSymm.eq,
      dotProduct_comm (D *ᵥ β.ofLp) θ.ofLp, quadraticLoss, hres, dotProduct_add,
      dotProduct_smul, smul_eq_mul, add_comm]
  have hΔ₀ := (show 0 ≤ (c : ℝ)*‖predictiveCoefficient D c θ‖^2 by positivity).trans
    (measurement_energy_le_loss hD c θ)
  rw [modelLearningRisk_of_pos ρ D hc, learningRisk]
  simp only [zero_sub, hneg, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hΔ₀ (quadraticLoss_nonneg hK.posSemidef _), hid]

/-- This upper bound applies even when the leading eigenvalue goes to zero. -/
theorem minimaxCleanExcessRisk_le_source_energy {S : Set (Fin p → ℝ)} {ν R Dmax : ℝ}
    (n : ℕ) (c σsq : ℝ≥0) (hν : 0 ≤ ν) (ht : 0 < Dmax)
    (hd : ∀ d ∈ S, ∀ i, d i ≤ Dmax) :
    minimaxCleanExcessRisk n S ν R c σsq ≤ ENNReal.ofReal (R^2 * Dmax^ν) := by
  let f : {f : ObservedTraining n p → Feature p // Measurable f} := ⟨fun _ => 0, measurable_const⟩
  refine iInf_le_of_le f ?_
  refine iSup_le fun D => iSup_le fun θ => iSup_le fun hs =>
    iSup_le fun μ => iSup_le fun hμ => ?_
  have : IsProbabilityMeasure (observedTrainingLaw μ θ) := by
    unfold observedTrainingLaw
    apply (Measure.isProbabilityMeasure_map_iff _).mpr hμ.probability
    unfold observation trainingCovariates trainingResponse predict dotProduct
    fun_prop
  obtain ⟨d,hm,h₀,V,w,hV,hw,rfl,rfl⟩ := hs
  have hD : (V * diagonal d * Vᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr h₀).mul_mul_conjTranspose_same V
  dsimp only [f]
  rw [zero_predictor_clean_excess _ hD, quadraticLoss_orthogonal V hV]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (source_ball_weak_energy d w hν ht hw)
  rw [Finset.sum_filter]
  simp only [quadraticLoss, dotProduct, mulVec_diagonal]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (h₀ i).eq_or_lt with h | h
  · simp [← h]
  · rw [ite_eq_left ⟨h,hd d hm i⟩]
    exact le_of_eq (by ring)

/-- A shrinking spectral envelope suffices for consistency at both benchmarks
regardless of the measurement variances. -/
theorem shrinking_spectrum_consistency {dim : ℕ → ℕ}
    {S : (n : ℕ) → Set (Fin (dim n) → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (R : ℝ) (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {u : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 < u n) (ht : Tendsto u atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, ∀ d ∈ S n, ∀ i, d i ≤ u n) :
    Tendsto (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) ∧
    Tendsto (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) := by
  have hup := ENNReal.tendsto_ofReal ((ht.rpow_const_nhds_zero hν).const_mul (R^2))
  simp only [mul_zero, ENNReal.ofReal_zero] at hup
  have ht' : Tendsto (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hu, hd] with n hn h
    exact minimaxCleanExcessRisk_le_source_energy n (c n) σsq hν.le hn h
  refine ⟨?_,ht'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n =>
      minimaxLearningRisk_le_minimaxCleanExcessRisk n (S n) ν R (c n) σsq)

end Papers.arxiv_2612_42617
