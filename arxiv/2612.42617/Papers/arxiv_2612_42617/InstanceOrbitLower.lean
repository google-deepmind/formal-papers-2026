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
public import Papers.arxiv_2612_42617.InstanceOrbitKL
public import Papers.arxiv_2612_42617.InstanceOrbitPacking

/-! # The measurement contribution to the unrestricted fixed-instance lower bound -/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem gaussianObservation_rotated (n : ℕ) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {c : ℝ≥0} (hc : 0 < c) (σ : ℝ≥0) (θ : Feature p) (U : Covariance p) (hU : U * Uᵀ = 1) :
    let D := U * diagonal d * Uᵀ
    observedTrainingLaw (gaussianLatentLaw n D c σ) (rotateFeature U θ) =
      gaussianRows n (U * observedCovariance (diagonal d) c * Uᵀ) ⊗ₘ
        gaussianResponseKernel (rotateFeature U (predictiveCoefficient (diagonal d) c θ))
          (gaussianResponseVariance (diagonal d) c θ σ) := by
  intro D
  have hD : D.PosSemidef := by
    simpa only [D, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same U
  rw [gaussianTrainingResponse_jointLaw hD hc (gaussianLatentLaw_design ..)
    (gaussianLatentLaw_noise n D c σ) (gaussianLatentLaw_indep n D c σ)]
  simp only [D, observedCovariance_orthogonal U hU, predictiveCoefficient_rotate _ U c θ hU,
    gaussianResponseVariance, measurementLoss_orthogonal U hU]

/-- The testing argument needs positive residual variance only when the observed
coefficient is nonzero. In the zero coefficient case the lower bound vanishes.
The angle condition is uniform over the packing directions. -/
theorem allSpectralInstanceRisk_measurement_lower_of_residual (hn : 0 < n)
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p) {c σ : ℝ≥0} (hc : 0 < c)
    (hres : predictiveCoefficient (diagonal d) c θ ≠ 0 →
      0 < gaussianResponseVariance (diagonal d) c θ σ)
    (hcard : 4 ≤ (Finset.univ.filter fun j => d j ≤ (c : ℝ)).card)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hbudget : ε * (3 / 2 * (1 + (c : ℝ) * ‖predictiveCoefficient (diagonal d) c θ‖ ^ 2 /
      (gaussianResponseVariance (diagonal d) c θ σ : ℝ))) ≤ Real.log 2 / 64)
    (V : Covariance p) (hV : V * Vᵀ = 1) {μ : Measure (LatentTraining n p)}
    (hμ : AdmissibleTraining μ (V * diagonal d * Vᵀ) c σ) :
    ENNReal.ofReal ((ε/128) * min 1 (((Finset.univ.filter fun j => d j ≤ (c : ℝ)).card : ℝ)/n)
      * instancePerturbationRate d θ c) ≤
      allSpectralInstanceRisk μ (V*diagonal d*Vᵀ) (rotateFeature V θ) c := by
  classical
  let T := Finset.univ.filter fun j => d j ≤ (c : ℝ)
  let α := min 1 ((T.card : ℝ)/n)
  let β := predictiveCoefficient (diagonal d) c θ
  let s (i : Fin p) := (c : ℝ) + d i
  let τ := gaussianResponseVariance (diagonal d) c θ σ
  have hcf : 0 < (c : ℝ) := hc
  have hs (i) : (c : ℝ) ≤ s i := le_add_of_nonneg_right (hd i)
  have hcov : observedCovariance (diagonal d) c = diagonal s := observedCovariance_diagonal d c
  have hrate : instancePerturbationRate d θ c = (c : ℝ)^2 * quadraticLoss (diagonal s)⁻¹ β := by
    rw [instancePerturbationRate_eq_quadraticLoss d hd θ hc, hcov]
  by_cases hz : β = 0
  · simp [hrate, hz, quadraticLoss]
  have hτ : 0 < τ := hres hz
  obtain ⟨w,hw,hr⟩ := exists_instanceRayleigh_axis s (fun i => hcf.trans_le (hs i)) β hz
  obtain ⟨M,v,hM,hlog,hp,hsep⟩ := exists_coordinate_tailPacking T w β hcard
  have : NeZero M := ⟨by omega⟩
  let sw := ∑ i, s i*(w i)^2
  let bw := w.ofLp ⬝ᵥ β.ofLp
  have unit_sum {u : Fin p → ℝ} (hu : u ⬝ᵥ u = 1) : ∑ i, (u i)^2 = 1 := by
    simpa only [dotProduct, pow_two] using hu
  have hsw : (c : ℝ) ≤ sw := calc
    _ = ∑ i, (c : ℝ)*(w i)^2 := by rw [← Finset.mul_sum, unit_sum hw, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)
  have hsw₀ := hcf.trans_le hsw
  have htail (j) : (∑ i, s i*(v j i)^2) ≤ 2*c := calc
    _ ≤ ∑ i, (2*(c : ℝ))*(v j i)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ T
      · exact mul_le_mul_of_nonneg_right
          (by dsimp [s]; linarith [(Finset.mem_filter.mp hi).2]) (sq_nonneg _)
      · simp [(hp j).1 i hi]
    _ = _ := by rw [← Finset.mul_sum, unit_sum (hp j).2.2.2, mul_one]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hα : 0 ≤ α := le_min zero_le_one (by positivity)
  have hαn : (n : ℝ)*α ≤ T.card := by
    simpa only [mul_comm (n : ℝ)] using (le_div_iff₀ hn').mp (min_le_right 1 ((T.card : ℝ)/n))
  let t := Real.sqrt (ε * α * ((c : ℝ)/sw))
  have ht : t^2 = ε*α*((c : ℝ)/sw) := Real.sq_sqrt (by positivity)
  have ht₁ : t^2 ≤ 1 := by
    rw [ht]
    have hεα : ε*α ≤ 1 := (mul_le_of_le_one_left hα hε₁).trans (min_le_left ..)
    exact (mul_le_of_le_one_right (mul_nonneg hε.le hα) ((div_le_one hsw₀).mpr hsw)).trans hεα
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hsin : t^2/4 ≤ Real.sin t^2 := by
    have hcube : t^3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left ht₁ ht₀]
    have hh : t/2 ≤ Real.sin t := by linarith [Real.sin_ge_sub_cube ht₀]
    nlinarith [sq_le_sq' (by linarith : -(Real.sin t) ≤ t/2) hh]
  let U (i : Fin M) := instancePlaneRotation w.ofLp (v i) t
  have hU (i) : U i*(U i)ᵀ = 1 :=
    instancePlaneRotation_orthogonal _ _ _ hw (hp i).2.2.2 (hp i).2.1
  let D (i : Fin M) := U i*diagonal d*(U i)ᵀ
  let laws (i : Fin M) := gaussianLatentLaw n (D i) c σ
  let Q := gaussianRows n (diagonal s) ⊗ₘ gaussianResponseKernel β τ
  have hsep' (i j : Fin M) (hji : j ≠ i) :
      bw^2*t^2/8 ≤ ‖predictiveCoefficient (D j) c (rotateFeature (U j) θ) -
        predictiveCoefficient (D i) c (rotateFeature (U i) θ)‖^2 := by
    simp only [D, predictiveCoefficient_rotate _ _ c θ (hU _)]
    rw [instancePlaneRotation_separation _ _ _ β t (hp j).2.2.1 (hp i).2.2.1]
    calc _ = bw^2*(t^2/4)*(1/2) := by ring
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsin (sq_nonneg _)) (hsep i j hji)
           (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hk (i : Fin M) : klDiv (observedTrainingLaw (laws i) (rotateFeature (U i) θ)) Q ≤
      ENNReal.ofReal (Real.log (M : ℝ)/4) := by
    rw [show observedTrainingLaw (laws i) (rotateFeature (U i) θ) = _ from
      gaussianObservation_rotated n d hd hc σ θ (U i) (hU i), hcov]
    refine (instancePlaneRotation_testingKL (n := n) s _ (v i) β hcf hs hw (hp i).2.2.2
      (hp i).2.1 hsw (htail i) ht hτ).trans (ENNReal.ofReal_le_ofReal ?_)
    change ε * (3/2*(1+(c : ℝ)*‖β‖^2/(τ : ℝ))) ≤ _ at hbudget
    have hmult := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hn'.le hα)
    have hfrac := mul_le_mul_of_nonneg_left hαn (show 0 ≤ Real.log 2/64 by positivity)
    have hsize : (4 : ℝ) ≤ T.card := by exact_mod_cast hcard
    have hshift := mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (sub_nonneg.mpr hsize)
    nlinarith only [hmult, hfrac, hlog, hshift]
  have hbound := allSpectralInstanceRisk_lower_of_orbit_packing d hd θ hc σ U hU laws
    (fun i => gaussianLatentLaw_admissible n (D i) c σ) Q (by simpa using hM)
    hsep' (averageReferenceKL_le_of_forall _ Q (by simpa only [Fintype.card_fin] using hk))
    V hV hμ
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hbound
  change ε/128 * α * instancePerturbationRate d θ c = (c : ℝ)*(bw^2*t^2/8)/16
  change bw^2/sw = _ at hr
  rw [hrate, ← hr, ht]
  ring

/-- Explicit finite-sample inequality. The allowed angle budget depends only on
measurement variance, observed coefficient norm and conditional response variance,
independently of the filter, packing direction, and dimension. -/
theorem allSpectralInstanceRisk_measurement_lower (hn : 0 < n)
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) (θ : Feature p) {c σ : ℝ≥0} (hc : 0 < c) (hσ : 0 < σ)
    (hcard : 4 ≤ (Finset.univ.filter fun j => d j ≤ (c : ℝ)).card)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hbudget : ε * (3 / 2 * (1 + (c : ℝ) * ‖predictiveCoefficient (diagonal d) c θ‖ ^ 2 /
      (gaussianResponseVariance (diagonal d) c θ σ : ℝ))) ≤ Real.log 2 / 64)
    (V : Covariance p) (hV : V * Vᵀ = 1) {μ : Measure (LatentTraining n p)}
    (hμ : AdmissibleTraining μ (V * diagonal d * Vᵀ) c σ) :
    ENNReal.ofReal ((ε/128) * min 1 (((Finset.univ.filter fun j => d j ≤ (c : ℝ)).card : ℝ)/n)
      * instancePerturbationRate d θ c) ≤
      allSpectralInstanceRisk μ (V*diagonal d*Vᵀ) (rotateFeature V θ) c := by
  exact allSpectralInstanceRisk_measurement_lower_of_residual hn d hd θ hc
    (fun _ => hσ.trans_le (le_add_of_nonneg_right zero_le)) hcard hε hε₁ hbudget V hV hμ

end Papers.arxiv_2612_42617
