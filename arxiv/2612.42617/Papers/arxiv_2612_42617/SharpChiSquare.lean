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

public import Papers.arxiv_2612_42617.GaussianCovarianceTail
public import Papers.arxiv_2612_42617.SharpChiCutoff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

/-! # Sharp directional covariance deviations for a standard Gaussian design -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal Real Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2612_42617

private noncomputable abbrev scalarLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Cumulant generating function and its domain of exponential integrability. -/
private theorem centeredChiSquare_cumulant (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun g => Real.exp (t * centeredChiSquare g)) (scalarLaw n) ∧
    cgf (@centeredChiSquare n) (scalarLaw n) t =
      (n : ℝ) * (-t - Real.log (1 - 2*t) / 2) := by
  have hp : 0 < 1 - 2*t := by linarith
  have hm : mgf (@centeredChiSquare n) (scalarLaw n) t =
      (Real.exp (-t) / Real.sqrt (1 - 2*t)) ^ n := by
    simp only [mgf, centeredChiSquare, Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (t * (x ^ 2 - 1))), Fintype.card_fin,
      integral_exp_centered_gaussian_sq ht]
  constructor
  · apply Integrable.of_integral_ne_zero
    change mgf _ _ t ≠ 0
    rw [hm]
    positivity
  · rw [cgf, hm, Real.log_pow, Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hp).ne',
      Real.log_exp, Real.log_sqrt hp.le]

/-- Sharp upper Chernoff rate; the lower tail obeys the same bound. -/
theorem centeredChiSquare_empirical_sharp_tail {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {g | z < |centeredChiSquare g / n|} ≤
        ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * chiDeviationRate z)) := by
  let μ := scalarLaw n
  let t := z / (2*(1+z))
  have hz₁ : 0 < 1+z := by linarith
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t < 1/2 := by dsimp [t]; apply (div_lt_iff₀ (by positivity)).2; linarith
  obtain ⟨hi,hcg⟩ := centeredChiSquare_cumulant n ht₁
  have hlog : Real.log (1-2*t) = -Real.log (1+z) := by
    rw [show 1 - 2*t = (1+z)⁻¹ by dsimp [t]; field_simp; ring, Real.log_inv]
  have hpos : μ.real {g | (n : ℝ)*z ≤ centeredChiSquare g} ≤
      Real.exp (-(n : ℝ) * chiDeviationRate z) := by
    refine (measure_ge_le_exp_cgf _ ht₀ hi).trans ?_
    apply Real.exp_le_exp.mpr
    rw [hcg, hlog]
    unfold chiDeviationRate
    apply le_of_eq
    dsimp [t]
    field_simp
    ring
  obtain ⟨hi',hcg'⟩ := centeredChiSquare_cumulant n (t := -z/2) (by linarith)
  have hlog₂ : z-z^2/2 ≤ Real.log (1+z) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hz.le)
    apply (le_div_iff₀ (by positivity : 0 < z+2)).mpr
    nlinarith [mul_nonneg hz.le (sq_nonneg z)]
  have hneg : μ.real {g | centeredChiSquare g ≤ -((n : ℝ)*z)} ≤
      Real.exp (-(n : ℝ) * chiDeviationRate z) := by
    refine (measure_le_le_exp_cgf _ (show -z/2 ≤ 0 by linarith) hi').trans ?_
    apply Real.exp_le_exp.mpr
    rw [hcg', show 1-2*(-z/2) = 1+z by ring]
    unfold chiDeviationRate
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hlog₂)]
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsub : {g : Fin n → ℝ | z < |centeredChiSquare g / n|} ⊆
      {g | (n : ℝ)*z ≤ centeredChiSquare g} ∪ {g | centeredChiSquare g ≤ -((n : ℝ)*z)} := by
    intro g hg
    change z < |centeredChiSquare g / n| at hg
    rw [abs_div, abs_of_pos hN, lt_div_iff₀ hN, lt_abs] at hg
    rcases hg with h | h
    · exact Or.inl (by dsimp; linarith)
    · exact Or.inr (by dsimp; linarith)
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  calc μ.real _ ≤ _ := measureReal_mono hsub
       _ ≤ _ := measureReal_union_le _ _
       _ ≤ _ := add_le_add hpos hneg
       _ = _ := by ring

/-- A unit projection of each independent standard Gaussian row has variance one. -/
theorem gaussianRows_identity_directional_sharp_tail {n p : ℕ} (hn : 0 < n)
    (v : Feature p) (hv : ‖v‖ = 1) {z : ℝ} (hz : 0 < z) :
    gaussianRows n 1 {X | z < |quadraticLoss (sampleCovariance X - 1) v|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * chiDeviationRate z)) := by
  have hq : quadraticLoss 1 v = 1 := by
    rw [quadraticLoss, ← inner_toEuclideanCLM, map_one]
    change inner ℝ v v = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  let score (X : Design n p) (i : Fin n) := predict (X i) v
  have hrow : MeasurePreserving (fun x : Feature p => predict x v)
      (multivariateGaussian 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_predict_fixed _, ?_⟩
    simpa only [hq, Real.toNNReal_one, id_eq] using
      (gaussianPredictionScore HasLaw.id (show (1 :
        Covariance p).PosSemidef from PosSemidef.one) v).map_eq
  have hmap : MeasurePreserving score (gaussianRows n 1) (scalarLaw n) :=
    measurePreserving_pi _ _ fun _ => hrow
  let E := {g : Fin n → ℝ | z < |centeredChiSquare g / n|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (by dsimp [centeredChiSquare]; fun_prop)
  have hpre : {X : Design n p | z < |quadraticLoss (sampleCovariance X - 1) v|} = score ⁻¹' E := by
    ext X
    have he : quadraticLoss (sampleCovariance X - 1) v = quadraticLoss (sampleCovariance X) v -
      quadraticLoss 1 v := by
      simp only [quadraticLoss, sub_mulVec, dotProduct_sub]
    have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have heq : quadraticLoss (sampleCovariance X - 1) v = centeredChiSquare (score X) / n := by
      rw [he, hq, quadraticLoss_sampleCovariance_eq]
      simp only [centeredChiSquare, score, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    simp only [mem_ofPred_eq, heq, mem_preimage, E]
  rw [hpre, ← Measure.map_apply hmap.measurable hE, hmap.map_eq]
  exact centeredChiSquare_empirical_sharp_tail hn hz

end Papers.arxiv_2612_42617
