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

public import Papers.arxiv_2612_42617.GaussianCompanionComparison
public import Papers.arxiv_2612_42617.HeldOutResolventMoments
import Mathlib.Probability.Moments.Variance

/-! # First moment of the ordinary companion column error

At unit population weights a deletion changes the normalized trace by at most
`1/(n Im z)`. The independent Gaussian column contributes a mean-square
error of at most `2/(n (Im z)²)` around that deleted trace.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem measurable_complexResolvent (z : ℂ) :
    Measurable (fun A : Covariance n => (A.map Complex.ofReal - z • 1)⁻¹) := by
  have h : Measurable (fun A : Covariance n => A.map Complex.ofReal) :=
    .of_eval_matrix _ fun _ _ => Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply
  exact measurable_matrixInverse.comp (h.sub measurable_const)

private theorem measurable_normalizedTrace (z : ℂ) :
    Measurable (fun A : Covariance n => normalizedResolventTrace (A.map Complex.ofReal) z) :=
  (continuous_id.matrix_trace.measurable.comp (measurable_complexResolvent z)).div_const _

theorem measurable_ordinaryCompanionTrace (n p : ℕ) (z : ℂ) :
    Measurable (fun X : Design n p =>
      normalizedResolventTrace ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z) := by
  apply (measurable_normalizedTrace z).comp
  apply Continuous.measurable
  apply continuous_matrix
  intro a b
  simp only [isotropicCompanion, Matrix.smul_apply, smul_eq_mul, designMatrix]
  fun_prop

theorem measurable_heldOutQuadratic (n : ℕ) (γ : Fin p → ℝ) (i : Fin p) (z : ℂ) :
    Measurable (fun X : Design n p => heldOutQuadratic X γ i z) := by
  have h := (measurable_complexResolvent z).comp (measurable_deletedWeightedCompanion n γ i)
  change Measurable (fun X : Design n p =>
    ((deletedWeightedCompanion X γ i).map Complex.ofReal - z • 1)⁻¹) at h
  unfold heldOutQuadratic complexQuadraticForm dotProduct mulVec
  fun_prop

/-- Each specified column of the ordinary Gaussian design has integrable
absolute error relative to the full normalized trace, with a common bound. -/
theorem ordinaryCompanion_column_L1 (hn : 0 < n) (i : Fin p) {z : ℂ} (hz : 0 < z.im) :
    let μ := gaussianRows n (1 : Covariance p)
    let err := fun X : Design n p => ‖heldOutQuadratic X (fun _ => 1) i z -
      normalizedResolventTrace ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z‖
    Integrable err μ ∧
      (∫ X, err X ∂μ) ≤ Real.sqrt (2/(n*z.im^2)) + 1/(n*z.im) := by
  intro μ err
  let A := fun X : Design n p => deletedWeightedCompanion X (fun _ => 1) i
  let q := fun X : Design n p => heldOutQuadratic X (fun _ => 1) i z
  let m := fun X : Design n p =>
    normalizedResolventTrace ((isotropicCompanion (designMatrix X)).map Complex.ofReal) z
  let mdel := fun X => normalizedResolventTrace ((A X).map Complex.ofReal) z
  let e := fun X => ‖q X - mdel X‖
  let b := 1/((n : ℝ)*z.im)
  have hdel (X) : ‖mdel X - m X‖ ≤ b := by
    have h := (leaveOneCompanion_isotropic_trace_bounds (designMatrix X) (fun _ => 1)
      ∅ (fun _ => zero_le_one) (δ := 0) le_rfl (fun _ _ => by simp) i hz).1
    simpa [mdel, A, m, deletedWeightedCompanion, b] using h
  have hq : Measurable q := measurable_heldOutQuadratic n _ i z
  have hmdel : Measurable mdel := (measurable_normalizedTrace z).comp
    (measurable_deletedWeightedCompanion n _ i)
  have he : Measurable e := (hq.sub hmdel).norm
  obtain ⟨hsq, _, hbound⟩ := heldOutQuadratic_moments hn (fun _ => 1) i hz
  have hLp : MemLp e 2 μ := (memLp_two_iff_integrable_sq he.aestronglyMeasurable).2 hsq
  have heInt := hLp.integrable one_le_two
  have heMean : (∫ X, e X ∂μ) ≤ Real.sqrt (2/(n*z.im^2)) := by
    have hv := sub_nonneg.mp ((variance_eq_sub hLp) ▸ variance_nonneg e μ)
    exact Real.le_sqrt_of_sq_le (hv.trans hbound)
  have herr : Measurable err := (hq.sub (measurable_ordinaryCompanionTrace n p z)).norm
  have hdom (X) : err X ≤ e X + b :=
    (norm_sub_le_norm_sub_add_norm_sub (q X) (mdel X) (m X)).trans (add_le_add le_rfl (hdel X))
  have hsum : Integrable (fun X => e X + b) μ := heInt.add (integrable_const b)
  have hInt : Integrable err μ := hsum.mono' herr.aestronglyMeasurable (.of_forall fun X => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ err X from norm_nonneg _)] using hdom X)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ X, e X + b ∂μ := integral_mono hInt hsum hdom
    _ = (∫ X, e X ∂μ) + b := by rw [integral_add heInt (integrable_const _)]; simp
    _ ≤ _ := add_le_add heMean le_rfl

end Papers.arxiv_2612_42617
