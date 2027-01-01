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

public import Papers.arxiv_2612_42617.CompanionColumnRank

/-!
# Transport of coordinate resolvents to the measurement covariance

Scaling the standard design by the square roots of the variance ratios gives
the law of the observed sample covariance divided by its noise variance.
The Schur identities use the unscaled held-out column of this standard design.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Standard rows with column `j` multiplied by `√(γ j)`. -/
noncomputable def weightedStandardDesign (X : Design n p) (γ : Fin p → ℝ) : Design n p :=
  transformRows (diagonal fun j => Real.sqrt (γ j)) X

@[fun_prop]
theorem continuous_weightedStandardDesign (γ : Fin p → ℝ) :
    Continuous (fun X : Design n p => weightedStandardDesign X γ) :=
  continuous_transformRows _

theorem designMatrix_weightedStandardDesign (X : Design n p) (γ : Fin p → ℝ) :
    designMatrix (weightedStandardDesign X γ) = sqrtWeightedColumns (designMatrix X) γ := by
  rw [weightedStandardDesign, designMatrix_transformRows, diagonal_transpose]
  ext k j
  simp [sqrtWeightedColumns, mul_diagonal, mul_comm]

theorem col_weightedStandardDesign (X : Design n p) (γ : Fin p → ℝ) (i : Fin p) :
    (designMatrix (weightedStandardDesign X γ)).col i =
      Real.sqrt (γ i) • (designMatrix X).col i := by
  rw [designMatrix_weightedStandardDesign]
  rfl

theorem gaussianRows_map_weightedStandardDesign (n : ℕ) (γ : Fin p → ℝ) (hγ : ∀ j, 0 ≤ γ j) :
    (gaussianRows n (1 : Covariance p)).map (fun X => weightedStandardDesign X γ) =
      gaussianRows n (diagonal γ) := by
  unfold weightedStandardDesign
  rw [gaussianRows_map_transformRows n _ PosSemidef.one, Matrix.mul_one, diagonal_transpose,
    diagonal_mul_diagonal]
  exact congrArg (fun f => gaussianRows n (diagonal f)) (funext fun j => Real.mul_self_sqrt (hγ j))

private theorem conjugate_scalar_identity (A : Covariance p) (r : ℝ) :
    (r • (1 : Covariance p)) * A * (r • (1 : Covariance p))ᵀ = (r*r) • A := by
  simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul]

/-- The matrix law of the actual sample covariance divided by `c` is realized
by the standard design with population weights `1 + d j / c`. -/
theorem measurement_rescaledCovariance_map (n : ℕ) {c : ℝ} (hc : 0 < c)
    (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (gaussianRows n (diagonal fun j => c + d j)).map (fun X => c⁻¹ • sampleCovariance X) =
      (gaussianRows n (1 : Covariance p)).map
        (fun X => sampleCovariance (weightedStandardDesign X fun j => 1 + d j / c)) := by
  let γ := fun j => 1 + d j / c
  let A := Real.sqrt c⁻¹ • (1 : Covariance p)
  have hγ : ∀ j, 0 ≤ γ j := fun j => add_nonneg zero_le_one (div_nonneg (hd j) hc.le)
  have hconj (K : Covariance p) : A * K * Aᵀ = c⁻¹ • K := by
    rw [conjugate_scalar_identity, Real.mul_self_sqrt (inv_nonneg.mpr hc.le)]
  have hdiag : A * (diagonal fun j => c + d j) * Aᵀ = diagonal γ := by
    rw [hconj, ← diagonal_smul]
    apply congrArg diagonal
    funext j
    change c⁻¹ * (c + d j) = 1 + d j / c
    field_simp
  have hactual := gaussianRows_map_transformRows n A
    (Matrix.posSemidef_diagonal_iff.mpr (fun j => add_nonneg hc.le (hd j)))
  rw [hdiag] at hactual
  have hsam (X : Design n p) : sampleCovariance (transformRows A X) = c⁻¹ • sampleCovariance X := by
    rw [sampleCovariance_transformRows, hconj]
  calc
    _ = (gaussianRows n (diagonal γ)).map sampleCovariance := by
      rw [← hactual, Measure.map_map continuous_sampleCovariance.measurable
        (continuous_transformRows _).measurable]
      exact congrArg (fun f => (gaussianRows n (diagonal fun j => c + d j)).map f)
        (funext fun X => (hsam X).symm)
    _ = _ := by
      rw [← gaussianRows_map_weightedStandardDesign n γ hγ,
        Measure.map_map continuous_sampleCovariance.measurable
          (continuous_weightedStandardDesign _).measurable]
      rfl

/-- Transport of any measurable matrix event, in particular a coordinate
resolvent or Poisson-kernel event. -/
theorem measurement_rescaledCovariance_event (n : ℕ) {c : ℝ} (hc : 0 < c)
    (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j) (B : Set (Covariance p)) (hB : MeasurableSet B) :
    gaussianRows n (diagonal fun j => c + d j) {X | c⁻¹ • sampleCovariance X ∈ B} =
      gaussianRows n (1 : Covariance p)
        {X | sampleCovariance (weightedStandardDesign X fun j => 1 + d j / c) ∈ B} := by
  have h := congrArg (fun μ : Measure (Covariance p) => μ B)
    (measurement_rescaledCovariance_map n hc d hd)
  have hm : Measurable (fun X : Design n p => c⁻¹ • sampleCovariance X) :=
    (continuous_sampleCovariance.const_smul c⁻¹).measurable
  have hw : Measurable (fun X : Design n p =>
      sampleCovariance (weightedStandardDesign X fun j => 1 + d j / c)) :=
    (continuous_sampleCovariance.comp (continuous_weightedStandardDesign _)).measurable
  change (gaussianRows n _).map _ B = (gaussianRows n _).map _ B at h
  rw [Measure.map_apply hm hB, Measure.map_apply hw hB] at h
  exact h

theorem measurable_negativeCoordinate (i : Fin p) (g : ℝ) :
    Measurable (fun S : Covariance p => g * (S+1)⁻¹ i i) := by
  have h : Measurable (fun S : Covariance p => (S+1)⁻¹) :=
    measurable_matrixInverse.comp (measurable_id.add measurable_const)
  exact measurable_const.mul h.eval_matrix

theorem measurable_complexCoordinate (i : Fin p) (g : ℝ) (z : ℂ) :
    Measurable (fun S : Covariance p => g * ((S.map Complex.ofReal - z • 1)⁻¹ i i).im) := by
  have hc : Measurable (fun S : Covariance p => S.map Complex.ofReal) :=
    .of_eval_matrix _ (fun _ _ => Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply)
  have h : Measurable (fun S : Covariance p => (S.map Complex.ofReal - z • 1)⁻¹) :=
    measurable_matrixInverse.comp (hc.sub measurable_const)
  exact measurable_const.mul (Complex.continuous_im.measurable.comp h.eval_matrix)

/-- The coordinate spectral projector is measurable on the entire matrix space. -/
theorem measurable_coordinateWindowMass (i : Fin p) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable (fun S : Covariance p => coordinateWindowMass S i J) := by
  let H := {S : Covariance p | S.IsHermitian}
  apply measurable_of_restrict_of_restrict_compl (s :=
    H) Matrix.isClosed_setOfPred_isHermitian.measurableSet
  · have h := measurable_matrixSpectralFilter (Ω := H) measurable_subtypeVal
        (fun S => S.property) (measurable_const.indicator hJ :
          Measurable (J.indicator fun _ => (1 : ℝ)))
    exact h.eval_matrix
  · have hzero (S : ↥(Hᶜ)) : coordinateWindowMass S.val i J = 0 := by
      have hh : ¬ IsSelfAdjoint S.val := S.property
      simp [coordinateWindowMass, cfc_apply_of_not_predicate _ hh]
    change Measurable (fun S : ↥(Hᶜ) => coordinateWindowMass S.val i J)
    simpa only [hzero] using (measurable_const : Measurable (fun _ : ↥(Hᶜ) => (0 : ℝ)))

/-- The expected coordinate window mass in the measurement model can be
estimated on the same weighted standard design used by the Schur identity. -/
theorem measurement_rescaledCovariance_window_integral (n : ℕ) {c : ℝ} (hc : 0 < c)
    (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j) (i : Fin p) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ X, coordinateWindowMass (c⁻¹ • sampleCovariance X) i J ∂gaussianRows n
      (diagonal fun j => c + d j)) =
      ∫ X, coordinateWindowMass (sampleCovariance (weightedStandardDesign X fun j =>
        1 + d j / c)) i J
        ∂gaussianRows n (1 : Covariance p) := by
  let f := fun S : Covariance p => coordinateWindowMass S i J
  have hf : StronglyMeasurable f := (measurable_coordinateWindowMass _ hJ).stronglyMeasurable
  have hm : Measurable (fun X : Design n p => c⁻¹ • sampleCovariance X) :=
    (continuous_sampleCovariance.const_smul c⁻¹).measurable
  have hw : Measurable (fun X : Design n p =>
      sampleCovariance (weightedStandardDesign X fun j => 1 + d j / c)) :=
    (continuous_sampleCovariance.comp (continuous_weightedStandardDesign _)).measurable
  have h := congrArg (fun μ : Measure (Covariance p) => ∫ S, f S ∂μ)
    (measurement_rescaledCovariance_map n hc d hd)
  simpa only [integral_map_of_stronglyMeasurable hm hf,
    integral_map_of_stronglyMeasurable hw hf] using h

/-- The weighted diagonal Schur identity for the standardized Gaussian realization. -/
theorem weightedStandardDesign_coordinateResolvent (X : Design n p) (γ : Fin p → ℝ)
    (i : Fin p) (hγi : 0 < γ i) (z : ℂ) (hz : z.im ≠ 0 ∨ z = -1) :
    let A := leaveOneCompanion (sqrtWeightedColumns (designMatrix X) γ) (n : ℝ)⁻¹ i
    let v := fun k => (((designMatrix X).col i k : ℝ) : ℂ)
    let q := (n : ℂ)⁻¹ * (v ⬝ᵥ ((A.map Complex.ofReal - z • 1)⁻¹ *ᵥ v))
    (γ i : ℂ) * (((sampleCovariance (weightedStandardDesign X γ)).map
      Complex.ofReal - z • 1)⁻¹ i i) =
      -1 / (z * (q + (γ i : ℂ)⁻¹)) := by
  simpa only [leaveOneQuadratic, designMatrix_weightedStandardDesign] using
    weighted_sample_coordinateResolvent (weightedStandardDesign X γ) i ((designMatrix X).col i) hγi
      (col_weightedStandardDesign X γ i) z hz

/-- At `−1` the held-out form and the full coordinate inverse are real. -/
theorem weightedStandardDesign_negativeResolvent (X : Design n p) (γ : Fin p → ℝ)
    (i : Fin p) (hγi : 0 < γ i) :
    let A := leaveOneCompanion (sqrtWeightedColumns (designMatrix X) γ) (n : ℝ)⁻¹ i
    let v := (designMatrix X).col i
    let q := (n : ℝ)⁻¹ * (v ⬝ᵥ ((A + 1)⁻¹ *ᵥ v))
    γ i * (sampleCovariance (weightedStandardDesign X γ) + 1)⁻¹ i i =
      1 / (q + (γ i)⁻¹) := by
  simpa only [designMatrix_weightedStandardDesign] using
    weighted_sample_negativeResolvent (weightedStandardDesign X γ) i ((designMatrix X).col i) hγi
      (col_weightedStandardDesign X γ i)

end Papers.arxiv_2612_42617
