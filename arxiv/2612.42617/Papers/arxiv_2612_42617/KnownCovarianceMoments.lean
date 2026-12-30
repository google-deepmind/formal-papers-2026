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

public import Papers.arxiv_2612_42617.GaussianCovarianceMoment
public import Papers.arxiv_2612_42617.InstanceGainMoments
public import Papers.arxiv_2612_42617.SpectralEstimator

/-! # Estimating the retained coordinates of the whitened regression coefficient -/

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Invert the known population variances on the selected coordinates. -/
noncomputable def retainedInverse (s : Fin p → ℝ) (T : Finset (Fin p)) : Covariance p :=
  diagonal (fun i => if i ∈ T then (s i)⁻¹ else 0)

/-- Cross moments with the responses, divided by the known variances. -/
noncomputable def populationWeights (s : Fin p → ℝ) (T : Finset (Fin p)) (X : Design n p) :
    Matrix (Fin p) (Fin n) ℝ :=
  (n:ℝ)⁻¹ • (retainedInverse s T * (designMatrix X)ᵀ)

theorem measurable_populationWeights (s : Fin p → ℝ) (T : Finset (Fin p)) :
    Measurable (populationWeights (n:=n) s T) := by
  have hX : Continuous (designMatrix (n := n) (p := p)) :=
    continuous_matrix fun i j => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j).continuous.comp
      (continuous_apply i)
  exact ((continuous_const.matrix_mul hX.matrix_transpose).const_smul (n:ℝ)⁻¹).measurable

theorem diagonal_energy (s : Fin p → ℝ) (v : Feature p) :
    quadraticLoss (diagonal s) v = ∑ j, s j * (v j) ^ 2 := by
  simp only [quadraticLoss, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by
    ring
/-- Omitted coordinates have deterministic bias. The remaining error is a
centered covariance fluctuation, with no cross term because of the cutoff. -/
theorem populationWeights_bias {s : Fin p → ℝ} (T : Finset (Fin p))
    (hsT : ∀ i ∈ T, 0 < s i) (β : Feature p) (X : Design n p) :
    quadraticLoss (diagonal s) (linearResponseBias (populationWeights s T) β X) =
      (∑ i, if i ∈ T then 0 else s i * β i ^ 2) +
      quadraticLoss (retainedInverse s T) (rotateFeature (sampleCovariance X - diagonal s) β) := by
  have hx : populationWeights s T X * designMatrix X = retainedInverse s T *
    sampleCovariance X := by
    simp only [populationWeights,sampleCovariance,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  have hfit : fittedResponse β X = designMatrix X *ᵥ β.ofLp := rfl
  rw [diagonal_energy,retainedInverse,diagonal_energy,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [linearResponseBias, linearResponseFit, hfit, WithLp.ofLp_sub, WithLp.ofLp_toLp,
    mulVec_mulVec, hx, rotateFeature, sub_mulVec,
    mulVec_diagonal,Pi.sub_apply]
  rw [← mulVec_mulVec _ (retainedInverse s T)]
  simp only [retainedInverse, mulVec_diagonal]
  by_cases hi : i ∈ T
  · simp only [ite_eq_left hi]
    field_simp [(hsT i hi).ne']
    ring
  · simp [hi]

theorem populationWeights_variance {s : Fin p → ℝ} (T : Finset (Fin p))
    (hsT : ∀ i ∈ T, 0 < s i) (X : Design n p) :
    (diagonal s * (populationWeights s T X * (populationWeights s T X)ᵀ)).trace =
      (n:ℝ)⁻¹ * ∑ i ∈ T, (s i)⁻¹ * sampleCovariance X i i := by
  let A := retainedInverse s T
  have ht : Aᵀ = A := diagonal_transpose _
  have he : populationWeights s T X * (populationWeights s T X)ᵀ =
      (n:ℝ)⁻¹ • (A * sampleCovariance X * A) := by
    change ((n:ℝ)⁻¹ • (A * (designMatrix X)ᵀ)) * ((n:ℝ)⁻¹ • (A * (designMatrix X)ᵀ))ᵀ = _
    simp only [transpose_smul, transpose_mul, transpose_transpose, ht, sampleCovariance,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, diag_apply]
  rw [← Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun i => i ∈ T)
    (f:=fun i => (diagonal s * (A * sampleCovariance X * A)) i i) (by
      intro i _ hi
      by_contra h
      simp [A,retainedInverse,diagonal_mul,mul_diagonal,h] at hi)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro i hi
  simp [A,retainedInverse,diagonal_mul,mul_diagonal,hi]
  field_simp [(hsT i hi).ne']

/-- Gaussian fluctuation of a fixed linear score measured in a fixed metric. -/
theorem population_fluctuation_moment (hn : 0 < n) {K A : Covariance p}
    (hK : K.PosSemidef) (hA : A.IsHermitian) (β : Feature p) :
    let F := fun X : Design n p => quadraticLoss A (rotateFeature (sampleCovariance X - K) β)
    Integrable F (gaussianRows n K) ∧
      (∫ X, F X ∂gaussianRows n K) =
        (n:ℝ)⁻¹ * (quadraticLoss (K*A*K) β + (K*A).trace * quadraticLoss K β) := by
  let Δ := fun X : Design n p => sampleCovariance X - K
  obtain ⟨hi, hv⟩ := gaussianSampleCovariance_sandwich hn hK hA
  let φ : Covariance p →ₗ[ℝ] ℝ :=
    { toFun := fun D => quadraticLoss D β
      map_add' := fun D F => by simp [quadraticLoss, add_mulVec, dotProduct_add]
      map_smul' := fun c D => by simp [quadraticLoss, smul_mulVec, dotProduct_smul] }
  let ψ := φ.toContinuousLinearMap
  have heq (X : Design n p) : quadraticLoss A (rotateFeature (Δ X) β) = ψ (Δ X*A*Δ X) := by
    have hsym : (Δ X)ᵀ = Δ X :=
      ((sampleCovariance_posSemidef X).isHermitian.sub hK.isHermitian).isSymm.eq
    change _ = quadraticLoss (Δ X*A*Δ X) β
    simp only [quadraticLoss,rotateFeature,WithLp.ofLp_toLp]
    symm
    rw [← mulVec_mulVec _ (Δ X*A), ← mulVec_mulVec _ (Δ X), dotProduct_mulVec,
      ← mulVec_transpose, hsym]
  intro F
  have he : F = fun X => ψ (Δ X*A*Δ X) := funext heq
  rw [he]
  refine ⟨ψ.integrable_comp hi, ?_⟩
  rw [ψ.integral_comp_comm hi, hv, map_smul,map_add,map_smul]
  rfl

private theorem retained_trace {s : Fin p → ℝ} (T : Finset (Fin p))
    (hsT : ∀ i ∈ T, 0 < s i) :
    (diagonal s * retainedInverse s T).trace = T.card := by
  have he (i : Fin p) : s i * (if i ∈ T then (s i)⁻¹ else 0) = if i ∈ T then 1 else 0 := by
    split
    · rename_i hi
      simp [(hsT i hi).ne']
    · simp
  simp [retainedInverse, diagonal_mul_diagonal, Matrix.trace, he]

private theorem retained_energy_le {s : Fin p → ℝ} (hs : ∀ i, 0 ≤ s i) (T : Finset (Fin p))
    (hsT : ∀ i ∈ T, 0 < s i)
    (β : Feature p) :
    quadraticLoss (diagonal s * retainedInverse s T * diagonal s) β ≤
      T.card * quadraticLoss (diagonal s) β := by
  have he (i : Fin p) :
      s i * (if i ∈ T then (s i)⁻¹ else 0) * s i * β i ^ 2 =
      if i ∈ T then s i * β i ^ 2 else 0 := by
    split
    · rename_i hi
      simp [(hsT i hi).ne']
    · simp
  simp only [retainedInverse, diagonal_mul_diagonal, diagonal_energy, he, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun j => s j * β j ^ 2)
    (fun j _ => mul_nonneg (hs j) (sq_nonneg _)) (Finset.mem_univ i)

private theorem variance_moment (hn : 0 < n) {s : Fin p → ℝ} (hs :
    ∀ i, 0 ≤ s i) (T : Finset (Fin p))
    (hsT : ∀ i ∈ T, 0 < s i) :
    let V := fun X : Design n p =>
      (diagonal s * (populationWeights s T X * (populationWeights s T X)ᵀ)).trace
    Integrable V (gaussianRows n (diagonal s)) ∧
    (∫ X, V X ∂gaussianRows n (diagonal s)) = (n:ℝ)⁻¹ * T.card := by
  intro V
  have hi (i : Fin p) := (integrable_sampleCovariance_diag_gaussianRows n s i).const_mul (s i)⁻¹
  unfold V
  simp_rw [populationWeights_variance T hsT]
  refine ⟨(integrable_finsetSum T fun i _ => hi i).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, integral_sampleCovariance_diag_gaussianRows hn hs]
  have hsum : (∑ i ∈ T, (s i)⁻¹ * s i) = ∑ _i ∈ T, (1:ℝ) :=
    Finset.sum_congr rfl fun i hi => inv_mul_cancel₀ (hsT i hi).ne'
  rw [hsum]
  simp

/-- The expected risk costs the omitted energy plus at most
(2 times signal energy + residual variance) per retained coordinate, divided by n. -/
theorem populationWeights_expected_bound (hn : 0 < n) {s : Fin p → ℝ}
    (hs : ∀ i, 0 ≤ s i) (T : Finset (Fin p))
    (hsT : ∀ i ∈ T, 0 < s i) (β : Feature p) {v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ X : Design n p, ENNReal.ofReal
      (quadraticLoss (diagonal s) (linearResponseBias (populationWeights s T) β X) +
      v * (diagonal s * (populationWeights s T X * (populationWeights s T X)ᵀ)).trace)
      ∂gaussianRows n (diagonal s)) ≤
    ENNReal.ofReal ((∑ i, if i ∈ T then 0 else s i * β i ^ 2) +
      (2 * quadraticLoss (diagonal s) β + v) * T.card / n) := by
  let K := diagonal s
  let A := retainedInverse s T
  let B := ∑ i, if i ∈ T then 0 else s i * β i ^ 2
  have hK : K.PosSemidef := posSemidef_diagonal_iff.mpr hs
  have hA : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i => by
    split
    · exact inv_nonneg.mpr (hs i)
    · exact le_rfl
  obtain ⟨hi, he⟩ := population_fluctuation_moment hn hK hA.isHermitian β
  obtain ⟨hj, hj'⟩ := variance_moment hn hs T hsT
  simp_rw [populationWeights_bias T hsT]
  have hiB : Integrable (fun X : Design n p => B + quadraticLoss A
      (rotateFeature (sampleCovariance X - K) β)) (gaussianRows n K) := (integrable_const B).add hi
  have hall : Integrable (fun X : Design n p => B + quadraticLoss A
      (rotateFeature (sampleCovariance X - K) β) + v *
      (diagonal s * (populationWeights s T X * (populationWeights s T X)ᵀ)).trace)
      (gaussianRows n K) := hiB.add (hj.const_mul v)
  rw [← ofReal_integral_eq_lintegral_ofReal hall ?_]
  · rw [integral_add hiB (hj.const_mul v),
      integral_add (integrable_const B) hi, integral_const_mul, he, hj', integral_const,
      probReal_univ, one_smul]
    apply ENNReal.ofReal_le_ofReal
    have ht : (K*A).trace = T.card := retained_trace T hsT
    rw [ht]
    calc
      _ ≤ B + (n:ℝ)⁻¹ * (T.card * quadraticLoss K β + T.card * quadraticLoss K β) +
          v * ((n:ℝ)⁻¹ * T.card) := by
            gcongr
            exact retained_energy_le hs T hsT β
      _ = _ := by dsimp [K,B]; ring
  · refine ae_of_all _ fun X => add_nonneg (add_nonneg ?_ (quadraticLoss_nonneg hA _))
      (mul_nonneg hv ?_)
    · exact Finset.sum_nonneg fun i _ => by
        split <;> first | exact le_rfl | exact mul_nonneg (hs i) (sq_nonneg _)
    · rw [populationWeights_variance T hsT]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (inv_nonneg.mpr (hs i)) ((sampleCovariance_posSemidef X).diag_nonneg))

end Papers.arxiv_2612_42617
