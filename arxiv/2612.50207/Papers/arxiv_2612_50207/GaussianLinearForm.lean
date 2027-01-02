/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian tails for testing a random data matrix in two fixed directions -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator RealInnerProductSpace NNReal

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- The Euclidean operator associated with a rectangular real matrix. -/
noncomputable def rectOp (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (toEuclideanLin A)

/-- Rows of observations in coordinates. -/
def rowData (R : κ → Ω → EuclideanSpace ℝ ι) (ω : Ω) : Matrix κ ι ℝ :=
  fun i j ↦ R i ω j

/-- A centered Gaussian projection has variance proxy at most ‖S‖ times the squared
length of the test vector, including for singular S. -/
theorem gaussian_projection_mgf {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {X : Ω → EuclideanSpace ℝ ι} (hlaw : HasLaw X (multivariateGaussian 0 S) P)
    (u : EuclideanSpace ℝ ι) :
    HasSubgaussianMGF (fun ω ↦ ⟪u, X ω⟫) (‖S‖₊ * ‖u‖₊ ^ 2) P := by
  let μ := multivariateGaussian 0 S
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ u
  have hmean : μ[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id]
    simp [μ]
  have hv : Var[L; μ] = u ⬝ᵥ (S *ᵥ u) := by
    exact (covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id u).symm.trans
      (covarianceBilin_multivariateGaussian hS u u)
  have hvle : Var[L; μ] ≤ ‖S‖ * ‖u‖ ^ 2 := by
    rw [hv, ← inner_toEuclideanCLM]
    calc
      _ ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) S u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) S).le_opNorm u) (norm_nonneg _)
      _ = _ := by ring
  let v := (Var[L; μ]).toNNReal
  have hL : HasLaw L (gaussianReal 0 v) μ :=
    ⟨L.continuous.aemeasurable, by rw [IsGaussian.map_eq_gaussianReal L, hmean]⟩
  have hp := hL.comp hlaw
  change HasSubgaussianMGF (L ∘ X) _ P
  rw [← HasSubgaussianMGF.id_map_iff hp.aemeasurable, hp.map_eq]
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  simp only [mgf_id_gaussianReal, zero_mul, zero_add]
  apply Real.exp_le_exp.mpr
  change (v : ℝ) * t ^ 2 / 2 ≤ (‖S‖ * ‖u‖ ^ 2) * t ^ 2 / 2
  simpa [v, Real.toNNReal_of_nonneg (variance_nonneg _ _)] using
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvle (sq_nonneg t)) (by norm_num : (0:ℝ) ≤ 2)

omit [MeasurableSpace Ω] in
private theorem test_eq_sum (R : κ → Ω → EuclideanSpace ℝ ι) (ω : Ω)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪v, rectOp (rowData R ω) u⟫ = ∑ i, v i * ⟪u, R i ω⟫ := by
  change ⟪v, toLp 2 (rowData R ω *ᵥ u)⟫ = _
  simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, rowData, mul_comm]

/-- A Chernoff bound for a fixed pair of test vectors of lengths at most two. -/
theorem gaussian_bilinear_tail [IsProbabilityMeasure P] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (R : κ → Ω → EuclideanSpace ℝ ι) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2)
    (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | t ≤ ⟪v, rectOp (rowData R ω) u⟫} ≤ exp (-s*t + 8*‖S‖*s^2) := by
  let c : ℝ≥0 := ‖S‖₊ * ‖u‖₊ ^ 2
  let cv (i : κ) : ℝ≥0 := ⟨(v i)^2, sq_nonneg _⟩
  let Y (i : κ) (ω : Ω) := v i * ⟪u, R i ω⟫
  have hI : iIndepFun Y P := hi.comp (fun i z ↦ v i * ⟪u, z⟫) (fun _ ↦ by fun_prop)
  have hY (i : κ) : HasSubgaussianMGF (Y i) (cv i * c) P :=
    (gaussian_projection_mgf hS (hlaw i) u).const_mul (v i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hI (fun i _ ↦ hY i)
  have hc : (∑ i, cv i * c) =
      ‖v‖₊ ^ 2 * c := by
    rw [← Finset.sum_mul]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_sum]
    change (∑ i, (v i)^2) = ((‖v‖₊ ^ 2 : ℝ≥0) : ℝ)
    exact (EuclideanSpace.real_norm_sq_eq v).symm.trans (by simp)
  rw [hc] at hsum
  simp_rw [test_eq_sum]
  refine (measure_ge_le_exp_mul_mgf t hs (hsum.integrable_exp_mul s)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hsum.mgf_le s) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hprod : ‖v‖ ^ 2 * ‖u‖ ^ 2 ≤ 4 * 4 :=
    mul_le_mul (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg u]) (sq_nonneg _) (by norm_num)
  change -s*t + (‖v‖ ^ 2 * (‖S‖ * ‖u‖ ^ 2)) * s^2/2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hprod (mul_nonneg (norm_nonneg S) (sq_nonneg s))]

end Papers.arxiv_2612_50207
