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

public import Papers.arxiv_2612_42617.CovarianceConcentration
public import Papers.arxiv_2612_42617.GaussianQuadraticFluctuation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# From uniform norm deviations on ellipsoids to covariance concentration

The ellipsoid is parametrized by v ↦ B¹ᐟ²v for ‖v‖ ≤ 1. Its radius and its
Gaussian width are bounded using the operator norm and trace of B. Squaring
the uniform deviation bounds every Rayleigh quotient of the sample covariance error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Apply a rectangular matrix to a Euclidean vector, retaining the Euclidean norm on the output. -/
def euclideanMatrixAction (M : Matrix (Fin n) (Fin p) ℝ) (v : Feature p) : Feature n :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

/-- Image of a vector under the positive square root of the population covariance. -/
noncomputable def ellipsoidImage (B : Covariance p) (v : Feature p) : Feature p :=
  toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt B) v

/-- The uniform stochastic input on the ellipsoid B¹ᐟ²(Ball). The design has independent
standard Gaussian rows; the width and radius appear through their trace and norm bounds. -/
def EllipsoidNormDeviationTail (K : ℝ) : Prop :=
  ∀ {n p : ℕ} (B : Covariance p), 0 < n → B.PosSemidef → ∀ u : ℝ, 1 ≤ u →
    gaussianRows n (1 : Covariance p)
      {Z | ∃ v : Feature p, ‖v‖ ≤ 1 ∧ K * (Real.sqrt B.trace + Real.sqrt u * Real.sqrt ‖B‖) <
        |‖euclideanMatrixAction (designMatrix Z) (ellipsoidImage B v)‖ -
          Real.sqrt n * ‖ellipsoidImage B v‖|} ≤ ENNReal.ofReal (Real.exp (-u))

private theorem norm_sq_euclideanMatrixAction (M : Matrix (Fin n) (Fin p) ℝ) (v : Feature p) :
    ‖euclideanMatrixAction M v‖ ^ 2 = quadraticLoss (Mᵀ * M) v := by
  rw [EuclideanSpace.real_norm_sq_eq, quadraticLoss, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [euclideanMatrixAction, WithLp.ofLp_toLp, dotProduct, pow_two]

theorem norm_sq_ellipsoidImage {B : Covariance p} (hB : B.PosSemidef) (v : Feature p) :
    ‖ellipsoidImage B v‖ ^ 2 = quadraticLoss B v := by
  change ‖euclideanMatrixAction (CFC.sqrt B) v‖ ^ 2 = _
  rw [norm_sq_euclideanMatrixAction, (CFC.sqrt_nonneg B).posSemidef.isHermitian.isSymm.eq,
    CFC.sqrt_mul_sqrt_self B hB.nonneg]

/-- Bound on the Euclidean radius of the ellipsoid, also valid in dimension zero. -/
theorem ellipsoidImage_norm_le {B : Covariance p} (hB : B.PosSemidef) {v : Feature p}
    (hv : ‖v‖ ≤ 1) : ‖ellipsoidImage B v‖ ≤ Real.sqrt ‖B‖ := by
  calc ‖ellipsoidImage B v‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt B)‖ * ‖v‖ :=
         ContinuousLinearMap.le_opNorm _ _
       _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt B)‖ * 1 := by gcongr
       _ = _ := by rw [mul_one, l2_opNorm_toEuclideanCLM, CFC.norm_sqrt B hB.nonneg]

/-- The radius of the ellipsoid is exactly the square root of the operator norm. -/
theorem ellipsoid_radius_eq {B : Covariance p} (hB : B.PosSemidef) :
    sSup {r : ℝ | ∃ v : Feature p, ‖v‖ ≤ 1 ∧ ‖ellipsoidImage B v‖ = r} = Real.sqrt ‖B‖ := by
  have hzero : ∃ v : Feature p, ‖v‖ ≤ 1 ∧ ‖ellipsoidImage B v‖ = 0 := by
    exact ⟨0, by simp, by simp [ellipsoidImage]⟩
  apply IsLUB.sSup_eq
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact ellipsoidImage_norm_le hB hv
  · intro r hr
    have hr₀ := hr hzero
    rw [← CFC.norm_sqrt B hB.nonneg, ← l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hr₀
    exact fun v hv => hr ⟨v, hv.le, rfl⟩

/-- The support function of the ellipsoid is the norm of the square-root image. -/
theorem ellipsoid_support_eq (B : Covariance p) (g : Feature p) :
    sSup {r : ℝ | ∃ v : Feature p, ‖v‖ ≤ 1 ∧ ⟪g, ellipsoidImage B v⟫ = r} =
      ‖ellipsoidImage B g‖ := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt B)
  have hT : T.adjoint = T := by
    change star (toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt B)) = _
    rw [← map_star, (CFC.sqrt_nonneg B).posSemidef.isHermitian.star_eq]
  have hinner (v : Feature p) : ⟪g, ellipsoidImage B v⟫ = ⟪T g, v⟫ := by
    change ⟪g, T v⟫ = _
    rw [← T.adjoint_inner_left, hT]
  apply IsGreatest.csSup_eq
  constructor
  · by_cases hz : T g = 0
    · exact ⟨0, by simp, by rw [hinner, hz]; simp [show ellipsoidImage B g = T g from rfl, hz]⟩
    refine ⟨‖T g‖⁻¹ • T g, (norm_smul_inv_norm (𝕜 := ℝ) hz).le, ?_⟩
    rw [hinner, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change ‖T g‖⁻¹ * ‖T g‖ ^ 2 = ‖T g‖
    field_simp [norm_ne_zero_iff.mpr hz]
  · rintro _ ⟨v, hv, rfl⟩
    rw [hinner]
    exact (real_inner_le_norm (T g) v).trans ((mul_le_mul_of_nonneg_left hv
      (norm_nonneg _)).trans_eq
      (mul_one _))

/-- The Gaussian mean norm of the ellipsoid image, which is its Gaussian width by duality,
is at most the square root of its trace. -/
theorem integral_norm_ellipsoidImage_le {B : Covariance p} (hB : B.PosSemidef) :
    (∫ v, ‖ellipsoidImage B v‖ ∂stdGaussian (Feature p)) ≤ Real.sqrt B.trace := by
  let μ := stdGaussian (Feature p)
  let f (v : Feature p) := ‖ellipsoidImage B v‖
  have hv : MemLp f 2 μ :=
    ((toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (CFC.sqrt B)).comp_memLp'
      (IsGaussian.memLp_two_id (μ := μ))).norm
  have hm : (∫ v, f v ^ 2 ∂μ) = B.trace := by
    simp only [f, norm_sq_ellipsoidImage hB, μ, integral_quadraticLoss_stdGaussian]
  have hvar := variance_nonneg f μ
  rw [variance_eq_sub hv] at hvar
  change 0 ≤ (∫ v, f v ^ 2 ∂μ) - (∫ v, f v ∂μ) ^ 2 at hvar
  apply Real.le_sqrt_of_sq_le
  exact hm ▸ sub_nonneg.mp hvar

/-- The Gaussian width of the ellipsoid is bounded by the square root of its trace. -/
theorem ellipsoid_gaussianWidth_le {B : Covariance p} (hB : B.PosSemidef) :
    (∫ g, sSup {r : ℝ | ∃ v : Feature p, ‖v‖ ≤ 1 ∧ ⟪g, ellipsoidImage B v⟫ = r}
      ∂stdGaussian (Feature p)) ≤ Real.sqrt B.trace := by
  simpa only [ellipsoid_support_eq] using integral_norm_ellipsoidImage_le hB

/-- Uniform control of the quadratic form on the unit ball bounds a symmetric
matrix in operator norm. -/
theorem norm_le_of_quadraticLoss_bound {E : Covariance p} (hE : E.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ v : Feature p, ‖v‖ ≤ 1 → |quadraticLoss E v| ≤ t) :
    ‖E‖ ≤ t := by
  rw [← cfc_id ℝ E hE.isSelfAdjoint]
  refine norm_cfc_le ht fun x hx => ?_
  obtain ⟨i, rfl⟩ := hE.spectrum_real_eq_range_eigenvalues ▸ hx
  have hx := h (hE.eigenvectorBasis i) (le_of_eq (hE.eigenvectorBasis.orthonormal.1 i))
  have he : hE.eigenvalues i = quadraticLoss E (hE.eigenvectorBasis i) := by
    simpa only [quadraticLoss, Pi.star_def, star_trivial,
      RCLike.re_to_real] using hE.eigenvalues_eq i
  simpa only [id_eq, Real.norm_eq_abs, he] using hx

private theorem gram_error_quadraticLoss (Z : Design n p) {B : Covariance p} (hB : B.PosSemidef)
    (v : Feature p) :
    quadraticLoss (sampleCovariance (transformRows (CFC.sqrt B) Z) - B) v =
      ‖euclideanMatrixAction (designMatrix Z) (ellipsoidImage B v)‖ ^ 2 / n -
        ‖ellipsoidImage B v‖ ^ 2 := by
  have hsample (X : Design n p) : quadraticLoss (sampleCovariance X) v =
      ‖euclideanMatrixAction (designMatrix X) v‖ ^ 2 / n := by
    rw [norm_sq_euclideanMatrixAction]
    simp only [sampleCovariance, quadraticLoss, smul_mulVec, dotProduct_smul, smul_eq_mul,
      div_eq_inv_mul]
  have hact : euclideanMatrixAction (designMatrix (transformRows (CFC.sqrt B) Z)) v =
      euclideanMatrixAction (designMatrix Z) (ellipsoidImage B v) := by
    rw [designMatrix_transformRows, (CFC.sqrt_nonneg B).posSemidef.isHermitian.isSymm.eq]
    simp only [euclideanMatrixAction, ellipsoidImage, ofLp_toEuclideanCLM, mulVec_mulVec]
  rw [show quadraticLoss (sampleCovariance (transformRows (CFC.sqrt B) Z) - B) v =
      quadraticLoss (sampleCovariance (transformRows (CFC.sqrt B) Z)) v - quadraticLoss B v by
    simp only [quadraticLoss, sub_mulVec, dotProduct_sub], hsample, hact, norm_sq_ellipsoidImage hB]

private theorem gaussianRows_sqrt_image (n : ℕ) {B : Covariance p} (hB : B.PosSemidef) :
    (gaussianRows n (1 : Covariance p)).map (transformRows (CFC.sqrt B)) = gaussianRows n B := by
  rw [gaussianRows_map_transformRows n _ Matrix.PosSemidef.one, Matrix.mul_one,
    (CFC.sqrt_nonneg B).posSemidef.isHermitian.isSymm.eq, CFC.sqrt_mul_sqrt_self B hB.nonneg]

/-- Squaring a uniform matrix norm deviation on the ellipsoid controls the operator norm
of the full centered covariance error. This is a deterministic statement about any design. -/
theorem covariance_norm_le_of_ellipsoidDeviation (Z : Design n p) {B : Covariance p}
    (hB : B.PosSemidef) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (hdev : ∀ v : Feature p, ‖v‖ ≤ 1 →
      |‖euclideanMatrixAction (designMatrix Z) (ellipsoidImage B v)‖ -
        Real.sqrt n * ‖ellipsoidImage B v‖| ≤ a) :
    ‖sampleCovariance (transformRows (CFC.sqrt B) Z) - B‖ ≤
      2 * Real.sqrt ‖B‖ * (a / Real.sqrt n) + (a / Real.sqrt n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let s := Real.sqrt n
  have hs : 0 < s := Real.sqrt_pos.mpr hn'
  have hss : s ^ 2 = n := Real.sq_sqrt hn'.le
  apply norm_le_of_quadraticLoss_bound ((sampleCovariance_posSemidef
    _).isHermitian.sub hB.isHermitian)
    (by positivity)
  intro v hv
  let x := ‖euclideanMatrixAction (designMatrix Z) (ellipsoidImage B v)‖
  let y := ‖ellipsoidImage B v‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ Real.sqrt ‖B‖ := ellipsoidImage_norm_le hB hv
  have hd : |x / s - y| ≤ a / s := by
    rw [show x / s - y = (x - s * y) / s by field_simp, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hdev v hv) hs.le
  rw [gram_error_quadraticLoss Z hB]
  change |x ^ 2 / n - y ^ 2| ≤ _
  rw [show x ^ 2 / n = (x / s) ^ 2 by rw [div_pow, hss], sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (div_nonneg hx hs.le) hy), mul_comm (x / s + y)]
  calc
    _ ≤ (a / s) * (2 * Real.sqrt ‖B‖ + a / s) := by
      apply mul_le_mul hd _ (add_nonneg (div_nonneg hx hs.le) hy) (div_nonneg ha hs.le)
      linarith [(abs_le.mp hd).2]
    _ = _ := by dsimp [s]; ring

private theorem ellipsoid_threshold_le {K b d u : ℝ} {n : ℕ}
    (hK : 0 ≤ K) (hb : 0 < b) (hd : 0 ≤ d) (hu : 0 ≤ u) (hn : 0 < n) :
    let a := K * (Real.sqrt d + Real.sqrt u * Real.sqrt b)
    2 * Real.sqrt b * (a / Real.sqrt n) + (a / Real.sqrt n) ^ 2 ≤
      covarianceThreshold ((4 * K + 4 * K ^ 2) * b) (d / b) n u := by
  let a := K * (Real.sqrt d + Real.sqrt u * Real.sqrt b)
  let t := d / b + u
  let x := t / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hx : 0 ≤ x := div_nonneg ht hn'.le
  have h₁ : Real.sqrt d ≤ Real.sqrt b * Real.sqrt t := by
    rw [← Real.sqrt_mul hb.le]
    apply Real.sqrt_le_sqrt
    dsimp [t]
    rw [mul_add, show b * (d / b) = d by field_simp]
    linarith [mul_nonneg hb.le hu]
  have h₂ : Real.sqrt u * Real.sqrt b ≤ Real.sqrt b * Real.sqrt t := by
    rw [mul_comm (Real.sqrt u)]
    gcongr
    exact le_add_of_nonneg_left (div_nonneg hd hb.le)
  have hratio : Real.sqrt t / Real.sqrt n = Real.sqrt x := (Real.sqrt_div ht _).symm
  have ha : a / Real.sqrt n ≤ 2 * K * Real.sqrt b * Real.sqrt x := by
    calc a / Real.sqrt n ≤ K * (Real.sqrt b * Real.sqrt t + Real.sqrt b *
      Real.sqrt t) / Real.sqrt n := by
           dsimp [a]; gcongr
         _ = _ := by rw [← hratio]; ring
  have ha₀ : 0 ≤ a / Real.sqrt n := by dsimp [a]; positivity
  change 2 * Real.sqrt b * (a / Real.sqrt n) + (a / Real.sqrt n) ^ 2 ≤
    ((4 * K + 4 * K ^ 2) * b) * max (Real.sqrt x) x
  calc
    _ ≤ 2 * Real.sqrt b * (2 * K * Real.sqrt b * Real.sqrt x) + (2 * K *
      Real.sqrt b * Real.sqrt x) ^ 2 := by
      gcongr
    _ = 4 * K * b * Real.sqrt x + 4 * K ^ 2 * b * x := by
      calc _ = 4 * K * (Real.sqrt b) ^ 2 * Real.sqrt x + 4 * K ^ 2 *
        (Real.sqrt b) ^ 2 * (Real.sqrt x) ^ 2 := by ring
           _ = _ := by rw [Real.sq_sqrt hb.le, Real.sq_sqrt hx]
    _ ≤ 4 * K * b * max (Real.sqrt x) x + 4 * K ^ 2 * b * max (Real.sqrt x) x := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
      · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
    _ = _ := by ring

/-- A uniform Gaussian ellipsoid deviation theorem supplies the full finite-dimensional
effective-rank covariance tail. The zero covariance case is included. -/
theorem gaussianEffectiveRankTail_of_ellipsoidNormDeviation {K : ℝ} (hK : 0 ≤ K)
    (htail : EllipsoidNormDeviationTail K) : GaussianEffectiveRankTail (4 * K + 4 * K ^ 2) := by
  intro n p B hn hB u hu
  let c := covarianceThreshold ((4 * K + 4 * K ^ 2) * ‖B‖) (B.trace / ‖B‖) n u
  have hE : MeasurableSet {X : Design n p | c < ‖sampleCovariance X - B‖} :=
    measurableSet_lt measurable_const (continuous_sampleCovariance.sub
      continuous_const).norm.measurable
  change gaussianRows n B {X | c < ‖sampleCovariance X - B‖} ≤ _
  rw [← gaussianRows_sqrt_image n hB, Measure.map_apply (continuous_transformRows _).measurable hE]
  refine (measure_mono ?_).trans (htail B hn hB u hu)
  intro Z hz
  by_contra h
  let a := K * (Real.sqrt B.trace + Real.sqrt u * Real.sqrt ‖B‖)
  have hd : ∀ v : Feature p, ‖v‖ ≤ 1 →
      |‖euclideanMatrixAction (designMatrix Z) (ellipsoidImage B v)‖ -
        Real.sqrt n * ‖ellipsoidImage B v‖| ≤ a := by
    intro v hv
    exact le_of_not_gt (fun hvbad => h ⟨v, hv, hvbad⟩)
  have hle := covariance_norm_le_of_ellipsoidDeviation Z hB hn (a :=
    a) (by dsimp [a]; positivity) hd
  apply (not_lt_of_ge (hle.trans ?_)) hz
  by_cases hzero : B = 0
  · subst B
    simp [a, c, covarianceThreshold]
  exact ellipsoid_threshold_le hK (norm_pos_iff.mpr hzero) hB.trace_nonneg (by linarith) hn

end Papers.arxiv_2612_42617
