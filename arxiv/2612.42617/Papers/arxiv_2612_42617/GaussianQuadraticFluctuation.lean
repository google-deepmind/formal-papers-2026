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

public import Papers.arxiv_2612_42617.GaussianQuadraticForm
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Fluctuations of a Gaussian quadratic form

Orthogonal diagonalization reduces a real symmetric quadratic form to a sum
of independent weighted squares of standard real Gaussians. Applying this to
the real and imaginary parts gives the exact centered second moment for a
complex symmetric matrix, including the conditional independent-column bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

private theorem gaussianReal_fourth_moment :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  let f := fun x : ℝ => Real.exp (x ^ 2 / 2)
  have df (x : ℝ) : HasDerivAt f (x * f x) x := by
    have h := (((hasDerivAt_id x).pow 2).div_const 2).exp
    convert h using 1 <;> simp [f, id_eq]
    ring
  have df₁ : deriv f = fun x => x * f x := funext fun x => (df x).deriv
  have df₂ : deriv (fun x => x * f x) = fun x => (1 + x ^ 2) * f x := by
    funext x
    have h := ((hasDerivAt_id x).mul (df x)).deriv
    change deriv (fun t => t * f t) x = _ at h
    rw [h]
    dsimp
    ring
  have df₃ : deriv (fun x => (1 + x ^ 2) * f x) = fun x => (3 * x + x ^ 3) * f x := by
    funext x
    have h := ((((hasDerivAt_id x).pow 2).const_add 1).mul (df x)).deriv
    change deriv (fun t => (1 + t ^ 2) * f t) x = _ at h
    rw [h]
    dsimp
    ring
  have df₄ : deriv (fun x => (3 * x + x ^ 3) * f x) 0 = 3 := by
    have h := ((((hasDerivAt_id (0 :
      ℝ)).const_mul 3).add ((hasDerivAt_id 0).pow 3)).mul (df 0)).deriv
    change deriv (fun t => (3*t + t ^ 3) * f t) 0 = _ at h
    rw [h]
    norm_num [f]
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  change iteratedDeriv 4 f 0 = 3
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, df₁, df₂, df₃, df₄]

private theorem memLp_sq_std :
    MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  apply Integrable.of_integral_ne_zero
  change (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1) ≠ 0
  simp only [← pow_mul, gaussianReal_fourth_moment]
  norm_num

private theorem variance_sq_std :
    variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1) = 2 := by
  have htwo : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    rw [← variance_of_integral_eq_zero (X := fun x : ℝ => x) (by fun_prop) (by simp)]
    simp
  rw [variance_eq_sub memLp_sq_std]
  change (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1) - (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) ^ 2 = 2
  simp only [← pow_mul, gaussianReal_fourth_moment, htwo]
  norm_num

private theorem variance_diagonal_pi (s : Fin p → ℝ) :
    variance (fun x : Fin p → ℝ => ∑ i, s i * x i ^ 2)
        (Measure.pi (fun _ => gaussianReal 0 1)) = 2 * ∑ i, s i ^ 2 := by
  let f (i : Fin p) (x : ℝ) := s i * x ^ 2
  have h := variance_sum_pi (X := f) (μ := fun _ => gaussianReal 0 1)
    (fun i => memLp_sq_std.const_mul (s i))
  rw [← show (∑ i, fun x : Fin p → ℝ => f i (x i)) = (fun x => ∑ i, s i * x i ^ 2) by
    funext x; simp only [Finset.sum_apply, f], h, Finset.mul_sum]
  simp only [f, variance_const_mul, variance_sq_std, mul_comm (2 : ℝ)]

private theorem quadraticLoss_eigenbasis {A : Covariance p} (hA : A.IsHermitian) (x : Fin p → ℝ) :
    quadraticLoss A (∑ i, x i • hA.eigenvectorBasis i) = ∑ i, hA.eigenvalues i * x i ^ 2 := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A
  have hb (i : Fin p) : T (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
    apply WithLp.ofLp_injective
    exact hA.mulVec_eigenvectorBasis i
  rw [quadraticLoss, ← inner_toEuclideanCLM]
  change ⟪∑ i, x i • hA.eigenvectorBasis i, T (∑ i, x i • hA.eigenvectorBasis i)⟫ = _
  simp only [map_sum, map_smul, hb, inner_sum, real_inner_smul_right, sum_inner,
    real_inner_smul_left, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact variance of a quadratic form for a real symmetric matrix and a standard Gaussian. -/
theorem variance_quadraticLoss_stdGaussian {A : Covariance p} (hA : A.IsHermitian) :
    variance (quadraticLoss A) (stdGaussian (Feature p)) = 2 * ∑ i, hA.eigenvalues i ^ 2 := by
  have hmeas : Measurable (quadraticLoss A) := by
    unfold quadraticLoss dotProduct mulVec
    fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis,
    variance_map hmeas.aemeasurable (show Measurable (fun x : Fin p → ℝ =>
      ∑ i, x i • hA.eigenvectorBasis i) by fun_prop).aemeasurable]
  simpa only [Function.comp_def, quadraticLoss_eigenbasis hA] using
    (variance_diagonal_pi (s := hA.eigenvalues))

/-- The operator norm version gives order p for a bounded matrix and hence order 1/p
for a quadratic form divided by p. -/
theorem variance_quadraticLoss_stdGaussian_le {A : Covariance p} (hA : A.IsHermitian) :
    variance (quadraticLoss A) (stdGaussian (Feature p)) ≤ 2 * p * ‖A‖ ^ 2 := by
  rw [variance_quadraticLoss_stdGaussian hA, mul_assoc]
  gcongr
  calc
    _ ≤ ∑ _ : Fin p, ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have he := IsometricContinuousFunctionalCalculus.norm_spectrum_le A
        (hA.eigenvalues_mem_spectrum_real i) hA.isSelfAdjoint
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg (hA.eigenvalues i)) he 2
    _ = _ := by simp

/-- Trace centering for the real quadratic form, obtained from the complex mean formula. -/
theorem integral_quadraticLoss_stdGaussian (A : Covariance p) :
    (∫ g, quadraticLoss A g ∂stdGaussian (Feature p)) = A.trace := by
  let C := A.map (fun r : ℝ => (r : ℂ))
  have hf (g : Feature p) : complexQuadraticForm C g = (quadraticLoss A g : ℂ) := by
    simp only [complexQuadraticForm, quadraticLoss, dotProduct, mulVec, C, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have h := integral_complexQuadraticForm_stdGaussian C
  simp_rw [hf, integral_complex_ofReal] at h
  simpa only [C, Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
    Complex.re_sum, Complex.ofReal_re] using
    congrArg Complex.re h

/-- Square error about the trace for a deterministic real symmetric matrix. -/
theorem integral_sq_quadraticLoss_sub_trace_le {A : Covariance p} (hA : A.IsHermitian) :
    (∫ g, (quadraticLoss A g - A.trace) ^ 2 ∂stdGaussian (Feature p)) ≤ 2 * p * ‖A‖ ^ 2 := by
  have hmeas : Measurable (quadraticLoss A) := by unfold quadraticLoss dotProduct mulVec; fun_prop
  simpa only [variance_eq_integral hmeas.aemeasurable, integral_quadraticLoss_stdGaussian] using
    variance_quadraticLoss_stdGaussian_le hA

private theorem condDistrib_gaussian_of_indep {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Y} {g : Ω → Feature p}
    (hA : Measurable A) (hg : HasLaw g (stdGaussian (Feature p)) μ) (hi : IndepFun A g μ) :
    ∀ᵐ ω ∂μ, condDistrib g A μ (A ω) = stdGaussian (Feature p) := by
  have hκ : condDistrib g A μ =ᵐ[μ.map A] Kernel.const Y (stdGaussian (Feature p)) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hA.aemeasurable hg.aemeasurable
    rw [Measure.compProd_const]
    exact (hi.hasLaw_prod (show HasLaw A (μ.map A) μ from ⟨hA.aemeasurable, rfl⟩) hg).map_eq
  exact ae_of_ae_map hA.aemeasurable hκ

/-- Conditioning on an independent random matrix leaves the Gaussian column law unchanged.
The bound holds fiberwise, even for a matrix with no deterministic norm bound. -/
theorem conditional_quadraticLoss_fluctuation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Covariance p} {g : Ω → Feature p}
    (hA : Measurable A) (hs : ∀ᵐ ω ∂μ, (A ω).IsHermitian)
    (hg : HasLaw g (stdGaussian (Feature p)) μ) (hi : IndepFun A g μ) :
    ∀ᵐ ω ∂μ, (∫ x, (quadraticLoss (A ω) x - (A ω).trace) ^ 2 ∂condDistrib g A μ (A ω)) ≤
      2 * p * ‖A ω‖ ^ 2 := by
  filter_upwards [condDistrib_gaussian_of_indep hA hg hi, hs] with ω hω hsymm
  rw [hω]
  exact integral_sq_quadraticLoss_sub_trace_le hsymm

private theorem memLp_quadraticLoss_stdGaussian {A : Covariance p} (hA : A.IsHermitian) :
    MemLp (quadraticLoss A) 2 (stdGaussian (Feature p)) := by
  have hmeas : Measurable (quadraticLoss A) := by unfold quadraticLoss dotProduct mulVec; fun_prop
  have hmap : Measurable (fun x : Fin p → ℝ => ∑ i, x i • hA.eigenvectorBasis i) := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis,
    memLp_map_measure_iff hmeas.aestronglyMeasurable hmap.aemeasurable]
  simp only [Function.comp_def, quadraticLoss_eigenbasis hA]
  apply memLp_finsetSum
  intro i _
  exact (memLp_sq_std.const_mul (hA.eigenvalues i)).comp_measurePreserving
    (measurePreserving_eval (fun _ => gaussianReal 0 1) i)

private theorem sum_sq_eigenvalues_eq_entries {A : Covariance p} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  calc
    _ = (A * A).trace := by
      conv_rhs =>
        rw [hA.spectral_theorem, ← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
          trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
      simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, pow_two]
    _ = _ := by
      simp only [trace, diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA.isSymm.apply i j, pow_two]

/-- The real symmetric second moment is twice the sum of the squared entries. -/
theorem integral_sq_quadraticLoss_sub_trace {A : Covariance p} (hA : A.IsHermitian) :
    (∫ g, (quadraticLoss A g - A.trace) ^ 2 ∂stdGaussian (Feature p)) =
      2 * ∑ i, ∑ j, A i j ^ 2 := by
  have h := variance_quadraticLoss_stdGaussian hA
  rw [variance_eq_integral (memLp_quadraticLoss_stdGaussian hA).aemeasurable,
    integral_quadraticLoss_stdGaussian, sum_sq_eigenvalues_eq_entries hA] at h
  exact h

/-- For a complex symmetric matrix and a real Gaussian column the centered squared modulus
has expectation twice the squared Frobenius norm. Symmetry here means ordinary transpose. -/
theorem integral_norm_sq_complexQuadraticForm_sub_trace
    (A : Matrix (Fin p) (Fin p) ℂ) (hA : A.IsSymm) :
    (∫ g, ‖complexQuadraticForm A g - A.trace‖ ^ 2 ∂stdGaussian (Feature p)) =
      2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let R := A.map Complex.re
  let I := A.map Complex.im
  have hR : R.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact hA.map _
  have hI : I.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact hA.map _
  have hparts (g : Feature p) : ‖complexQuadraticForm A g - A.trace‖ ^ 2 =
      (quadraticLoss R g - R.trace) ^ 2 + (quadraticLoss I g - I.trace) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im,
      complexQuadraticForm, quadraticLoss, dotProduct, mulVec, Matrix.trace, Matrix.diag_apply,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, R, I, Matrix.map_apply,
      pow_two]
  have hint {B : Covariance p} (hB : B.IsHermitian) :
      Integrable (fun g => (quadraticLoss B g - B.trace) ^ 2) (stdGaussian (Feature p)) :=
    ((memLp_quadraticLoss_stdGaussian hB).sub (memLp_const B.trace)).integrable_sq
  simp_rw [hparts]
  rw [integral_add (hint hR) (hint hI), integral_sq_quadraticLoss_sub_trace hR,
    integral_sq_quadraticLoss_sub_trace hI, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [R, I, Matrix.map_apply, pow_two]

/-- The Frobenius second moment is bounded by dimension times the squared operator norm. -/
theorem integral_norm_sq_complexQuadraticForm_sub_trace_le
    (A : Matrix (Fin p) (Fin p) ℂ) (hA : A.IsSymm) :
    (∫ g, ‖complexQuadraticForm A g - A.trace‖ ^ 2 ∂stdGaussian (Feature p)) ≤
      2 * p * ‖A‖ ^ 2 := by
  rw [integral_norm_sq_complexQuadraticForm_sub_trace A hA, mul_assoc]
  gcongr
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, ‖A i j‖ ^ 2 ≤ ∑ _ : Fin p, ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      let e : EuclideanSpace ℂ (Fin p) := PiLp.single 2 j 1
      let T := toEuclideanCLM (𝕜 := ℂ) (n := Fin p) A
      have h : ‖T e‖ ≤ ‖A‖ := by
        rw [← l2_opNorm_toEuclideanCLM A]
        simpa only [e, PiLp.norm_single, norm_one, mul_one] using T.le_opNorm e
      have hcol : (T e).ofLp = A.col j := by
        rw [show (T e).ofLp = A *ᵥ e.ofLp from ofLp_toEuclideanCLM A e,
          PiLp.ofLp_single, mulVec_single_one]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa only [hcol, Matrix.col_apply] using hsq
    _ = _ := by simp

/-- Conditional second moment of the trace-centered error when the matrix is evaluated
from the remaining data and the held-out Gaussian column is independent of those data. -/
theorem conditional_complexQuadraticForm_fluctuation {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Y} {g : Ω → Feature p}
    (A : Y → Matrix (Fin p) (Fin p) ℂ) (hZ : Measurable Z) (hs : ∀ᵐ ω ∂μ, (A (Z ω)).IsSymm)
    (hg : HasLaw g (stdGaussian (Feature p)) μ) (hi : IndepFun Z g μ) :
    ∀ᵐ ω ∂μ, (∫ x, ‖complexQuadraticForm (A (Z ω)) x - (A (Z ω)).trace‖ ^ 2
        ∂condDistrib g Z μ (Z ω)) ≤ 2 * p * ‖A (Z ω)‖ ^ 2 := by
  filter_upwards [condDistrib_gaussian_of_indep hZ hg hi, hs] with ω hω hsymm
  rw [hω]
  exact integral_norm_sq_complexQuadraticForm_sub_trace_le _ hsymm

/-- Conditional-expectation version when the squared error is integrable. -/
theorem condExp_complexQuadraticForm_fluctuation {Ω Y : Type*} [MeasurableSpace Ω]
    [mY : MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z :
      Ω → Y} {g : Ω → Feature p}
    {A : Y → Matrix (Fin p) (Fin p) ℂ} (hA : Measurable A) (hZ : Measurable Z)
    (hs : ∀ᵐ ω ∂μ, (A (Z ω)).IsSymm) (hg : HasLaw g (stdGaussian (Feature p)) μ)
    (hi : IndepFun Z g μ)
    (hint : Integrable (fun ω => ‖complexQuadraticForm (A (Z ω)) (g ω) - (A (Z ω)).trace‖ ^ 2) μ) :
    μ[fun ω => ‖complexQuadraticForm (A (Z ω)) (g ω) - (A (Z ω)).trace‖ ^ 2 | mY.comap Z]
      ≤ᵐ[μ] fun ω => 2 * p * ‖A (Z ω)‖ ^ 2 := by
  let F (t : Y × Feature p) := ‖complexQuadraticForm (A t.1) t.2 - (A t.1).trace‖ ^ 2
  have hF : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    unfold F complexQuadraticForm dotProduct mulVec Matrix.trace Matrix.diag
    fun_prop
  exact (condExp_prod_ae_eq_integral_condDistrib (f := F) hZ hg.aemeasurable hF hint).trans_le
    (conditional_complexQuadraticForm_fluctuation A hZ hs hg hi)

end Papers.arxiv_2612_42617
