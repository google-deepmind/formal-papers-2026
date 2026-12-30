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

public import Papers.arxiv_2612_42617.MeasurementStatements
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean of a complex quadratic form in a real standard Gaussian

The entries of the deterministic matrix may be complex, as they are for a
companion resolvent at a nonreal spectral parameter.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace Papers.arxiv_2612_42617

variable {ι : Type*} [Fintype ι]

/-- The bilinear form gᵀAg on real coordinates, with complex coefficients. -/
def complexQuadraticForm (A : Matrix ι ι ℂ) (g : EuclideanSpace ℝ ι) : ℂ :=
  (fun i => (g i : ℂ)) ⬝ᵥ A *ᵥ (fun i => (g i : ℂ))

private lemma complexQuadraticForm_eq_sum (A : Matrix ι ι ℂ) (g : EuclideanSpace ℝ ι) :
    complexQuadraticForm A g = ∑ i, ∑ j, A i j * ((g i * g j : ℝ) : ℂ) := by
  simp only [complexQuadraticForm, dotProduct, mulVec, Finset.mul_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The expectation of gᵀAg is the trace for a real standard Gaussian g in any finite dimension. -/
theorem integral_complexQuadraticForm_stdGaussian (A : Matrix ι ι ℂ) :
    (∫ g, complexQuadraticForm A g ∂stdGaussian (EuclideanSpace ℝ ι)) = A.trace := by
  classical
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let coord (i : ι) (g : EuclideanSpace ℝ ι) := g i
  have hcoord (i : ι) : HasLaw (coord i) (gaussianReal 0 1) μ := by
    simpa [μ, coord] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) (i := i) (PosSemidef.one : (1 :
        Matrix ι ι ℝ).PosSemidef)).hasLaw
  have hLp (i : ι) : MemLp (coord i) 2 μ := (hcoord i).memLp IsGaussian.memLp_two_id
  have hmean (i : ι) : ∫ g, coord i g ∂μ = 0 :=
    (hcoord i).integral_eq.trans (integral_id_gaussianReal ..)
  have hm (i j : ι) : (∫ g, coord i g * coord j g ∂μ) = (1 : Matrix ι ι ℝ) i j := by
    have hc := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
      (PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef) i j
    change cov[coord i, coord j; μ] = _ at hc
    simpa only [covariance_eq_sub (hLp i) (hLp j), hmean, mul_zero, sub_zero, Pi.mul_apply] using hc
  let term (i j : ι) (g : EuclideanSpace ℝ ι) := A i j * ((coord i g * coord j g : ℝ) : ℂ)
  have hterm (i j : ι) : Integrable (term i j) μ :=
    ((hLp i).integrable_mul (hLp j)).ofReal.const_mul _
  have hvalue (i j : ι) : (∫ g, term i j g ∂μ) = A i j * (((1 : Matrix ι ι ℝ) i j : ℝ) : ℂ) := by
    unfold term
    rw [integral_const_mul, integral_complex_ofReal, hm]
  rw [← multivariateGaussian_zero_one]
  simp_rw [complexQuadraticForm_eq_sum]
  change (∫ g, ∑ i, ∑ j, term i j g ∂μ) = _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
  simp_rw [integral_finsetSum _ fun j _ => hterm _ j, hvalue]
  simp [Matrix.one_apply, Matrix.trace, Matrix.diag_apply, apply_ite]

/-- Transport the quadratic-form trace identity to any space carrying a real standard Gaussian. -/
theorem integral_complexQuadraticForm_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    (A : Matrix ι ι ℂ) : (∫ ω, complexQuadraticForm A (g ω) ∂P) = A.trace := by
  apply (hg.integral_comp (f := complexQuadraticForm A) _).trans
    (integral_complexQuadraticForm_stdGaussian A)
  unfold complexQuadraticForm dotProduct mulVec
  fun_prop

end Papers.arxiv_2612_42617
