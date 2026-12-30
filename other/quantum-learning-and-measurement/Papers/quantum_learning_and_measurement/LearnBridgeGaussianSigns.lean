/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounded real scalar tests from Gaussian projections

The exponential prefactor makes the covariance independent of the
lengths of the two vectors, except through their inner product.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {u v : E}

/-- Sine of the inner product with the exponential normalization for u. -/
def signTest (g u : E) :=
  Real.exp ((‖u‖^2 - 1)/2) * Real.sin ⟪g,u⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sign_bound (hu : ‖u‖ ≤ 1) (g : E) : |signTest g u| ≤ 1 := by
  rw [signTest, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (Real.abs_sin_le_one _)
  rw [Real.exp_le_one_iff]
  nlinarith [norm_nonneg u]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_sign (u : E) : Continuous (fun g => signTest g u) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_id.inner (𝕜 := ℝ)
    (continuous_const (y := u))))

theorem cos_int (u : E) : Integrable (fun g => Real.cos ⟪g,u⟫) (stdGaussian E) :=
  Integrable.of_bound (Real.continuous_cos.comp (continuous_id.inner (𝕜 := ℝ)
    (continuous_const (y := u)))).aestronglyMeasurable 1
    (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem expected_cos (u : E) :
    ∫ g, Real.cos ⟪g,u⟫ ∂stdGaussian E = Real.exp (-‖u‖^2 / 2) := by
  have hi : Integrable (fun g => Complex.exp (↑⟪g,u⟫ * Complex.I)) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun g =>
      (Complex.norm_exp_ofReal_mul_I _).le)
  have h := integral_re hi
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h
  rw [h, ← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Complex.ofReal_re]

theorem sign_cov (u v : E) :
    ∫ g, signTest g u * signTest g v ∂stdGaussian E =
      Real.exp (-1) * Real.sinh ⟪u,v⟫ := by
  let c := Real.exp ((‖u‖^2 - 1)/2 + (‖v‖^2 - 1)/2)
  have he (g : E) : signTest g u * signTest g v =
      (c/2) * (Real.cos ⟪g,u-v⟫ - Real.cos ⟪g,u+v⟫) := by
    rw [inner_sub_right, inner_add_right, ← Real.two_mul_sin_mul_sin, signTest, signTest]
    unfold c
    rw [Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub (cos_int _) (cos_int _),
    expected_cos, expected_cos, norm_sub_sq_real, norm_add_sq_real, Real.sinh_eq]
  have h₁ : c * Real.exp (-(‖u‖^2 - 2*⟪u,v⟫ + ‖v‖^2)/2) =
      Real.exp (-1) * Real.exp ⟪u,v⟫ := by
    unfold c
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h₂ : c * Real.exp (-(‖u‖^2 + 2*⟪u,v⟫ + ‖v‖^2)/2) =
      Real.exp (-1) * Real.exp (-⟪u,v⟫) := by
    unfold c
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linarith only [h₁, h₂]

theorem sign_cov_int (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Integrable (fun g => signTest g u * signTest g v) (stdGaussian E) :=
  Integrable.of_bound ((continuous_sign u).mul (continuous_sign v)).aestronglyMeasurable 1
    (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sign_bound hu _)).trans (sign_bound hv _))


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
