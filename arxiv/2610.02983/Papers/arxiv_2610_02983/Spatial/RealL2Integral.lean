module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.SpacetimeWeightedNorm

/-! Integral formulas and Cauchy--Schwarz for genuine scalar L² functions. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

theorem integral_mul_eq_L2_inner (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

theorem integral_sq_eq_bochnerL2Norm_sq (hf : MemLp f 2 μ) :
    (∫ x, f x^2 ∂μ) = (bochnerL2Norm μ f)^2 := by
  rw [bochnerL2Norm_sq_integral hf]
  simp only [Real.norm_eq_abs, sq_abs]

theorem integral_mul_sq_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  rw [integral_mul_eq_L2_inner hf hg, integral_sq_eq_bochnerL2Norm_sq hf,
    integral_sq_eq_bochnerL2Norm_sq hg, bochnerL2Norm_eq _ hf, bochnerL2Norm_eq _ hg]
  have h := sq_le_sq₀ (abs_nonneg (inner ℝ (hf.toLp f) (hg.toLp g)))
    (mul_nonneg (norm_nonneg (hf.toLp f)) (norm_nonneg (hg.toLp g)))
  simpa only [sq_abs, mul_pow] using h.mpr (abs_real_inner_le_norm _ _)

theorem abs_integral_mul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x*g x ∂μ| ≤ bochnerL2Norm μ f*bochnerL2Norm μ g := by
  rw [integral_mul_eq_L2_inner hf hg, bochnerL2Norm_eq _ hf, bochnerL2Norm_eq _ hg]
  exact abs_real_inner_le_norm _ _

end Papers.arxiv_2610_02983
