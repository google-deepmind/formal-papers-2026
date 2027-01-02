/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLinearForm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! # Gaussian fourth moments for projected scores -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator RealInnerProductSpace NNReal

/-- The centered Gaussian fourth moment, including zero variance. -/
theorem gaussianReal_fourth_moment (v : ℝ≥0) : ∫ x : ℝ, x^4 ∂gaussianReal 0 v = 3*(v:ℝ)^2 := by
  let c : ℝ := v
  let F := fun t : ℝ ↦ rexp (c*t^2/2)
  have hF (t : ℝ) : HasDerivAt F (c*t*F t) t := by
    convert (((((hasDerivAt_id t).pow 2).const_mul c).div_const 2).exp) using 1 <;>
      dsimp [F]; ring
  let P₂ := fun t : ℝ ↦ c+c^2*t^2
  let P₃ := fun t : ℝ ↦ 3*c^2*t+c^3*t^3
  have d₁ : deriv F = fun t ↦ c*t*F t := funext fun t ↦ (hF t).deriv
  have d₂ : deriv (fun t ↦ c*t*F t) = fun t ↦ P₂ t * F t := by
    funext t
    convert ((((hasDerivAt_id t).const_mul c).mul (hF t)).deriv) using 1 <;>
      first | rfl | (dsimp [P₂]; ring)
  have h₂ (t : ℝ) : HasDerivAt P₂ (2*c^2*t) t := by
    convert ((((hasDerivAt_id t).pow 2).const_mul (c^2)).const_add c) using 1 <;>
      dsimp [P₂]; ring
  have d₃ : deriv (fun t ↦ P₂ t*F t) = fun t ↦ P₃ t*F t := by
    funext t
    convert ((h₂ t).mul (hF t)).deriv using 1
    dsimp [P₂,P₃]
    ring
  have h₃ : HasDerivAt P₃ (3*c^2) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul (3*c^2)).add
      (((hasDerivAt_id (0:ℝ)).pow 3).const_mul (c^3))) using 1 <;> first | rfl | simp
  calc
    _ = iteratedDeriv 4 (mgf id (gaussianReal 0 v)) 0 := by
      rw [iteratedDeriv_mgf_zero (by simp)]
      rfl
    _ = deriv (deriv (deriv (deriv F))) 0 := by
      simp [mgf_id_gaussianReal, iteratedDeriv_succ, iteratedDeriv_zero, F, c]
    _ = _ := by
      rw [d₁,d₂,d₃]
      change deriv (P₃ * F) 0 = _
      rw [(h₃.mul (hF 0)).deriv]
      simp [P₃,F,c]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fourth_projection {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {M : ℝ}
    (hM : ‖S‖ ≤ M) (u : EuclideanSpace ℝ ι) :
    let μ := multivariateGaussian 0 S
    MemLp (fun z : EuclideanSpace ℝ ι ↦ ⟪u,z⟫^2) 2 μ ∧
      (∫ z, ⟪u,z⟫^4 ∂μ) ≤ 3*(M*‖u‖^2)^2 := by
  intro μ
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ u
  have hmean : μ[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id]
    simp [μ]
  have hv : Var[L; μ] = u ⬝ᵥ (S *ᵥ u) :=
    (covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id u).symm.trans
      (covarianceBilin_multivariateGaussian hS u u)
  have hbound : Var[L; μ] ≤ M*‖u‖^2 := by
    rw [hv, ← inner_toEuclideanCLM]
    calc
      _ ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) S u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) S).le_opNorm u) (norm_nonneg _)
      _ = ‖S‖ * ‖u‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  let v := (Var[L; μ]).toNNReal
  have hv' : (v : ℝ) ≤ M*‖u‖^2 := by
    simpa [v, Real.toNNReal_of_nonneg (variance_nonneg _ _)] using hbound
  have hL : HasLaw L (gaussianReal 0 v) μ :=
    ⟨L.continuous.aemeasurable, by rw [IsGaussian.map_eq_gaussianReal L, hmean]⟩
  constructor
  · apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    have hi : Integrable (fun t : ℝ ↦ t^4) (gaussianReal 0 v) :=
      integrable_pow_of_mem_interior_integrableExpSet (X := fun t : ℝ ↦ t) (by simp) 4
    change Integrable (fun z ↦ (L z^2)^2) μ
    simpa [Function.comp_def, ← pow_mul] using hL.integrable_comp hi
  · calc
      _ = ∫ t : ℝ, t^4 ∂gaussianReal 0 v := hL.integral_comp (f := fun t : ℝ ↦ t^4) (by fun_prop)
      _ = _ := gaussianReal_fourth_moment v
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg v) hv' 2) (by norm_num)

/-- Fourth moments and Cauchy–Schwarz control the product of two projections,
including when the covariance is singular or either direction vanishes. -/
theorem gaussian_projection_product_moment {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : ‖S‖ ≤ M) (u v : EuclideanSpace ℝ ι) :
    let μ := multivariateGaussian 0 S
    Integrable (fun z ↦ (⟪u,z⟫*⟪v,z⟫)^2) μ ∧
      (∫ z, (⟪u,z⟫*⟪v,z⟫)^2 ∂μ) ≤ 3*M^2*‖u‖^2*‖v‖^2 := by
  intro μ
  let f := fun (w z : EuclideanSpace ℝ ι) ↦ ⟪w,z⟫^2
  have hm (w) : MemLp (f w) 2 μ := (fourth_projection hS hM w).1
  have hM0 := (norm_nonneg S).trans hM
  have hr (w : EuclideanSpace ℝ ι) :
      √(∫ z, ⟪w,z⟫^4 ∂μ) ≤ √3*(M*‖w‖^2) := calc
    _ ≤ √(3*(M*‖w‖^2)^2) := sqrt_le_sqrt (fourth_projection hS hM w).2
    _ = _ := by rw [sqrt_mul (by norm_num : 0 ≤ (3:ℝ)),sqrt_sq (by positivity)]
  simp only [mul_pow]
  refine ⟨(hm u).integrable_mul (hm v), ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := f u) (g := f v)
    Real.HolderConjugate.two_two (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ ↦ sq_nonneg _)
    (by simpa using hm u) (by simpa using hm v)
  calc
    _ ≤ √(∫ z, ⟪u,z⟫^4 ∂μ) * √(∫ z, ⟪v,z⟫^4 ∂μ) := by
      simpa only [f,Real.rpow_two,← pow_mul,sqrt_eq_rpow] using hh
    _ ≤ (√3*(M*‖u‖^2))*(√3*(M*‖v‖^2)) :=
      mul_le_mul (hr u) (hr v) (sqrt_nonneg _) (by positivity)
    _ = (√3)^2 * (M^2*‖u‖^2*‖v‖^2) := by ring
    _ = _ := by rw [sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]; ring

end Papers.arxiv_2612_50207
