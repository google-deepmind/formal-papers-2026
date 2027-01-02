/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalGaussianRows
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # Standard Gaussian innovations for the two signal projections in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory SphericalDesign
open scoped InnerProductSpace

variable {p q n : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y
local notation "E" => EuclideanSpace ℝ I

private theorem covariance_form (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ) (a b : I → ℝ) :
    a ⬝ᵥ (covariance ρ u v *ᵥ b) =
      (a ∘ Sum.inl) ⬝ᵥ (b ∘ Sum.inl) + (a ∘ Sum.inr) ⬝ᵥ (b ∘ Sum.inr) +
      ρ * ((a ∘ Sum.inl) ⬝ᵥ u) * (v ⬝ᵥ (b ∘ Sum.inr)) +
      ρ * ((a ∘ Sum.inr) ⬝ᵥ v) * (u ⬝ᵥ (b ∘ Sum.inl)) := by
  unfold SphericalDesign.covariance
  rw [fromBlocks_mulVec, dotProduct_block]
  change (a ∘ Sum.inl) ⬝ᵥ (1 *ᵥ (b ∘ Sum.inl) + (ρ • vecMulVec u v) *ᵥ (b ∘ Sum.inr)) +
    (a ∘ Sum.inr) ⬝ᵥ ((ρ • vecMulVec v u) *ᵥ (b ∘ Sum.inl) + 1 *ᵥ (b ∘ Sum.inr)) = _
  simp only [one_mulVec, dotProduct_add, smul_mulVec, vecMulVec_mulVec, dotProduct_smul,
    smul_eq_mul, op_smul_eq_mul]
  ring

private theorem unit_dot_le {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) (x : Fin k → ℝ) :
    |x ⬝ᵥ u.ofLp| ≤ ‖toLp 2 x‖ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLp, hu, one_mul]
    using abs_real_inner_le_norm u (toLp 2 x)

/-- The one-pair population covariance is positive semidefinite for all unit signal
directions and correlations of absolute value at most one. -/
theorem posterior_spherical_covariance_posSemidef (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y)
    (ρ : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hρ : |ρ| ≤ 1) :
    (covariance ρ u v).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply PosDef.one.isHermitian.fromBlocks _ PosDef.one.isHermitian
    ext i j
    simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
  · intro z
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    rw [star_trivial, covariance_form]
    change 0 ≤ x ⬝ᵥ x + y ⬝ᵥ y + ρ * (x ⬝ᵥ u.ofLp) * (v.ofLp ⬝ᵥ y) +
      ρ * (y ⬝ᵥ v.ofLp) * (u.ofLp ⬝ᵥ x)
    rw [dotProduct_comm v.ofLp y, dotProduct_comm u.ofLp x, dot_self_eq_normSq, dot_self_eq_normSq]
    have hb : |ρ * (x ⬝ᵥ u.ofLp) * (y ⬝ᵥ v.ofLp)| ≤ ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hρ).trans (unit_dot_le u hu x))
        (unit_dot_le v hv y) (abs_nonneg _) (norm_nonneg _)
    nlinarith only [(neg_le_abs _).trans hb, sq_nonneg (‖toLp 2 x‖ - ‖toLp 2 y‖)]

private theorem standard_linear_pair {j : Type*} [Fintype j] [DecidableEq j]
    (S : Matrix j j ℝ) (a b : EuclideanSpace ℝ j) (ρ : ℝ) (hρ : |ρ| < 1)
    (haa : covarianceBilin (multivariateGaussian 0 S) a a = 1)
    (hbb : covarianceBilin (multivariateGaussian 0 S) b b = 1)
    (hab : covarianceBilin (multivariateGaussian 0 S) a b = ρ) :
    HasLaw (fun z ↦ (⟪a,z⟫_ℝ, (⟪b,z⟫_ℝ - ρ * ⟪a,z⟫_ℝ) / Real.sqrt (1-ρ^2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (multivariateGaussian 0 S) := by
  let μ := multivariateGaussian 0 S
  let t := Real.sqrt (1-ρ^2)
  let d := t⁻¹ • (b - ρ • a)
  have hpos : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρ)
  have ht : 0 < t := Real.sqrt_pos.mpr hpos
  have ht2 : t^2 = 1-ρ^2 := Real.sq_sqrt hpos.le
  change covarianceBilin μ a a = 1 at haa
  change covarianceBilin μ b b = 1 at hbb
  change covarianceBilin μ a b = ρ at hab
  have hba := (covarianceBilin_comm (μ := μ) b a).trans hab
  have had : covarianceBilin μ a d = 0 := by
    simp [d, map_smul, map_sub, hab, haa]
  have hdd : covarianceBilin μ d d = 1 := by
    change covarianceBilin μ (t⁻¹ • (b-ρ • a)) (t⁻¹ • (b-ρ • a)) = 1
    simp only [map_smul, map_sub, _root_.smul_apply, _root_.sub_apply,
      smul_eq_mul, haa, hbb, hab, hba, mul_one]
    field_simp
    nlinarith only [ht2]
  let L (v : EuclideanSpace ℝ j) := innerSL ℝ v
  have hstd (v : EuclideanSpace ℝ j) (hh : covarianceBilin μ v v = 1) :
      HasLaw (L v) (gaussianReal 0 1) μ := by
    have hm : μ[L v] = 0 := by
      rw [(L v).integral_comp_id_comm IsGaussian.integrable_id]
      simp [μ]
    have hvar : Var[L v; μ] = 1 := (covarianceBilin_self IsGaussian.memLp_two_id v).symm.trans hh
    exact ⟨(L v).continuous.aemeasurable, by rw [IsGaussian.map_eq_gaussianReal (L v), hm, hvar]; simp⟩
  have hG : HasGaussianLaw (fun z ↦ (L a z,L d z)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun ((L a).prod (L d))
  have hi := hG.indepFun_of_covariance_eq_zero (show cov[L a,L d; μ] = 0 from
    (covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id a d).symm.trans had)
  have hj := (indepFun_iff_hasLaw_prodMk_prod (hstd a haa) (hstd d hdd)).1 hi
  convert hj using 1
  funext z
  congr 1
  change (⟪b,z⟫_ℝ-ρ*⟪a,z⟫_ℝ)/t = ⟪d,z⟫_ℝ
  rw [show ⟪d,z⟫_ℝ = _ from real_inner_smul_left _ _ _, inner_sub_left, real_inner_smul_left,
    div_eq_mul_inv, mul_comm]

/-- In either regression direction the signal score and its standardized Gaussian innovation
form an independent standard normal pair. The pairs are independent across observations. -/
theorem posterior_gaussian_innovations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Fin n → Ω → E)
    (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y) (ρ : ℝ)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hρ : |ρ|<1) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian 0 (covariance ρ u v)) P) :
    let x := fun i ω ↦ u.ofLp ⬝ᵥ (fun j ↦ R i ω (Sum.inl j))
    let y := fun i ω ↦ v.ofLp ⬝ᵥ (fun j ↦ R i ω (Sum.inr j))
    let A := fun i ω ↦ (x i ω, (y i ω - ρ*x i ω)/Real.sqrt (1-ρ^2))
    let B := fun i ω ↦ (y i ω, (x i ω - ρ*y i ω)/Real.sqrt (1-ρ^2))
    let γ := gaussianReal 0 1
    (iIndepFun A P ∧ ∀ i, HasLaw (A i) (γ.prod γ) P) ∧
      (iIndepFun B P ∧ ∀ i, HasLaw (B i) (γ.prod γ) P) := by
  intro x y A B γ
  let S := covariance ρ u v
  let μ := multivariateGaussian 0 S
  let a : E := toLp 2 (Sum.elim u.ofLp 0)
  let b : E := toLp 2 (Sum.elim 0 v.ofLp)
  have hS := posterior_spherical_covariance_posSemidef u v ρ hu hv hρ.le
  have huu : u.ofLp ⬝ᵥ u.ofLp = 1 := by rw [dot_self_eq_normSq, toLp_ofLp, hu, one_pow]
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by rw [dot_self_eq_normSq, toLp_ofLp, hv, one_pow]
  have H (c d : E) := covarianceBilin_multivariateGaussian (μ := 0) hS c d
  have haa : covarianceBilin μ a a = 1 := by
    rw [H, covariance_form]
    change u.ofLp ⬝ᵥ u.ofLp + (0 : Y → ℝ) ⬝ᵥ 0 +
      ρ * (u.ofLp ⬝ᵥ u.ofLp) * (v.ofLp ⬝ᵥ 0) + ρ * (0 ⬝ᵥ v.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) = _
    simp [huu]
  have hbb : covarianceBilin μ b b = 1 := by
    rw [H, covariance_form]
    change (0 : X → ℝ) ⬝ᵥ 0 + v.ofLp ⬝ᵥ v.ofLp +
      ρ * (0 ⬝ᵥ u.ofLp) * (v.ofLp ⬝ᵥ v.ofLp) + ρ * (v.ofLp ⬝ᵥ v.ofLp) * (u.ofLp ⬝ᵥ 0) = _
    simp [hvv]
  have hab : covarianceBilin μ a b = ρ := by
    rw [H, covariance_form]
    change u.ofLp ⬝ᵥ 0 + (0 : Y → ℝ) ⬝ᵥ v.ofLp +
      ρ * (u.ofLp ⬝ᵥ u.ofLp) * (v.ofLp ⬝ᵥ v.ofLp) + ρ * (0 ⬝ᵥ v.ofLp) * (u.ofLp ⬝ᵥ 0) = _
    simp [huu,hvv]
  let f (s t : E) (z : E) := (⟪s,z⟫_ℝ, (⟪t,z⟫_ℝ - ρ*⟪s,z⟫_ℝ)/Real.sqrt (1-ρ^2))
  have hpair (s t : E) (hs : covarianceBilin μ s s = 1) (ht : covarianceBilin μ t t = 1)
      (hst : covarianceBilin μ s t = ρ) :
      iIndepFun (fun i ω ↦ f s t (R i ω)) P ∧ ∀ i,
        HasLaw (fun ω ↦ f s t (R i ω)) (γ.prod γ) P := by
    refine ⟨hi.comp (fun _ ↦ f s t) (fun _ ↦ by dsimp [f]; fun_prop), fun i ↦ ?_⟩
    exact (standard_linear_pair S s t ρ hρ hs ht hst).comp (hl i)
  have ha (z : E) : ⟪a,z⟫_ℝ = u.ofLp ⬝ᵥ (fun j ↦ z (Sum.inl j)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct_block]
    change u.ofLp ⬝ᵥ _ + (0 : Y → ℝ) ⬝ᵥ _ = _
    simp [Function.comp_def]
  have hb (z : E) : ⟪b,z⟫_ℝ = v.ofLp ⬝ᵥ (fun j ↦ z (Sum.inr j)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct_block]
    change (0 : X → ℝ) ⬝ᵥ _ + v.ofLp ⬝ᵥ _ = _
    simp [Function.comp_def]
  simpa only [f, ha, hb, A, B, x, y] using
    And.intro (hpair a b haa hbb hab) (hpair b a hbb haa ((covarianceBilin_comm b a).trans hab))

end Papers.arxiv_2612_50207
