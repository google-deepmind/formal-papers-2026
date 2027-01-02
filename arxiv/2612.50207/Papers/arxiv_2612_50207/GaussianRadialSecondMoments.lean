/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorRadialDerivatives
public import Papers.arxiv_2612_50207.SampleCentering
public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
public import Papers.arxiv_2612_50207.GaussianInnovationProductMoment
import Mathlib.Tactic

/-! # Second moments of the radial derivatives at the true directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory

/-- A bilinear form in a block of the empirical Gram matrix is the average of the
products of the corresponding row scores. -/
theorem gram_block_score {n : ℕ} {I A B : Type*} [Fintype A] [Fintype B]
    (Z : Matrix (Fin n) I ℝ) (f : A → I) (g : B → I) (u : A → ℝ) (v : B → ℝ) :
    u ⬝ᵥ ((empiricalGram Z).submatrix f g *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ i, (u ⬝ᵥ (Z i ∘ f)) * (v ⬝ᵥ (Z i ∘ g)) := by
  let X := Z.submatrix id f
  let Y := Z.submatrix id g
  have h : (empiricalGram Z).submatrix f g = (n : ℝ)⁻¹ • (Xᵀ * Y) := rfl
  rw [h, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  congr 1
  change (∑ i, ((Z i ∘ g) ⬝ᵥ v) * ((Z i ∘ f) ⬝ᵥ u)) = _
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dotProduct_comm (Z i ∘ g), dotProduct_comm (Z i ∘ f), mul_comm]

private theorem innovation_algebra {n : ℕ} (hn : 0 < n) (ρ : ℝ) (hρ : |ρ| < 1)
    (x y : Fin n → ℝ) :
    (ρ * ((n : ℝ)⁻¹ * ∑ i, x i * y i) - ρ^2 * ((n : ℝ)⁻¹ * ∑ i, x i * x i)) /
      (1-ρ^2) = ρ / (n * Real.sqrt (1-ρ^2)) *
        ∑ i, x i * ((y i - ρ*x i) / Real.sqrt (1-ρ^2)) := by
  let s := Real.sqrt (1-ρ^2)
  have hpos : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s^2 = 1-ρ^2 := Real.sq_sqrt hpos.le
  have hsum : (∑ i, x i * ((y i - ρ*x i)/s)) =
      ((∑ i, x i * y i) - ρ * ∑ i, x i * x i)/s := by
    calc
      _ = ∑ i, (x i * y i - ρ * (x i * x i)) / s :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.mul_sum]
  change _ = ρ / (n*s) * ∑ i, x i * ((y i - ρ*x i)/s)
  rw [hsum, ← hs2]
  field_simp [hs.ne', (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

/-- The two radial derivatives on the original Gram matrix equal sums of the
forward and reverse innovation products, each with the original divisor n. -/
theorem empirical_radial_innovation_products {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (Z : Matrix (Fin n) (I ⊕ J) ℝ) (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J)
    (ρ : ℝ) (hn : 0 < n) (hρ : |ρ| < 1) :
    let x := fun i ↦ u.ofLp ⬝ᵥ (fun k ↦ Z i (Sum.inl k))
    let y := fun i ↦ v.ofLp ⬝ᵥ (fun k ↦ Z i (Sum.inr k))
    posteriorRadialX (empiricalGram Z) ρ u v = ρ / (n * Real.sqrt (1-ρ^2)) *
      ∑ i, x i * ((y i - ρ*x i) / Real.sqrt (1-ρ^2)) ∧
    posteriorRadialY (empiricalGram Z) ρ u v = ρ / (n * Real.sqrt (1-ρ^2)) *
      ∑ i, y i * ((x i - ρ*y i) / Real.sqrt (1-ρ^2)) := by
  intro x y
  constructor
  · unfold posteriorRadialX
    change (ρ * (u.ofLp ⬝ᵥ ((empiricalGram Z).submatrix Sum.inl Sum.inr *ᵥ v.ofLp)) -
      ρ^2 * (u.ofLp ⬝ᵥ ((empiricalGram Z).submatrix Sum.inl Sum.inl *ᵥ u.ofLp))) / _ = _
    rw [gram_block_score, gram_block_score]
    exact innovation_algebra hn ρ hρ x y
  · unfold posteriorRadialY
    change (ρ * (v.ofLp ⬝ᵥ ((empiricalGram Z).submatrix Sum.inr Sum.inl *ᵥ u.ofLp)) -
      ρ^2 * (v.ofLp ⬝ᵥ ((empiricalGram Z).submatrix Sum.inr Sum.inr *ᵥ v.ofLp))) / _ = _
    rw [gram_block_score, gram_block_score]
    exact innovation_algebra hn ρ hρ y x

/-- Under the true spherical covariance, each empirical radial derivative has
second moment ρ²/[n(1−ρ²)]. The observations have known zero mean. -/
theorem gaussian_radial_second_moments {n p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (u : EuclideanSpace ℝ (Fin (p+1))) (v : EuclideanSpace ℝ (Fin (q+1)))
    (ρ : ℝ) (hn : 0 < n) (hρ : |ρ| < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hi : iIndepFun R μ)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian 0 (SphericalDesign.covariance ρ u v)) μ) :
    let S := fun ω ↦ empiricalGram (fun i ↦ (R i ω).ofLp)
    let X := fun ω ↦ posteriorRadialX (S ω) ρ u v ^ 2
    let Y := fun ω ↦ posteriorRadialY (S ω) ρ u v ^ 2
    (Integrable X μ ∧ (∫ ω, X ω ∂μ) = ρ^2 / (n * (1-ρ^2))) ∧
      (Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = ρ^2 / (n * (1-ρ^2))) := by
  intro S X Y
  let x := fun i ω ↦ u.ofLp ⬝ᵥ (fun k ↦ R i ω (Sum.inl k))
  let y := fun i ω ↦ v.ofLp ⬝ᵥ (fun k ↦ R i ω (Sum.inr k))
  let zx := fun i ω ↦ (y i ω - ρ * x i ω) / Real.sqrt (1-ρ^2)
  let zy := fun i ω ↦ (x i ω - ρ * y i ω) / Real.sqrt (1-ρ^2)
  obtain ⟨⟨hix,hlx⟩,hiy,hly⟩ := posterior_gaussian_innovations μ R u v ρ hu hv hρ hi hl
  have hforms ω := empirical_radial_innovation_products (fun i ↦ (R i ω).ofLp) u v ρ hn hρ
  have hx : X = (fun ω ↦ (ρ / (n * Real.sqrt (1-ρ^2)) * ∑ i, x i ω * zx i ω)^2) :=
    funext fun ω ↦ congrArg (fun a : ℝ ↦ a ^ 2) (hforms ω).1
  have hy : Y = (fun ω ↦ (ρ / (n * Real.sqrt (1-ρ^2)) * ∑ i, y i ω * zy i ω)^2) :=
    funext fun ω ↦ congrArg (fun a : ℝ ↦ a ^ 2) (hforms ω).2
  rw [hx, hy]
  exact ⟨gaussian_scaled_innovation_product_sum_sq μ x zx hix hlx hn hρ,
    gaussian_scaled_innovation_product_sum_sq μ y zy hiy hly hn hρ⟩

end Papers.arxiv_2612_50207
