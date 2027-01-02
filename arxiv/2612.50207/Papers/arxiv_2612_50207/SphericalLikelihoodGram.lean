/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRadialSecondMoments
public import Papers.arxiv_2612_50207.PosteriorQuadraticScore
public import Papers.arxiv_2612_50207.SphericalPosteriorExperiment
import Mathlib.Tactic

/-! # The Gaussian log likelihood as a quadratic function of the two directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory

/-- Summing the log likelihood contributions of the individual Gaussian rows
gives the quadratic interaction formed with the original Gram matrix. -/
theorem posteriorLogTilt_empiricalGram {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (Z : Matrix (Fin n) (I ⊕ J) ℝ) (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J)
    (ρ : ℝ) :
    posteriorLogTilt (empiricalGram Z) ρ n (u, v) =
      ∑ i, let x := u.ofLp ⬝ᵥ (Z i ∘ Sum.inl)
           let y := v.ofLp ⬝ᵥ (Z i ∘ Sum.inr)
           (2 * ρ * x * y - ρ ^ 2 * (x ^ 2 + y ^ 2)) / (2 * (1 - ρ ^ 2)) := by
  classical
  cases n with
  | zero => simp [posteriorLogTilt]
  | succ m =>
    let x := fun i ↦ u.ofLp ⬝ᵥ (Z i ∘ Sum.inl)
    let y := fun i ↦ v.ofLp ⬝ᵥ (Z i ∘ Sum.inr)
    have hsum :
        (∑ i, (2 * ρ * x i * y i - ρ ^ 2 * (x i ^ 2 + y i ^ 2)) /
          (2 * (1 - ρ ^ 2))) =
        (2 * ρ * (∑ i, x i * y i) -
          ρ ^ 2 * ((∑ i, x i * x i) + ∑ i, y i * y i)) / (2 * (1 - ρ ^ 2)) := by
      rw [← Finset.sum_div]
      congr 1
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    change _ = ∑ i, (2 * ρ * x i * y i - ρ ^ 2 * (x i ^ 2 + y i ^ 2)) / _
    rw [hsum]
    unfold posteriorLogTilt posteriorJoined posteriorInteractionMatrix
    dsimp only
    rw [smul_mulVec, dotProduct_smul, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    let S := empiricalGram Z
    change (m.succ : ℝ) / 2 * ((1 - ρ ^ 2)⁻¹ *
      ((-(ρ ^ 2) * (u.ofLp ⬝ᵥ (S.submatrix Sum.inl Sum.inl *ᵥ u.ofLp)) +
        ρ * (u.ofLp ⬝ᵥ (S.submatrix Sum.inl Sum.inr *ᵥ v.ofLp))) +
       (ρ * (v.ofLp ⬝ᵥ (S.submatrix Sum.inr Sum.inl *ᵥ u.ofLp)) +
       -(ρ ^ 2) * (v.ofLp ⬝ᵥ (S.submatrix Sum.inr Sum.inr *ᵥ v.ofLp))))) = _
    dsimp only [S]
    simp_rw [gram_block_score]
    change (m.succ : ℝ) / 2 * ((1 - ρ ^ 2)⁻¹ *
      ((-(ρ ^ 2) * ((m.succ : ℝ)⁻¹ * ∑ i, x i * x i) +
        ρ * ((m.succ : ℝ)⁻¹ * ∑ i, x i * y i)) +
       (ρ * ((m.succ : ℝ)⁻¹ * ∑ i, y i * x i) +
       -(ρ ^ 2) * ((m.succ : ℝ)⁻¹ * ∑ i, y i * y i)))) = _
    simp_rw [show ∀ i, y i * x i = x i * y i from fun i ↦ mul_comm _ _]
    by_cases hρ : 1 - ρ ^ 2 = 0
    · simp [hρ]
    · have hn : (m.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hn, hρ]
      ring

/-- Joint measurability of the data-dependent log likelihood and the directions. -/
theorem measurable_spherical_sample_logTilt (n p q : ℕ) (ρ : ℝ) :
    Measurable (fun z : SphericalSample n p q × SphericalParameters p q ↦
      posteriorLogTilt (empiricalGram (fun i ↦ (z.1 i).ofLp)) ρ n (z.2.1.val, z.2.2.val)) := by
  rw [funext (fun z : SphericalSample n p q × SphericalParameters p q ↦
    posteriorLogTilt_empiricalGram (fun i ↦ (z.1 i).ofLp) z.2.1.val z.2.2.val ρ)]
  unfold dotProduct
  dsimp only [Function.comp_apply]
  fun_prop

end Papers.arxiv_2612_50207
