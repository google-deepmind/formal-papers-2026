/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSecondMoment
public import Papers.arxiv_2612_50207.RidgeNormalization
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! # The posterior cross moment in the identity of Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)

local notation "C" => posteriorSecondMoment μ U V

include hU hV hu hv in
private theorem posterior_cross_bilinear (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (∫ ω, ⟪x,U ω⟫_ℝ * ⟪y,V ω⟫_ℝ ∂μ) = x.ofLp ⬝ᵥ ((C).toBlocks₁₂ *ᵥ y.ofLp) := by
  classical
  let f (i : ι) (j : κ) (ω : Ω) := (x i * y j) * (U ω i * V ω j)
  have hf i j : Integrable (f i j) μ := by
    apply Integrable.const_mul
    have hi := (PiLp.continuous_apply 2 _ i).measurable.comp hU
    have hj := (PiLp.continuous_apply 2 _ j).measurable.comp hV
    apply (integrable_const (1 : ℝ)).mono' (hi.mul hj).aestronglyMeasurable
    filter_upwards [hu,hv] with ω h₁ h₂
    change ‖U ω i * V ω j‖ ≤ 1
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul ((PiLp.norm_apply_le (U ω) i).trans_eq h₁)
      ((PiLp.norm_apply_le (V ω) j).trans_eq h₂) (norm_nonneg _) zero_le_one
  have expand (ω : Ω) : ⟪x,U ω⟫_ℝ * ⟪y,V ω⟫_ℝ = ∑ i, ∑ j, f i j ω := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hf _ j]
  simp only [f, integral_const_mul, toBlocks₁₂, posteriorSecondMoment, dotProduct, mulVec,
    Finset.mul_sum, of_apply, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

include hU hV hu hv in
/-- The posterior cross moment between two unit directions has operator norm at most one. -/
theorem posterior_cross_norm_le_one [DecidableEq κ] : ‖(C).toBlocks₁₂‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le zero_le_one
  intro y x hy hx
  change ⟪toLp 2 ((C).toBlocks₁₂ *ᵥ y.ofLp),x⟫_ℝ ≤ 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change x.ofLp ⬝ᵥ ((C).toBlocks₁₂ *ᵥ y.ofLp) ≤ 1
  rw [← posterior_cross_bilinear μ U V hU hV hu hv]
  have hb : ∀ᵐ ω ∂μ, |⟪x,U ω⟫_ℝ * ⟪y,V ω⟫_ℝ| ≤ 1 := by
    filter_upwards [hu,hv] with ω huω hvω
    rw [abs_mul]
    have ha := abs_real_inner_le_norm x (U ω)
    have hb := abs_real_inner_le_norm y (V ω)
    rw [hx,huω,one_mul] at ha
    rw [hy,hvω,one_mul] at hb
    simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg _) zero_le_one
  calc
    _ ≤ |∫ ω, ⟪x,U ω⟫_ℝ * ⟪y,V ω⟫_ℝ ∂μ| := le_abs_self _
    _ ≤ ∫ ω, |⟪x,U ω⟫_ℝ * ⟪y,V ω⟫_ℝ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) hb
    _ = 1 := by simp

private theorem normSq_split (z : ι ⊕ κ → ℝ) :
    ‖toLp 2 z‖^2 = ‖toLp 2 (z ∘ Sum.inl)‖^2 + ‖toLp 2 (z ∘ Sum.inr)‖^2 := by
  simpa only [← dot_self_eq_normSq] using dotProduct_block z z

include hU hV hu hv in
/-- The block matrix on the right of the posterior identity has norm at most two. -/
theorem posterior_cross_block_norm_le_two [DecidableEq ι] [DecidableEq κ] :
    ‖fromBlocks (1 : Matrix ι ι ℝ) (C).toBlocks₁₂ (C).toBlocks₂₁ (1 : Matrix κ κ ℝ)‖ ≤ 2 := by
  have hA := posterior_cross_norm_le_one μ U V hU hV hu hv
  have htrans : (C).toBlocks₁₂ᴴ = (C).toBlocks₂₁ := by
    ext i j
    simp [conjTranspose_apply, posteriorSecondMoment, toBlocks₁₂, toBlocks₂₁, mul_comm]
  have hB : ‖(C).toBlocks₂₁‖ ≤ 1 := by rw [← htrans, l2_opNorm_conjTranspose]; exact hA
  let D := fromBlocks (0 : Matrix ι ι ℝ) (C).toBlocks₁₂ (C).toBlocks₂₁ (0 : Matrix κ κ ℝ)
  have hd : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖toLp 2 (D *ᵥ z.ofLp)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    have heq : ‖toLp 2 (D *ᵥ z.ofLp)‖^2 =
        ‖toLp 2 ((C).toBlocks₁₂ *ᵥ (z.ofLp ∘ Sum.inr))‖^2 +
        ‖toLp 2 ((C).toBlocks₂₁ *ᵥ (z.ofLp ∘ Sum.inl))‖^2 := by
      dsimp only [D]
      rw [normSq_split, fromBlocks_mulVec, zero_mulVec, zero_add, zero_mulVec, add_zero]
      rfl
    have ha := ((C).toBlocks₁₂.l2_opNorm_mulVec (toLp 2 (z.ofLp ∘ Sum.inr))).trans
      (mul_le_of_le_one_left (norm_nonneg _) hA)
    have hb := ((C).toBlocks₂₁.l2_opNorm_mulVec (toLp 2 (z.ofLp ∘ Sum.inl))).trans
      (mul_le_of_le_one_left (norm_nonneg _) hB)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [heq, show ‖z‖^2 = _ + _ from normSq_split z.ofLp]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (pow_le_pow_left₀ (norm_nonneg _) hb 2)).trans_eq (add_comm _ _)
  have hid : ‖(1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  have hsum : fromBlocks (1 : Matrix ι ι ℝ) (C).toBlocks₁₂ (C).toBlocks₂₁ (1 : Matrix κ κ ℝ) =
      1 + D := by
    dsimp only [D]
    rw [← fromBlocks_one, fromBlocks_add]
    simp
  rw [hsum]
  exact (norm_add_le 1 D).trans (by linarith)

end Papers.arxiv_2612_50207
