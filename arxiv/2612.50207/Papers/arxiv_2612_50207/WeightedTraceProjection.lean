/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedPosteriorMatrix
public import Papers.arxiv_2612_50207.BlockNormalization
import Mathlib.Tactic

/-! # The two projections in the weighted overlap equations of Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "Θ" => SphericalParameters p q
local notation "Mat" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "W" => (fun θ : Θ ↦ posteriorJoined (U θ) (V θ))

/-- The projection orthogonal to the fitted unit direction in the first view. -/
noncomputable def posteriorTraceProjectionX (a : E) : Mat :=
  fromBlocks (1 - vecMulVec a.ofLp a.ofLp) 0 0 0

/-- The projection orthogonal to the fitted unit direction in the second view. -/
noncomputable def posteriorTraceProjectionY (b : F) : Mat :=
  fromBlocks 0 0 0 (1 - vecMulVec b.ofLp b.ofLp)

private theorem complement_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) (ha : a = 0 ∨ ‖a‖ = 1) :
    let D := (1 : Matrix ι ι ℝ) - vecMulVec a.ofLp a.ofLp
    D * D = D := by
  dsimp only
  rcases ha with rfl | ha
  · simp
  · have h : a.ofLp ⬝ᵥ a.ofLp = 1 := by rw [dot_self_eq_normSq, ha, one_pow]
    rw [sub_mul, mul_sub, one_mul, one_mul, mul_sub, mul_one, vecMulVec_mul_vecMulVec,
      h, one_smul]
    abel

private theorem norm_le_of_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hs : Pᴴ = P) (hi : P * P = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [hs, hi] at h
  nlinarith [sq_nonneg (‖P‖ - 1)]

/-- The first-view projection is contractive, including the zero-block convention. -/
theorem posteriorTraceProjectionX_norm_le (a : E) (ha : a = 0 ∨ ‖a‖ = 1) :
    ‖posteriorTraceProjectionX (q := q) a‖ ≤ 1 := by
  apply norm_le_of_projection
  · simp [posteriorTraceProjectionX, fromBlocks_transpose, transpose_vecMulVec]
  · simp [posteriorTraceProjectionX, fromBlocks_multiply, complement_idempotent a ha]

/-- The second-view projection is contractive, including the zero-block convention. -/
theorem posteriorTraceProjectionY_norm_le (b : F) (hb : b = 0 ∨ ‖b‖ = 1) :
    ‖posteriorTraceProjectionY (p := p) b‖ ≤ 1 := by
  apply norm_le_of_projection
  · simp [posteriorTraceProjectionY, fromBlocks_transpose, transpose_vecMulVec]
  · simp [posteriorTraceProjectionY, fromBlocks_multiply, complement_idempotent b hb]

/-- Taking the projection after normalizing a raw first block is always contractive. -/
theorem posteriorTraceProjectionX_normalize_norm_le (x : E) :
    ‖posteriorTraceProjectionX (q := q) (normalize x)‖ ≤ 1 := by
  apply posteriorTraceProjectionX_norm_le
  by_cases hx : x = 0
  · exact Or.inl ((normalize_eq_zero_iff x).mpr hx)
  · exact Or.inr (norm_normalize hx)

/-- Taking the projection after normalizing a raw second block is always contractive. -/
theorem posteriorTraceProjectionY_normalize_norm_le (y : F) :
    ‖posteriorTraceProjectionY (p := p) (normalize y)‖ ≤ 1 := by
  apply posteriorTraceProjectionY_norm_le
  by_cases hy : y = 0
  · exact Or.inl ((normalize_eq_zero_iff y).mpr hy)
  · exact Or.inr (norm_normalize hy)

private theorem complement_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a x : EuclideanSpace ℝ ι) :
    ((1 : Matrix ι ι ℝ) - vecMulVec a.ofLp a.ofLp) *ᵥ x.ofLp =
      x.ofLp - (a.ofLp ⬝ᵥ x.ofLp) • a.ofLp := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

private theorem complement_normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    ((1 : Matrix ι ι ℝ) - vecMulVec (normalize x).ofLp (normalize x).ofLp) *ᵥ x.ofLp = 0 := by
  rw [complement_mulVec, sub_eq_zero]
  have h : (normalize x).ofLp ⬝ᵥ x.ofLp = ‖x‖ := by
    change ⟪x,normalize x⟫_ℝ = ‖x‖
    by_cases hx : x = 0
    · simp [hx]
    · conv_lhs => lhs; rw [← norm_smul_normalize x]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normalize hx, one_pow, mul_one]
  rw [h]
  exact congrArg ofLp (norm_smul_normalize x).symm

/-- Removing the normalized first block annihilates the distinguished vector. -/
theorem posteriorTraceProjectionX_normalize_mulVec (w : (I ⊕ J) → ℝ) :
    posteriorTraceProjectionX (normalize (toLp 2 (w ∘ Sum.inl))) *ᵥ w = 0 := by
  simp only [posteriorTraceProjectionX, fromBlocks_mulVec, zero_mulVec, add_zero]
  rw [complement_normalize (toLp 2 (w ∘ Sum.inl))]
  ext (i | j) <;> rfl

/-- Removing the normalized second block annihilates the distinguished vector. -/
theorem posteriorTraceProjectionY_normalize_mulVec (w : (I ⊕ J) → ℝ) :
    posteriorTraceProjectionY (normalize (toLp 2 (w ∘ Sum.inr))) *ᵥ w = 0 := by
  simp only [posteriorTraceProjectionY, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
  rw [complement_normalize (toLp 2 (w ∘ Sum.inr))]
  ext (i | j) <;> rfl

private theorem complement_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
    x.ofLp ⬝ᵥ (((1 : Matrix ι ι ℝ) - vecMulVec a.ofLp a.ofLp) *ᵥ x.ofLp) =
      1 - ⟪a,x⟫_ℝ ^ 2 := by
  rw [complement_mulVec, dotProduct_sub, dotProduct_smul, dot_self_eq_normSq, hx, one_pow,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm a.ofLp x.ofLp]
  simp only [smul_eq_mul, sq]

private theorem trace_weighted_expectation (μ : Measure Θ) [IsProbabilityMeasure μ]
    (g : E × F → ℝ) (hg : Continuous g) (P : Mat) :
    (P * posteriorWeightedSecondMoment μ g).trace =
      ∫ θ, g (U θ,V θ) * (W θ ⬝ᵥ (P *ᵥ W θ)) ∂μ := by
  let f := fun (i j : I ⊕ J) (θ : Θ) ↦ P i j * (g (U θ,V θ) * W θ j * W θ i)
  have hw (i : I ⊕ J) : Continuous (fun θ : Θ ↦ W θ i) :=
    (posteriorJoined_coordinate_contDiff i).continuous.comp
      (show Continuous (fun θ : Θ ↦ (U θ,V θ)) by fun_prop)
  have hpair : Continuous (fun θ : Θ ↦ (U θ,V θ)) := by fun_prop
  have hf (i j : I ⊕ J) : Integrable (f i j) μ :=
    (continuous_const.mul (((hg.comp hpair).mul (hw j)).mul (hw i))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h (θ : Θ) : g (U θ,V θ) * (W θ ⬝ᵥ (P *ᵥ W θ)) = ∑ i, ∑ j, f i j θ := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hf _ j]
  simp [trace, diag, Matrix.mul_apply, posteriorWeightedSecondMoment, f, integral_const_mul]

/-- Tracing the weighted second moment against the first-view projection gives the
posterior mean of the weight times one minus the squared overlap. -/
theorem posteriorTraceProjectionX_trace (μ : Measure Θ) [IsProbabilityMeasure μ]
    (g : E × F → ℝ) (hg : Continuous g) (a : E) :
    (posteriorTraceProjectionX a * posteriorWeightedSecondMoment μ g).trace =
      ∫ θ, g (U θ,V θ) * (1 - ⟪a,U θ⟫_ℝ ^ 2) ∂μ := by
  rw [trace_weighted_expectation μ g hg]
  apply integral_congr_ae
  refine .of_forall fun θ ↦ congrArg (_ * ·) ?_
  simp only [posteriorTraceProjectionX, fromBlocks_mulVec, zero_mulVec, add_zero,
    dotProduct_block]
  change (U θ).ofLp ⬝ᵥ ((1 - vecMulVec a.ofLp a.ofLp) *ᵥ (U θ).ofLp) +
    (V θ).ofLp ⬝ᵥ 0 = _
  rw [dotProduct_zero, add_zero, complement_quad a (U θ) (mem_sphere_zero_iff_norm.mp θ.1.property)]

/-- The same trace in the second view gives the weighted squared-overlap deficit. -/
theorem posteriorTraceProjectionY_trace (μ : Measure Θ) [IsProbabilityMeasure μ]
    (g : E × F → ℝ) (hg : Continuous g) (b : F) :
    (posteriorTraceProjectionY b * posteriorWeightedSecondMoment μ g).trace =
      ∫ θ, g (U θ,V θ) * (1 - ⟪b,V θ⟫_ℝ ^ 2) ∂μ := by
  rw [trace_weighted_expectation μ g hg]
  apply integral_congr_ae
  refine .of_forall fun θ ↦ congrArg (_ * ·) ?_
  simp only [posteriorTraceProjectionY, fromBlocks_mulVec, zero_mulVec, zero_add,
    dotProduct_block]
  change (U θ).ofLp ⬝ᵥ 0 + (V θ).ofLp ⬝ᵥ ((1 - vecMulVec b.ofLp b.ofLp) *ᵥ (V θ).ofLp) = _
  rw [dotProduct_zero, zero_add, complement_quad b (V θ) (mem_sphere_zero_iff_norm.mp θ.2.property)]

end Papers.arxiv_2612_50207
