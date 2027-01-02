/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingProjectorPerturbation
public import Papers.arxiv_2612_50207.InversePerturbationBounds
import Mathlib.Tactic

/-! # Penalty dependence of the outer product of the fitted ridge direction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "M" => Matrix I I ℝ
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)

/-- The coefficient outer product wwᵀ for the selected leading generalized eigenvector. -/
noncomputable def ridgeCoefficientOuter (S : M) (dim : 2 ≤ N) (x y : ℝ) : M :=
  let w := selectedRidgeDirection x y (lead dim) S
  vecMulVec w w

/-- Whitening on both sides carries the leading orthogonal projector to wwᵀ. -/
theorem ridgeCoefficientOuter_eq_whitened_sandwich (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
    ridgeCoefficientOuter S dim x y = W * ridgeLeadingProjector S dim x y * W := by
  intro W
  have hW : Wᵀ = W := by
    simpa only [W, ridgeWhitening, conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg ((ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)⁻¹)).posSemidef.isHermitian.eq
  have hw : W *ᵥ whitenedLeadingDirection S dim x y = selectedRidgeDirection x y (lead dim) S :=
    ridgeWhitening_mulVec_whitenedLeadingDirection S hS dim hx hy
  calc
    _ = W * ridgeLeadingProjector S dim x y * Wᵀ := by
      simp only [ridgeCoefficientOuter, ridgeLeadingProjector, unitVectorProjector,
        mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hw]
    _ = _ := by rw [hW]

/-- Each outer product has rank at most one, so their difference has rank at most two. -/
theorem rank_ridgeCoefficientOuter_sub_le_two (S : M) (dim : 2 ≤ N) (x y x' y' : ℝ) :
    (ridgeCoefficientOuter S dim x y - ridgeCoefficientOuter S dim x' y').rank ≤ 2 :=
  rank_unitVectorProjector_sub_le_two _ _

/-- A positive penalty floor controls the size of the coefficient outer product. -/
theorem ridgeCoefficientOuter_opNorm_le (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    ‖ridgeCoefficientOuter S dim x y‖ ≤ 1/ℓ := by
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  let P := ridgeLeadingProjector S dim x y
  have hw : ‖W‖ ≤ 1/√ℓ :=
    ridgeWhitening_opNorm_le _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hℓ hx hy
  have hp : ‖P‖ ≤ 1 := IsStarProjection.norm_le (ridgeLeadingProjector_isStarProjection S hS dim
    (hℓ.trans_le hx) (hℓ.trans_le hy))
  rw [ridgeCoefficientOuter_eq_whitened_sandwich S hS dim (hℓ.trans_le hx) (hℓ.trans_le hy)]
  have hwp := (l2_opNorm_mul W P).trans (mul_le_mul hw hp (norm_nonneg _) (by positivity))
  apply ((l2_opNorm_mul (W*P) W).trans (mul_le_mul hwp hw (norm_nonneg _) (by positivity))).trans_eq
  calc
    _ = 1/(√ℓ)^2 := by ring
    _ = _ := by rw [sq_sqrt hℓ.le]

/-- Perturbing the whitening matrices and their leading projector gives this Lipschitz bound. -/
noncomputable def coefficientOuterLipschitzBound (M₀ ℓ g : ℝ) : ℝ :=
  1/ℓ^2 + 2*M₀/(g*ℓ^3)

/-- A gap at the first penalty suffices to bound the difference of coefficient outer products. -/
theorem ridgeCoefficientOuter_sub_opNorm_le_penalty (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {M₀ g ℓ x y x' y' : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y')
    (hgap : g ≤ leadingRidgeGap dim x y S) :
    ‖ridgeCoefficientOuter S dim x y - ridgeCoefficientOuter S dim x' y'‖ ≤
      coefficientOuterLipschitzBound M₀ ℓ g * max |x-x'| |y-y'| := by
  let W := fun a b ↦ ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ a b
  let P := ridgeLeadingProjector S dim
  let d := max |x-x'| |y-y'|
  have h₁ := hS.submatrix Sum.inl
  have h₂ := hS.submatrix Sum.inr
  have hp {a b : ℝ} (ha : ℓ ≤ a) (hb : ℓ ≤ b) : ‖P a b‖ ≤ 1 := IsStarProjection.norm_le
    (ridgeLeadingProjector_isStarProjection S hS dim (hℓ.trans_le ha) (hℓ.trans_le hb))
  have hw := ridgeWhitening_sub_opNorm_le _ _ h₁ h₂ hℓ hx hy hx' hy'
  have hproj := ridgeLeadingProjector_sub_opNorm_le_penalty S hS dim hM hg hℓ hx hy hx' hy' hgap
  rw [ridgeCoefficientOuter_eq_whitened_sandwich S hS dim (hℓ.trans_le hx) (hℓ.trans_le hy),
    ridgeCoefficientOuter_eq_whitened_sandwich S hS dim (hℓ.trans_le hx') (hℓ.trans_le hy')]
  apply (sandwich_sub_opNorm_le (W x y) (W x' y') (P x y) (P x' y')
    (ridgeWhitening_opNorm_le _ _ h₁ h₂ hℓ hx hy) (ridgeWhitening_opNorm_le _ _ h₁ h₂ hℓ hx' hy')
    (hp hx hy) (hp hx' hy')).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*(1/√ℓ)*1))
    (mul_le_mul_of_nonneg_left hproj (sq_nonneg (1/√ℓ)))).trans_eq
  change 2*(1/√ℓ)*1*(d/(2*ℓ*√ℓ)) + (1/√ℓ)^2*((2*M₀/(g*ℓ^2))*d) =
    (1/ℓ^2 + 2*M₀/(g*ℓ^3))*d
  have hsq : (1/√ℓ)^2 = 1/ℓ := by rw [div_pow, one_pow, sq_sqrt hℓ.le]
  have hfirst : 2*(1/√ℓ)*1*(d/(2*ℓ*√ℓ)) = d/ℓ^2 := by
    calc
      _ = d/(ℓ*(√ℓ)^2) := by ring
      _ = _ := by rw [sq_sqrt hℓ.le]; ring
  rw [hfirst, hsq]
  ring

/-- The same constant controls all coefficient outer products on a separated penalty set. -/
theorem ridgeCoefficientOuter_lipschitzOnWith (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {M₀ g ℓ : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ) (K : Set (ℝ × ℝ))
    (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 S) :
    LipschitzOnWith (Real.toNNReal (coefficientOuterLipschitzBound M₀ ℓ g))
      (fun z : ℝ × ℝ ↦ ridgeCoefficientOuter S dim z.1 z.2) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz t ht
  obtain ⟨hx, hy, hgap⟩ := hk z hz
  obtain ⟨hx', hy', _⟩ := hk t ht
  have hM₀ := (norm_nonneg S).trans hM
  have hnonneg : 0 ≤ coefficientOuterLipschitzBound M₀ ℓ g := by
    unfold coefficientOuterLipschitzBound
    positivity
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hnonneg]
  exact ridgeCoefficientOuter_sub_opNorm_le_penalty S hS dim hM hg hℓ hx hy hx' hy' hgap

end Papers.arxiv_2612_50207
