/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WhitenedRidgePencil
public import Papers.arxiv_2612_50207.PenaltyRootPerturbation
import Mathlib.Tactic

/-! # Dependence of the whitened ridge pencil on the two penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- Removing the diagonal blocks of the joint Gram matrix does not increase its operator norm. -/
theorem ridgeCrossMatrix_opNorm_le (S : M) : ‖ridgeCrossMatrix S‖ ≤ ‖S‖ := by
  let J : M := diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
  have hJ : ‖J‖ ≤ 1 := by
    dsimp only [J]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro (i|j) <;> simp
  have hJS := (l2_opNorm_mul J S).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg S))
  rw [one_mul] at hJS
  have hJSJ := (l2_opNorm_mul (J*S) J).trans (mul_le_mul hJS hJ (norm_nonneg _) (norm_nonneg _))
  rw [mul_one] at hJSJ
  have hcross : (2 : ℝ) • ridgeCrossMatrix S = S - J * S * J := by
    ext (i|i) (j|j) <;>
      simp [ridgeCrossMatrix, J, mul_diagonal, diagonal_mul, toBlocks₁₂, toBlocks₂₁] <;> ring
  have h : ‖(2 : ℝ) • ridgeCrossMatrix S‖ ≤ ‖S‖ + ‖S‖ := by
    rw [hcross]
    exact (norm_sub_le S (J*S*J)).trans (add_le_add (le_refl ‖S‖) hJSJ)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
  linarith

/-- Telescoping the two whitening factors gives a bound in terms of their operator norms. -/
private theorem sandwich_sub_le (U V C : M) {w e : ℝ}
    (hU : ‖U‖ ≤ w) (hV : ‖V‖ ≤ w) (hUV : ‖U-V‖ ≤ e) :
    ‖U*C*U - V*C*V‖ ≤ 2*w*‖C‖*e := by
  have hw := (norm_nonneg U).trans hU
  have he := (norm_nonneg (U-V)).trans hUV
  have hdiff : U*C*U - V*C*V = (U-V)*C*U + V*C*(U-V) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hdiff]
  apply (norm_add_le _ _).trans
  have h₁ := (l2_opNorm_mul (U-V) C).trans (mul_le_mul_of_nonneg_right hUV (norm_nonneg C))
  have h₂ := (l2_opNorm_mul V C).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg C))
  have h₃ := (l2_opNorm_mul ((U-V)*C) U).trans
    (mul_le_mul h₁ hU (norm_nonneg _) (mul_nonneg he (norm_nonneg C)))
  have h₄ := (l2_opNorm_mul (V*C) (U-V)).trans
    (mul_le_mul h₂ hUV (norm_nonneg _) (mul_nonneg hw (norm_nonneg C)))
  exact (add_le_add h₃ h₄).trans_eq (by ring)

/-- A deterministic dimension-free Lipschitz bound for H. Only a positive lower
bound on the two penalties is needed, and the leading eigenvalue can be multiple. -/
theorem whitenedRidgePencil_sub_opNorm_le (S : M) (hS : S.PosSemidef)
    {ℓ x y x' y' : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hx' : ℓ ≤ x') (hy' : ℓ ≤ y') :
    ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ ≤
      ‖ridgeCrossMatrix S‖ / ℓ^2 * max |x-x'| |y-y'| := by
  let d := max |x-x'| |y-y'|
  have h₁ := hS.submatrix Sum.inl
  have h₂ := hS.submatrix Sum.inr
  have hU := ridgeWhitening_opNorm_le S.toBlocks₁₁ S.toBlocks₂₂ h₁ h₂ hℓ hx hy
  have hV := ridgeWhitening_opNorm_le S.toBlocks₁₁ S.toBlocks₂₂ h₁ h₂ hℓ hx' hy'
  have hUV := ridgeWhitening_sub_opNorm_le S.toBlocks₁₁ S.toBlocks₂₂ h₁ h₂ hℓ hx hy hx' hy'
  apply (sandwich_sub_le _ _ (ridgeCrossMatrix S) hU hV hUV).trans_eq
  change 2 * (1/√ℓ) * ‖ridgeCrossMatrix S‖ * (d / (2*ℓ*√ℓ)) = ‖ridgeCrossMatrix S‖ / ℓ^2 * d
  calc
    _ = ‖ridgeCrossMatrix S‖ * d / (ℓ * (√ℓ)^2) := by
      field_simp [hℓ.ne', (Real.sqrt_pos.2 hℓ).ne']
    _ = _ := by rw [Real.sq_sqrt hℓ.le]; ring

/-- On the event that the joint Gram norm is bounded by M₀, the same Lipschitz
constant M₀/ℓ² works for every penalty pair and in every dimension. -/
theorem whitenedRidgePencil_sub_opNorm_le_of_gram_bound (S : M) (hS : S.PosSemidef)
    {M₀ ℓ x y x' y' : ℝ} (hM : ‖S‖ ≤ M₀) (hℓ : 0 < ℓ) (hx : ℓ ≤ x)
    (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y') :
    ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ ≤
      M₀ / ℓ^2 * max |x-x'| |y-y'| := by
  apply (whitenedRidgePencil_sub_opNorm_le S hS hℓ hx hy hx' hy').trans
  apply mul_le_mul_of_nonneg_right _ ((abs_nonneg _).trans (le_max_left _ _))
  exact div_le_div_of_nonneg_right ((ridgeCrossMatrix_opNorm_le S).trans hM) (sq_nonneg ℓ)

/-- The Lipschitz bound applies to every ordered signed ridge root, also at ties. -/
theorem selectedRidgeRoot_sub_le_penalty (S : M) (hS : S.PosSemidef)
    {ℓ x y x' y' : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hx' : ℓ ≤ x') (hy' : ℓ ≤ y') (k : Fin (Fintype.card I)) :
    |selectedRidgeRoot x y k S - selectedRidgeRoot x' y' k S| ≤
      ‖ridgeCrossMatrix S‖ / ℓ^2 * max |x-x'| |y-y'| :=
  (selectedRidgeRoot_sub_le_whitened S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
    (hℓ.trans_le hx') (hℓ.trans_le hy') k).trans
    (whitenedRidgePencil_sub_opNorm_le S hS hℓ hx hy hx' hy')

/-- A leading gap of at least g persists with size at least g/2 at any
penalty pair within sup-norm distance gℓ²/(4M₀) in the lower-bounded penalty domain. -/
theorem leadingRidgeGap_ge_half_of_penalty_dist (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card I) {M₀ g ℓ x y x' y' : ℝ} (hM : ‖S‖ ≤ M₀)
    (hM₀ : 0 < M₀) (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hx' : ℓ ≤ x') (hy' : ℓ ≤ y') (hgap : g ≤ leadingRidgeGap dim x y S)
    (hd : max |x-x'| |y-y'| ≤ g*ℓ^2/(4*M₀)) : g/2 ≤ leadingRidgeGap dim x' y' S := by
  have h := leadingRidgeGap_sub_le_whitened S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
    (hℓ.trans_le hx') (hℓ.trans_le hy') dim
  have hp := whitenedRidgePencil_sub_opNorm_le_of_gram_bound S hS hM hℓ hx hy hx' hy'
  have hδ : M₀ / ℓ^2 * max |x-x'| |y-y'| ≤ g/4 := by
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ M₀ / ℓ^2)).trans_eq
    field_simp [hM₀.ne', hℓ.ne']
  have hh := (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left (hp.trans hδ) (by norm_num)))
  linarith only [hh, hgap]

end Papers.arxiv_2612_50207
