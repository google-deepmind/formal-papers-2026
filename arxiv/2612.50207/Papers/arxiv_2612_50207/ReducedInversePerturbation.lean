/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.InversePerturbationBounds
public import Papers.arxiv_2612_50207.ReducedInverseRepresentation
public import Papers.arxiv_2612_50207.LeadingProjectorPerturbation
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Penalty dependence of the reduced ridge inverse (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real
open scoped Matrix.Norms.L2Operator NNReal

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "M" => Matrix I I ℝ

/-- An operator-norm bound for the reduced inverse in coefficient coordinates. -/
theorem reducedRidgeInverse_opNorm_le (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {g ℓ x y : ℝ} (hg : 0 < g) (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hgap : g ≤ leadingRidgeGap dim x y S) : ‖reducedRidgeInverse dim x y S‖ ≤ 1/(ℓ*g) := by
  let W := ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ x y
  let J := (ridgeShiftedLeadingMatrix S dim x y)⁻¹ - ridgeLeadingProjector S dim x y
  have hw : ‖W‖ ≤ 1/√ℓ :=
    ridgeWhitening_opNorm_le _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr) hℓ hx hy
  have hj : ‖J‖ ≤ 1/g := ridgeShiftedLeadingMatrix_inv_sub_projector_opNorm_le S hS dim
    (hℓ.trans_le hx) (hℓ.trans_le hy) hg hgap
  rw [reducedRidgeInverse_eq_whitened_sandwich S hS dim (hℓ.trans_le hx)
    (hℓ.trans_le hy) (hg.trans_le hgap)]
  have hwj := (l2_opNorm_mul W J).trans (mul_le_mul hw hj (norm_nonneg _) (by positivity))
  apply ((l2_opNorm_mul (W*J) W).trans (mul_le_mul hwj hw (norm_nonneg _) (by positivity))).trans_eq
  calc
    _ = 1/((√ℓ)^2*g) := by ring
    _ = _ := by rw [sq_sqrt hℓ.le]

/-- Variation of the complementary inverse in whitened coordinates when both leading
gaps are at least g. The two penalty pairs may be arbitrarily far apart. -/
theorem whitenedReducedInverse_sub_opNorm_le (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {g x y x' y' : ℝ} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hgap : g ≤ leadingRidgeGap dim x y S)
    (hgap' : g ≤ leadingRidgeGap dim x' y' S) :
    let J := fun a b ↦ (ridgeShiftedLeadingMatrix S dim a b)⁻¹ - ridgeLeadingProjector S dim a b
    ‖J x y - J x' y'‖ ≤ ((max 1 (1/g))^2 * (2+2/g) + 2/g) *
      ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ := by
  intro J
  let T := ridgeShiftedLeadingMatrix S dim x y
  let V := ridgeShiftedLeadingMatrix S dim x' y'
  let P := ridgeLeadingProjector S dim x y
  let Q := ridgeLeadingProjector S dim x' y'
  let H := whitenedRidgePencil S x y
  let D := whitenedRidgePencil S x' y'
  let k := (0 : Fin 2).castLE dim
  let s := selectedRidgeRoot x y k S
  let t := selectedRidgeRoot x' y' k S
  let K := max 1 (1/g)
  have hs : |s-t| ≤ ‖H-D‖ := selectedRidgeRoot_sub_le_whitened S hS hx hy hx' hy' _
  have hp : ‖P-Q‖ ≤ 2*‖H-D‖/g :=
    ridgeLeadingProjector_sub_opNorm_le_whitened S hS dim hg hx hy hx' hy' hgap
  have hT : ‖T-V‖ ≤ (2+2/g)*‖H-D‖ := by
    apply (shifted_projector_sub_opNorm_le H D P Q s t).trans
    exact (add_le_add (add_le_add (le_refl ‖H-D‖) hs) hp).trans_eq (by ring)
  have hi := inverse_sub_opNorm_le T V
    (ridgeShiftedLeadingMatrix_isUnit S hS dim hx hy (hg.trans_le hgap))
    (ridgeShiftedLeadingMatrix_isUnit S hS dim hx' hy' (hg.trans_le hgap'))
    (ridgeShiftedLeadingMatrix_inv_opNorm_le S hS dim hx hy hg hgap)
    (ridgeShiftedLeadingMatrix_inv_opNorm_le S hS dim hx' hy' hg hgap')
  have hJ : J x y - J x' y' = (T⁻¹-V⁻¹) - (P-Q) := by
    change (T⁻¹-P) - (V⁻¹-Q) = _
    abel
  rw [hJ]
  apply (norm_sub_le (T⁻¹-V⁻¹) (P-Q)).trans
  exact (add_le_add (hi.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg K))) hp).trans_eq (by ring)

/-- A dimension-independent Lipschitz constant obtained by perturbing the two
whitening factors and the complementary inverse between them. -/
noncomputable def reducedInverseLipschitzBound (M₀ ℓ g : ℝ) : ℝ :=
  1/(g*ℓ^2) + M₀/ℓ^3 * ((max 1 (1/g))^2 * (2+2/g) + 2/g)

/-- The reduced inverse used by the trace correction has a common Lipschitz
bound under a positive penalty floor and a leading gap at each endpoint. -/
theorem reducedRidgeInverse_sub_opNorm_le_penalty (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {M₀ g ℓ x y x' y' : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ)
    (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hx' : ℓ ≤ x') (hy' : ℓ ≤ y')
    (hgap : g ≤ leadingRidgeGap dim x y S) (hgap' : g ≤ leadingRidgeGap dim x' y' S) :
    ‖reducedRidgeInverse dim x y S - reducedRidgeInverse dim x' y' S‖ ≤
      reducedInverseLipschitzBound M₀ ℓ g * max |x-x'| |y-y'| := by
  let W := fun a b ↦ ridgeWhitening S.toBlocks₁₁ S.toBlocks₂₂ a b
  let J := fun a b ↦ (ridgeShiftedLeadingMatrix S dim a b)⁻¹ - ridgeLeadingProjector S dim a b
  let d := max |x-x'| |y-y'|
  let c := (max 1 (1/g))^2 * (2+2/g) + 2/g
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h₁ := hS.submatrix Sum.inl
  have h₂ := hS.submatrix Sum.inr
  have hw := ridgeWhitening_sub_opNorm_le _ _ h₁ h₂ hℓ hx hy hx' hy'
  have hj := whitenedReducedInverse_sub_opNorm_le S hS dim hg (hℓ.trans_le hx)
    (hℓ.trans_le hy) (hℓ.trans_le hx') (hℓ.trans_le hy') hgap hgap'
  have hH := whitenedRidgePencil_sub_opNorm_le_of_gram_bound S hS hM hℓ hx hy hx' hy'
  have hdiff : ‖J x y - J x' y'‖ ≤ c*(M₀/ℓ^2*d) := hj.trans (mul_le_mul_of_nonneg_left hH hc)
  rw [reducedRidgeInverse_eq_whitened_sandwich S hS dim
    (hℓ.trans_le hx) (hℓ.trans_le hy) (hg.trans_le hgap),
    reducedRidgeInverse_eq_whitened_sandwich S hS dim
    (hℓ.trans_le hx') (hℓ.trans_le hy') (hg.trans_le hgap')]
  apply (sandwich_sub_opNorm_le (W x y) (W x' y') (J x y) (J x' y')
    (ridgeWhitening_opNorm_le _ _ h₁ h₂ hℓ hx hy)
    (ridgeWhitening_opNorm_le _ _ h₁ h₂ hℓ hx' hy')
    (ridgeShiftedLeadingMatrix_inv_sub_projector_opNorm_le S hS dim
      (hℓ.trans_le hx) (hℓ.trans_le hy) hg hgap)
    (ridgeShiftedLeadingMatrix_inv_sub_projector_opNorm_le S hS dim
      (hℓ.trans_le hx') (hℓ.trans_le hy') hg hgap')).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*(1/√ℓ)*(1/g)))
    (mul_le_mul_of_nonneg_left hdiff (sq_nonneg (1/√ℓ)))).trans_eq
  change 2*(1/√ℓ)*(1/g)*(d/(2*ℓ*√ℓ)) + (1/√ℓ)^2*(c*(M₀/ℓ^2*d)) =
    (1/(g*ℓ^2) + M₀/ℓ^3*c)*d
  have hsq : (1/√ℓ)^2 = 1/ℓ := by rw [div_pow, one_pow, sq_sqrt hℓ.le]
  have hfirst : 2*(1/√ℓ)*(1/g)*(d/(2*ℓ*√ℓ)) = d/(g*ℓ^2) := by
    calc
      _ = d/(g*ℓ*(√ℓ)^2) := by ring
      _ = _ := by rw [sq_sqrt hℓ.le]; ring
  rw [hfirst, hsq]
  ring

/-- The penalty bound applies on every search set with a uniform gap. -/
theorem reducedRidgeInverse_lipschitzOnWith (S : M) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {M₀ g ℓ : ℝ} (hM : ‖S‖ ≤ M₀) (hg : 0 < g) (hℓ : 0 < ℓ) (K : Set (ℝ × ℝ))
    (hk : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2 ∧ g ≤ leadingRidgeGap dim z.1 z.2 S) :
    LipschitzOnWith (Real.toNNReal (reducedInverseLipschitzBound M₀ ℓ g))
      (fun z : ℝ × ℝ ↦ reducedRidgeInverse dim z.1 z.2 S) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz t ht
  obtain ⟨hx, hy, hgap⟩ := hk z hz
  obtain ⟨hx', hy', hgap'⟩ := hk t ht
  have hM₀ := (norm_nonneg S).trans hM
  have hk₀ : 0 ≤ reducedInverseLipschitzBound M₀ ℓ g := by
    unfold reducedInverseLipschitzBound
    positivity
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hk₀]
  exact reducedRidgeInverse_sub_opNorm_le_penalty S hS dim hM hg hℓ hx hy hx' hy' hgap hgap'

end Papers.arxiv_2612_50207
