/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PencilResidual
public import Papers.arxiv_2612_50207.DeletedGap
import Mathlib.Tactic

/-! # Distance between the full and deleted leading ridge directions

The deleted fit has unit length in its own metric. In the full metric its
squared length increases by the squared omitted score. The residual controls
the component off the leading direction, while the change of length controls
the remaining error along that direction.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Real
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I

/-- Exact residual of any deleted eigenpair, expressed using its two omitted scores. -/
theorem leaveOneOut_pencilResidual_eq (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    (x y t : ℝ) (v : I → ℝ) :
    let S := empiricalGram Z
    let T := leaveOneOutGram Z i
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) i
    ridgeCrossMatrix T *ᵥ v = t • ((ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) *ᵥ v) →
    pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v =
      -(U *ᵥ (deletionScoreMatrix t *ᵥ (Uᵀ *ᵥ v))) := by
  intro S T U he
  obtain ⟨hC, hB⟩ := leaveOneOut_pencil_eq_sub Z i x y
  change ridgeCrossMatrix T = ridgeCrossMatrix S - U * scoreExchange * Uᵀ at hC
  change ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y =
    ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - U * Uᵀ at hB
  rw [hC, hB, sub_mulVec, sub_mulVec, smul_sub] at he
  simp only [← mulVec_mulVec] at he
  rw [pencilResidual, sub_mulVec, smul_mulVec, eq_add_of_sub_eq he, deletionScoreMatrix,
    sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
  abel

/-- Euclidean residual bound for a deleted eigenpair, with the norm of the actual
row-deletion matrix and the Euclidean norm of the two omitted scores. -/
theorem leaveOneOut_pencilResidual_norm_le (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    (x y t : ℝ) (v : I → ℝ) :
    let S := empiricalGram Z
    let T := leaveOneOutGram Z i
    let X := Z.submatrix id Sum.inl
    let Y := Z.submatrix id Sum.inr
    ridgeCrossMatrix T *ᵥ v = t • ((ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) *ᵥ v) →
    ‖toLp 2 (pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v)‖ ≤
      ‖rowDeletionMatrix X Y i‖ * ((1+|t|)*‖rowScore X Y v i‖) := by
  intro S T X Y he
  let U := rowDeletionMatrix X Y i
  let h := rowScore X Y v i
  rw [leaveOneOut_pencilResidual_eq Z i x y t v he]
  change ‖-(toLp 2 (U *ᵥ (deletionScoreMatrix t *ᵥ ofLp h)))‖ ≤ _
  rw [norm_neg]
  have hE := (deletionScoreMatrix t).l2_opNorm_mulVec h
  rw [deletionScoreMatrix_opNorm] at hE
  exact (U.l2_opNorm_mulVec (toLp 2 (deletionScoreMatrix t *ᵥ ofLp h))).trans
    (mul_le_mul_of_nonneg_left hE (norm_nonneg U))

/-- For any selected deleted eigenvector the residual is at most twice the
row-deletion operator norm times the omitted score norm. This includes tied roots. -/
theorem leaveOneOut_selectedResidual_norm_le (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    (k : Fin N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let S := empiricalGram Z
    let T := leaveOneOutGram Z i
    let t := selectedRidgeRoot x y k T
    let v := selectedRidgeDirection x y k T
    let X := Z.submatrix id Sum.inl
    let Y := Z.submatrix id Sum.inr
    ‖toLp 2 (pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v)‖ ≤
      2 * ‖rowDeletionMatrix X Y i‖ * ‖rowScore X Y v i‖ := by
  intro S T t v X Y
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun j ↦ Z j.val) id
  obtain ⟨D, hr, hw⟩ := selectedRidgeBasis_spec T hT hx hy
  have he := D.eigen k
  rw [hr k, hw k] at he
  have hroot : IsRidgeRoot T x y t := (isRidgeRoot_iff_exists_ordered_root T D).2 ⟨k, hr k⟩
  have hunit := ridgeRoot_mem_Icc T hT hx hy hroot
  have ht : 1 + |t| ≤ 2 := by linarith only [abs_le.mpr hunit]
  refine (leaveOneOut_pencilResidual_norm_le Z i x y t v he).trans ?_
  calc
    ‖rowDeletionMatrix X Y i‖ * ((1+|t|) * ‖rowScore X Y v i‖) ≤
        ‖rowDeletionMatrix X Y i‖ * (2 * ‖rowScore X Y v i‖) := by gcongr
    _ = _ := by ring

private theorem euclidean_distance_of_energy {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix d d ℝ) (z r : d → ℝ) {ℓ Δ η : ℝ} (hℓ : 0 < ℓ) (hΔ : 0 < Δ)
    (hB : ℓ • 1 ≤ B)
    (h : z ⬝ᵥ (B *ᵥ z) ≤ 2*((r ⬝ᵥ (B⁻¹ *ᵥ r))/Δ^2) + (η/2)^2) :
    ‖toLp 2 z‖ ≤ √(2*‖toLp 2 r‖^2/(ℓ^2*Δ^2) + (η/2)^2/ℓ) := by
  have hz := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg z
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dot_self_eq_normSq, sub_nonneg] at hz
  have hi := (posDef_and_inverse_norm_of_lower_bound B hℓ hB).2
  let u := toLp 2 r
  have hr : r ⬝ᵥ (B⁻¹ *ᵥ r) ≤ (1/ℓ) * ‖u‖^2 := by
    calc
      _ = ⟪u, toEuclideanCLM (𝕜 := ℝ) B⁻¹ u⟫ := (inner_toEuclideanCLM _ _ _).symm
      _ ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) B⁻¹ u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * ((1/ℓ)*‖u‖) := mul_le_mul_of_nonneg_left
        (((toEuclideanCLM (𝕜 := ℝ) B⁻¹).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right hi (norm_nonneg u))) (norm_nonneg u)
      _ = _ := by ring
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (2 * ((1/ℓ) * ‖u‖^2 / Δ^2) + (η/2)^2) / ℓ := by
      apply (le_div_iff₀ hℓ).mpr
      rw [mul_comm]
      exact (hz.trans h).trans (by gcongr)
    _ = _ := by dsimp only [u]; field_simp

/-- A test vector of full ridge length squared 1+η is close, up to a single sign,
to the selected leading vector when its residual is small and t lies in the gap. -/
theorem selectedDirection_distance_of_residual (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ N) (v : I → ℝ) {x y t ℓ g ε η : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hε : ε < g) (hη : 0 ≤ η) :
    let k := (0 : Fin 2).castLE dim
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let w := selectedRidgeDirection x y k S
    let r := pencilResidual (ridgeCrossMatrix S) B t v
    g ≤ leadingRidgeGap dim x y S → |t - selectedRidgeRoot x y k S| ≤ ε →
    v ⬝ᵥ (B *ᵥ v) = 1 + η →
    min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤
      √(2*‖toLp 2 r‖^2/(ℓ^2*(g-ε)^2) + (η/2)^2/ℓ) := by
  intro k B w r hgap hmove hnorm
  obtain ⟨F, hFr, hFw⟩ := selectedRidgeBasis_spec S hS (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hsep (j : Fin N) (hj : j ≠ k) : g-ε ≤ |F.root j - t| := by
    let k₂ := (1 : Fin 2).castLE dim
    have hj' : k₂ ≤ j := by
      change 1 ≤ j.val
      by_contra! hzero
      exact hj (Fin.ext (by change j.val = 0; omega))
    have hm := F.decreasing hj'
    change g ≤ selectedRidgeRoot x y k S - selectedRidgeRoot x y k₂ S at hgap
    rw [← hFr, ← hFr] at hgap
    have ht := (abs_le.mp hmove).1
    rw [← hFr] at ht
    rw [abs_sub_comm]
    exact (show g-ε ≤ t-F.root j by linarith only [hm, hgap, ht]).trans (le_abs_self _)
  obtain ⟨s, hs, hz⟩ := F.exists_sign_energy_le_residual k v (sub_pos.mpr hε) hsep
    hη hnorm
  have hB : ℓ • 1 ≤ B := ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr)
    hx hy
  have hb := euclidean_distance_of_energy B (v - s • F.basis k) r hℓ (sub_pos.mpr hε) hB hz
  rw [hFw k] at hb
  rcases hs with rfl | rfl
  · exact (min_le_left _ _).trans (by simpa only [one_smul] using hb)
  · exact (min_le_right _ _).trans (by simpa only [neg_one_smul, sub_neg_eq_add] using hb)

/-- For a full gap at least g and leading-root error at most ε < g,
the actual deleted leading direction obeys a sign-invariant Euclidean bound.
It uses the deleted vector with its original Bᵢ-normalization. -/
theorem leaveOneOut_direction_distance_le (Z : Matrix (Fin n) I ℝ) (i : Fin n)
    (dim : 2 ≤ N) {x y ℓ g ε : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hε : ε < g) :
    let S := empiricalGram Z
    let T := leaveOneOutGram Z i
    let k := (0 : Fin 2).castLE dim
    let t := selectedRidgeRoot x y k T
    let v := selectedRidgeDirection x y k T
    let w := selectedRidgeDirection x y k S
    let r := pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v
    let h := rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v i
    g ≤ leadingRidgeGap dim x y S → |t - selectedRidgeRoot x y k S| ≤ ε →
    min ‖toLp 2 (v - w)‖ ‖toLp 2 (v + w)‖ ≤
      √(2 * ‖toLp 2 r‖^2 / (ℓ^2 * (g - ε)^2) + (‖h‖^2 / 2)^2 / ℓ) := by
  intro S T k t v w r h hgap hmove
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  have hx' := hℓ.trans_le hx
  have hy' := hℓ.trans_le hy
  have hS : S.PosSemidef := empiricalGram_posSemidef Z
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun j ↦ Z j.val) id
  obtain ⟨D, _, hDw⟩ := selectedRidgeBasis_spec T hT hx' hy'
  have hn := leaveOneOut_denominator_eq_sub_score Z i (x := x) (y := y) v
  have hd := D.orth k k
  simp only [hDw, ite_true, eq_self] at hd
  change v ⬝ᵥ ((ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) *ᵥ v) = 1 at hd
  change v ⬝ᵥ ((ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) *ᵥ v) = v ⬝ᵥ (B *ᵥ v) - ‖h‖^2 at hn
  have hnorm : v ⬝ᵥ (B *ᵥ v) = 1 + ‖h‖^2 := by linarith only [hn, hd]
  exact selectedDirection_distance_of_residual S hS dim v hℓ hx hy hε (sq_nonneg ‖h‖)
    hgap hmove hnorm

end Papers.arxiv_2612_50207
