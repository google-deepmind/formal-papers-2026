/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedDirection
public import Papers.arxiv_2612_50207.TwoDeletedRoots
import Mathlib.Tactic

/-! # The full-pencil residual after two deletions

A doubly deleted eigenvector retains its normalization in the deleted metric.
In the full metric, the excess squared length is the sum of the two squared
omitted scores. The same two rows determine the residual.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Real
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I

/-- Residual in the full pencil of any eigenpair after two distinct deletions. -/
theorem leaveTwoOut_pencilResidual_eq (Z : Matrix (Fin n) I ℝ) {i j : Fin n}
    (hij : i ≠ j) (x y t : ℝ) (v : I → ℝ) :
    let S := empiricalGram Z
    let T := leaveTwoOutGram Z i j
    let U := rowDeletionMatrix (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr)
    let e := fun l ↦ U l *ᵥ (deletionScoreMatrix t *ᵥ ((U l)ᵀ *ᵥ v))
    ridgeCrossMatrix T *ᵥ v = t • ((ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y) *ᵥ v) →
    pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v =
      -(e i + e j) := by
  intro S T U e he
  obtain ⟨hC, hB⟩ := leaveTwoOut_pencil_eq_sub Z hij x y
  rw [hC, hB] at he
  simp only [sub_mulVec, smul_sub, ← mulVec_mulVec] at he
  have hu : ridgeCrossMatrix S *ᵥ v =
      t • (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y *ᵥ v) -
      t • (U i *ᵥ ((U i)ᵀ *ᵥ v)) - t • (U j *ᵥ ((U j)ᵀ *ᵥ v)) +
      U j *ᵥ (scoreExchange *ᵥ ((U j)ᵀ *ᵥ v)) +
      U i *ᵥ (scoreExchange *ᵥ ((U i)ᵀ *ᵥ v)) :=
    eq_add_of_sub_eq (eq_add_of_sub_eq he)
  simp only [pencilResidual, e, sub_mulVec, smul_mulVec, hu, deletionScoreMatrix,
    one_mulVec, mulVec_sub, mulVec_smul]
  abel

/-- The norm of the selected eigenvector residual is bounded by the contributions
of both omitted rows, including when the selected deleted root is tied. -/
theorem leaveTwoOut_selectedResidual_norm_le (Z : Matrix (Fin n) I ℝ) {i j : Fin n}
    (hij : i ≠ j) (k : Fin N) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let S := empiricalGram Z
    let T := leaveTwoOutGram Z i j
    let t := selectedRidgeRoot x y k T
    let v := selectedRidgeDirection x y k T
    let X := Z.submatrix id Sum.inl
    let Y := Z.submatrix id Sum.inr
    let h := rowScore X Y v
    let U := rowDeletionMatrix X Y
    ‖toLp 2 (pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v)‖ ≤
      2*‖U i‖*‖h i‖ + 2*‖U j‖*‖h j‖ := by
  intro S T t v X Y h U
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun l ↦ Z l.val) id
  obtain ⟨D, hr, hw⟩ := selectedRidgeBasis_spec T hT hx hy
  have he := D.eigen k
  rw [hr k, hw k] at he
  have ht := ridgeRoot_mem_Icc T hT hx hy
    ((isRidgeRoot_iff_exists_ordered_root T D).2 ⟨k, hr k⟩)
  have hE : ‖deletionScoreMatrix t‖ ≤ 2 := by
    rw [deletionScoreMatrix_opNorm]
    linarith only [abs_le.mpr ht]
  let e := fun l ↦ toLp 2 (U l *ᵥ (deletionScoreMatrix t *ᵥ ofLp (h l)))
  have bound (l : Fin n) : ‖e l‖ ≤ 2*‖U l‖*‖h l‖ := by
    calc
      _ ≤ ‖U l‖ * ‖toLp 2 (deletionScoreMatrix t *ᵥ ofLp (h l))‖ := (U l).l2_opNorm_mulVec _
      _ ≤ ‖U l‖ * (‖deletionScoreMatrix t‖ * ‖h l‖) :=
        mul_le_mul_of_nonneg_left ((deletionScoreMatrix t).l2_opNorm_mulVec (h l)) (norm_nonneg _)
      _ ≤ ‖U l‖ * (2 * ‖h l‖) := by gcongr
      _ = _ := by ring
  rw [leaveTwoOut_pencilResidual_eq Z hij x y t v he]
  change ‖-(e i + e j)‖ ≤ _
  rw [norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (bound i) (bound j))

/-- Euclidean distance to the full leading vector, up to simultaneous sign.
Both omitted scores enter the change in normalization. -/
theorem leaveTwoOut_direction_distance_le (Z : Matrix (Fin n) I ℝ) {i j : Fin n} (hij : i ≠ j)
    (dim : 2 ≤ N) {x y ℓ g ε : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hε : ε < g) :
    let S := empiricalGram Z
    let T := leaveTwoOutGram Z i j
    let k := (0 : Fin 2).castLE dim
    let t := selectedRidgeRoot x y k T
    let v := selectedRidgeDirection x y k T
    let w := selectedRidgeDirection x y k S
    let r := pencilResidual (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y) t v
    let h := rowScore (Z.submatrix id Sum.inl) (Z.submatrix id Sum.inr) v
    g ≤ leadingRidgeGap dim x y S → |t - selectedRidgeRoot x y k S| ≤ ε →
    min ‖toLp 2 (v-w)‖ ‖toLp 2 (v+w)‖ ≤
      √(2*‖toLp 2 r‖^2/(ℓ^2*(g-ε)^2) + ((‖h i‖^2 + ‖h j‖^2)/2)^2/ℓ) := by
  intro S T k t v w r h hgap hmove
  have hT : T.PosSemidef := retainedGram_posSemidef _ (fun l ↦ Z l.val) id
  obtain ⟨D, _, hw⟩ := selectedRidgeBasis_spec T hT (hℓ.trans_le hx) (hℓ.trans_le hy)
  have hv : v ≠ 0 := by
    change selectedRidgeDirection x y k T ≠ 0
    rw [← hw k]
    exact D.basis.ne_zero k
  have hn := (leaveTwoOut_rayleigh_bounds Z hij (hℓ.trans_le hx) (hℓ.trans_le hy) v hv).1
  have hd := D.orth k k
  simp only [hw, ite_true, eq_self] at hd
  apply selectedDirection_distance_of_residual S (empiricalGram_posSemidef Z) dim v hℓ hx hy hε
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) hgap hmove
  change v ⬝ᵥ (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ x y *ᵥ v) = 1 at hd
  linarith only [hd, hn]

end Papers.arxiv_2612_50207
