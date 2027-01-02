/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeRootMonotonicity
public import Papers.arxiv_2612_50207.SampleCentering
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Invariance of ordinary CCA under changes of coordinates within the two views -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

/-- Pull a full ordered eigenbasis back along an invertible coordinate map. The
transformed pencil has the very same root at every position in the basis. -/
theorem OrderedPencilBasis.exists_congruence {d : Type*} [Fintype d] [DecidableEq d]
    {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B)
    (U : Matrix d d ℝ) (hU : IsUnit U) :
    ∃ G : OrderedPencilBasis (Uᵀ * C * U) (Uᵀ * B * U), G.root = F.root := by
  classical
  let e := U.toLinearEquiv' hU.invertible
  let b := F.basis.map e.symm
  have hb (k) : U *ᵥ b k = F.basis k := e.apply_symm_apply (F.basis k)
  have hpos : (Uᵀ * B * U).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      F.metric_pos.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hU)
  refine ⟨⟨hpos, b, F.root, F.decreasing, ?_, ?_⟩, rfl⟩
  · intro i j
    rw [← mulVec_mulVec, hb, ← mulVec_mulVec, dotProduct_transpose_mulVec, hb, dotProduct_comm]
    exact F.orth i j
  · intro i
    simp only [← mulVec_mulVec, hb, F.eigen, mulVec_smul]

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- For a joint covariance with definite marginals, every ordered ordinary CCA
pencil root is invariant under invertible linear changes within the two views. -/
theorem ordinaryCCARoots_invariant (S : M) (hS : S.PosSemidef)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef)
    (A : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (hA : IsUnit A) (hD : IsUnit D) (k : Fin (Fintype.card I)) :
    selectedRidgeRoot 0 0 k ((fromBlocks A 0 0 D)ᵀ * S * fromBlocks A 0 0 D) =
      selectedRidgeRoot 0 0 k S := by
  let U := fromBlocks A 0 0 D
  let T := Uᵀ * S * U
  have hU : IsUnit U := isUnit_fromBlocks_zero₂₁.mpr ⟨hA, hD⟩
  have hblock : T = fromBlocks (Aᵀ * S.toBlocks₁₁ * A) (Aᵀ * S.toBlocks₁₂ * D)
      (Dᵀ * S.toBlocks₂₁ * A) (Dᵀ * S.toBlocks₂₂ * D) := by
    change Uᵀ * S * U = _
    conv_lhs => rw [← fromBlocks_toBlocks S]
    simp [U, fromBlocks_transpose, fromBlocks_multiply]
  have hC : ridgeCrossMatrix T = Uᵀ * ridgeCrossMatrix S * U := by
    rw [hblock]
    simp [ridgeCrossMatrix, U, fromBlocks_transpose, fromBlocks_multiply]
  have hB : ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ 0 0 =
      Uᵀ * ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ 0 0 * U := by
    rw [hblock]
    simp [ridgeMatrix, U, fromBlocks_transpose, fromBlocks_multiply]
  obtain ⟨F, hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S hS hX hY
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have hex : ∃ G : OrderedPencilBasis (ridgeCrossMatrix T)
      (ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ 0 0), G.root = F.root := by
    rw [hC, hB]
    exact F.exists_congruence U hU
  obtain ⟨G, hG⟩ := hex
  obtain ⟨H, hH, _⟩ := selectedRidgeBasis_spec_of_basis T G
  exact (hH k).symm.trans ((congrFun ((H.root_eq G).trans hG) k).trans (hF k))

/-- Data-matrix form: replacing the paired views `X, Y` by `X * A, Y * D`
preserves all ordered ordinary roots. The inputs can already be centered. -/
theorem empirical_ordinaryCCARoots_invariant
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef)
    (A : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (hA : IsUnit A) (hD : IsUnit D) (k : Fin (Fintype.card I)) :
    selectedRidgeRoot 0 0 k (empiricalGram (fromCols (X * A) (Y * D))) =
      selectedRidgeRoot 0 0 k (empiricalGram (fromCols X Y)) := by
  let U := fromBlocks A 0 0 D
  let Z := fromCols X Y
  have hZ : fromCols (X * A) (Y * D) = Z * U := by
    simp [U, Z, fromCols_mul_fromBlocks]
  have hgram : empiricalGram (Z * U) = Uᵀ * empiricalGram Z * U := by
    simp [empiricalGram, transpose_mul, Matrix.mul_assoc]
  rw [hZ, hgram]
  exact ordinaryCCARoots_invariant (empiricalGram Z) (empiricalGram_posSemidef Z)
    hX hY A D hA hD k

end Papers.arxiv_2612_50207
