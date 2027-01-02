/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeRootMonotonicity
public import Mathlib.Data.Fin.Embedding
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Deleting one column in ordinary CCA

The restricted pencil has the same Rayleigh quotient as the full pencil on vectors
whose omitted coordinate is zero. Courant–Fischer then gives interlacing, including
when the leading roots coincide. This is the column-deletion step in Appendix B.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Module Submodule

section Principal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Restricting both matrices of a definite pencil to the same principal submatrix
of codimension one places each reduced root between consecutive full roots. -/
theorem OrderedPencilBasis.interlace_principal_subpencil
    {C B : Matrix ι ι ℝ} (F : OrderedPencilBasis C B) (e : κ ↪ ι)
    {C' B' : Matrix κ κ ℝ} (G : OrderedPencilBasis C' B')
    (hC : C' = C.submatrix e e) (hB : B' = B.submatrix e e)
    (hdim : Fintype.card ι = Fintype.card κ + 1) (k : Fin (Fintype.card κ)) :
    F.root (k.succ.cast hdim.symm) ≤ G.root k ∧ G.root k ≤ F.root (k.castSucc.cast hdim.symm) := by
  classical
  subst C' B'
  -- U inserts a zero at the omitted coordinate.
  let U := (1 : Matrix ι ι ℝ).submatrix (Equiv.refl ι) e
  let L := U.mulVecLin
  have htr : Uᵀ = (1 : Matrix ι ι ℝ).submatrix e (Equiv.refl ι) := by
    simp [U, transpose_submatrix]
  have hrestrict (A : Matrix ι ι ℝ) : Uᵀ * A * U = A.submatrix e e := by
    rw [htr, one_submatrix_mul e (Equiv.refl ι) A]
    dsimp only [U]
    rw [mul_submatrix_one]
    rfl
  have hU : Uᵀ * U = 1 := by simpa only [Matrix.mul_one, submatrix_one_embedding] using hrestrict 1
  have hL : Function.Injective L := by
    apply Function.LeftInverse.injective (g := Uᵀ.mulVecLin)
    intro v
    change Uᵀ *ᵥ (U *ᵥ v) = v
    rw [mulVec_mulVec, hU, one_mulVec]
  have hform (A : Matrix ι ι ℝ) (v : κ → ℝ) :
      v ⬝ᵥ (A.submatrix e e *ᵥ v) = L v ⬝ᵥ (A *ᵥ L v) := by
    rw [← hrestrict, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
    rfl
  have hquot (v : κ → ℝ) : generalizedRayleighQuotient (C.submatrix e e) (B.submatrix e e) v =
      generalizedRayleighQuotient C B (L v) := by
    simp only [generalizedRayleighQuotient, hform]
  have hmap (V : Submodule ℝ (κ → ℝ)) : finrank ℝ (V.map L) = finrank ℝ V :=
    (Submodule.equivMapOfInjective L hL V).finrank_eq.symm
  let j := k.succ.cast hdim.symm
  let i := k.castSucc.cast hdim.symm
  constructor
  · -- At most one dimension of the full leading span is lost on restriction.
    let V := span ℝ (Set.range (F.leading j))
    have hV : finrank ℝ V = k.val + 2 := F.leading_finrank j
    have hr : finrank ℝ (LinearMap.range L) = Fintype.card κ := by
      rw [LinearMap.finrank_range_of_inj hL, finrank_fintype_fun_eq_card]
    have heq := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) V
    have hle := (LinearMap.range L ⊔ V).finrank_le
    rw [finrank_fintype_fun_eq_card, hdim] at hle
    have hpre : k.val + 1 ≤ finrank ℝ (V.comap L) := by
      rw [← hmap (V.comap L), Submodule.map_comap_eq]
      omega
    obtain ⟨v,hv,hn,hG⟩ := (G.courantFischer k).2 (V.comap L) hpre
    have hF := (F.courantFischer j).1 (L v) hv (fun hz ↦ hn (hL (hz.trans L.map_zero.symm)))
    exact (hF.trans_eq (hquot v).symm).trans hG
  · let W := span ℝ (Set.range (G.leading k))
    have hW : i.val + 1 ≤ finrank ℝ (W.map L) := by
      rw [hmap]
      exact (G.leading_finrank k).ge
    obtain ⟨_, ⟨v,hv,rfl⟩, hn, hF⟩ := (F.courantFischer i).2 (W.map L) hW
    have hG := (G.courantFischer k).1 v hv (fun hz ↦ hn (hz ▸ L.map_zero))
    exact (hG.trans_eq (hquot v)).trans hF

end Principal

variable {p q n : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin q
local notation "J" => Fin p ⊕ Fin q

/-- Retain every column except column j of X, preserving their order and all columns of Y. -/
def keepAfterDeletingXColumn (j : Fin (p+1)) : J ↪ I :=
  j.succAboveEmb.sumMap (Function.Embedding.refl (Fin q))

/-- Ordered signed ordinary CCA roots before and after deleting any one X column.
The reduced sample marginals inherit positive definiteness from the full marginals. -/
theorem ordinaryCCARoots_interlace_deleteXColumn (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef) (j : Fin (p+1))
    (k : Fin (Fintype.card J)) :
    let e := keepAfterDeletingXColumn (q := q) j
    let h : Fintype.card I = Fintype.card J + 1 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    selectedRidgeRoot 0 0 (k.succ.cast h.symm) S ≤ selectedRidgeRoot 0 0 k (S.submatrix e e) ∧
      selectedRidgeRoot 0 0 k (S.submatrix e e) ≤
        selectedRidgeRoot 0 0 (k.castSucc.cast h.symm) S := by
  intro e h
  let T := S.submatrix e e
  have hA : T.toBlocks₁₁.PosDef := hX.submatrix j.succAboveEmb.injective
  have hD : T.toBlocks₂₂.PosDef := hY
  obtain ⟨F,hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S hS hX hY
    (le_refl 0) (le_refl 0)
  obtain ⟨G,hG⟩ := exists_orderedRidgeBasis_of_definite_marginals T (hS.submatrix e) hA hD
    (le_refl 0) (le_refl 0)
  have hC : (ridgeCrossMatrix S).submatrix e e = ridgeCrossMatrix T := by
    ext (a|a) (b|b) <;> rfl
  have hB : (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ 0 0).submatrix e e =
      ridgeMatrix T.toBlocks₁₁ T.toBlocks₂₂ 0 0 := by
    simp only [ridgeMatrix, zero_smul, add_zero]
    ext (a|a) (b|b) <;> rfl
  simpa only [hF, hG] using F.interlace_principal_subpencil e G hC.symm hB.symm h k

/-- On the observed data matrix, the squared leading root after deletion lies
between the squared second and first full ordinary CCA roots. Index one is the
second signed root and is nonnegative when max(p+1,q) is at least two. -/
theorem ordinaryCCASq_interlace_deleteXColumn (Z : Matrix (Fin n) I ℝ)
    (hX : (empiricalGram Z).toBlocks₁₁.PosDef) (hY : (empiricalGram Z).toBlocks₂₂.PosDef)
    (hdim : 2 ≤ max (p+1) q) (j : Fin (p+1)) :
    let d : 2 ≤ Fintype.card I := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let k : Fin (Fintype.card J) := ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    let S := empiricalGram Z
    let T := empiricalGram (Z.submatrix id (keepAfterDeletingXColumn (q := q) j))
    (selectedRidgeRoot 0 0 ((1 : Fin 2).castLE d) S)^2 ≤ (selectedRidgeRoot 0 0 k T)^2 ∧
      (selectedRidgeRoot 0 0 k T)^2 ≤ (selectedRidgeRoot 0 0 ((0 : Fin 2).castLE d) S)^2 := by
  intro d k S T
  have hi := ordinaryCCARoots_interlace_deleteXColumn S (empiricalGram_posSemidef Z) hX hY j k
  change selectedRidgeRoot 0 0 ((1 : Fin 2).castLE d) S ≤ selectedRidgeRoot 0 0 k T ∧
    selectedRidgeRoot 0 0 k T ≤ selectedRidgeRoot 0 0 ((0 : Fin 2).castLE d) S at hi
  obtain ⟨F,hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S (empiricalGram_posSemidef Z)
    hX hY (le_refl 0) (le_refl 0)
  have hn := F.ridgeRoot_nonneg_of_lt_max ((1 : Fin 2).castLE d) hdim
  rw [hF] at hn
  exact ⟨pow_le_pow_left₀ hn hi.1 2, pow_le_pow_left₀ (hn.trans hi.1) hi.2 2⟩

/-- The same leading ordinary root of the reduced sample bounds the second full ridge
root at every nonnegative penalty pair. -/
theorem secondRidgeRoot_le_ordinary_deleteXColumn (Z : Matrix (Fin n) I ℝ)
    (hX : (empiricalGram Z).toBlocks₁₁.PosDef) (hY : (empiricalGram Z).toBlocks₂₂.PosDef)
    (hdim : 2 ≤ max (p+1) q) (j : Fin (p+1)) :
    let d : 2 ≤ Fintype.card I := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let k : Fin (Fintype.card J) := ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    let T := empiricalGram (Z.submatrix id (keepAfterDeletingXColumn (q := q) j))
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      selectedRidgeRoot x y ((1 : Fin 2).castLE d) (empiricalGram Z) ≤
        selectedRidgeRoot 0 0 k T := by
  intro d k T x y hx hy
  exact (secondRidgeRoot_le_ordinary _ (empiricalGram_posSemidef Z) hX hY hdim hx hy).trans
    (ordinaryCCARoots_interlace_deleteXColumn _ (empiricalGram_posSemidef Z) hX hY j k).1

end Papers.arxiv_2612_50207
