/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RestoredLeadingRootLower
import Mathlib.Tactic

/-! # Lower bounds for the second full root from the compressed noise pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Module Submodule

/-- For a principal restriction of a definite pencil, a reduced ordered root is no
larger than any full ordered root with an equal or smaller index. -/
private theorem principal_root_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C B : Matrix ι ι ℝ} (F : OrderedPencilBasis C B) (e : κ ↪ ι)
    {C' B' : Matrix κ κ ℝ} (G : OrderedPencilBasis C' B')
    (hC : C' = C.submatrix e e) (hB : B' = B.submatrix e e)
    (i : Fin (Fintype.card ι)) (j : Fin (Fintype.card κ)) (hij : i.val ≤ j.val) :
    G.root j ≤ F.root i := by
  classical
  subst C' B'
  let V := (1 : Matrix ι ι ℝ).submatrix (Equiv.refl ι) e
  let L := V.mulVecLin
  have htr : Vᵀ = (1 : Matrix ι ι ℝ).submatrix e (Equiv.refl ι) := by simp [V, transpose_submatrix]
  have compress (A : Matrix ι ι ℝ) : Vᵀ * A * V = A.submatrix e e := by
    rw [htr, one_submatrix_mul e (Equiv.refl ι) A]
    dsimp only [V]
    rw [mul_submatrix_one]
    rfl
  have hV : Vᵀ * V = 1 := by simpa only [Matrix.mul_one, submatrix_one_embedding] using compress 1
  have hinj : Function.Injective L := by
    apply Function.LeftInverse.injective (g := Vᵀ.mulVecLin)
    intro v
    change Vᵀ *ᵥ (V *ᵥ v) = v
    rw [mulVec_mulVec, hV, one_mulVec]
  have form (A : Matrix ι ι ℝ) (v : κ → ℝ) :
      v ⬝ᵥ (A.submatrix e e *ᵥ v) = L v ⬝ᵥ (A *ᵥ L v) := by
    rw [← compress, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
    rfl
  let W := span ℝ (Set.range (G.leading j))
  have hdim : i.val + 1 ≤ finrank ℝ (W.map L) := by
    rw [← (Submodule.equivMapOfInjective L hinj W).finrank_eq]
    exact (Nat.add_le_add_right hij 1).trans_eq (G.leading_finrank j).symm
  obtain ⟨_, ⟨v,hv,rfl⟩, hn, hF⟩ := (F.courantFischer i).2 (W.map L) hdim
  have hG := (G.courantFischer j).1 v hv (fun hz ↦ hn (hz ▸ L.map_zero))
  have hquot : generalizedRayleighQuotient (C.submatrix e e) (B.submatrix e e) v =
      generalizedRayleighQuotient C B (L v) := by simp only [generalizedRayleighQuotient, form]
  exact (hG.trans_eq hquot).trans hF

namespace SphericalDesign
open MeasureTheory

/-- Restoring the two signal columns preserves the noise Rayleigh quotient on
the embedded noise space. This bounds every ordered noise root by the
corresponding full root, including repeated roots. -/
theorem RestoredPencil.noiseRoot_le_full {n p q r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ) (hU : IsUnit U) (ω : Ω) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (i : Fin (Fintype.card (Fin (p+1) ⊕ Fin (q+1)))) (j : Fin (Fintype.card (Fin p ⊕ Fin q)))
    (hij : i.val ≤ j.val) :
    selectedRidgeRoot x y j (bulkGram n (H.noise ω)) ≤ selectedRidgeRoot x y i (empiricalGram (T ω)) := by
  classical
  let S := empiricalGram (T ω)
  let S' := bulkGram n (H.noise ω)
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let B' := ridgeMatrix S'.toBlocks₁₁ S'.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  let C' := ridgeCrossMatrix S'
  let e : (Fin p ⊕ Fin q) ↪ (Fin (p+1) ⊕ Fin (q+1)) :=
    ⟨fun j ↦ order p q (Sum.inr j), (order p q).injective.comp Sum.inr_injective⟩
  let comp (A : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) :=
    (Uᵀ * A * U).submatrix e e
  have shift (t : ℝ) : comp (t • B - C) = t • B' - C' := by
    change (empiricalShiftedBlocks (T ω) x y t U (order p q)).toBlocks₂₂ = _
    rw [H.blocks ω x y t, toBlocks_fromBlocks₂₂]
    exact (pencil_design n (H.noise ω) x y t).symm
  have comp_neg (A) : comp (-A) = -comp A := by
    dsimp only [comp]
    rw [Matrix.mul_neg, Matrix.neg_mul]
    rfl
  have comp_sub (A D) : comp (A-D) = comp A - comp D := by
    dsimp only [comp]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have hC : comp C = C' := by
    simpa only [zero_smul, zero_sub, comp_neg, neg_inj] using shift 0
  have hB : comp B = B' := by
    have h := shift 1
    simp only [one_smul, comp_sub, hC, sub_left_inj] at h
    exact h
  obtain ⟨F,hF,_⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef _) hx hy
  obtain ⟨Fr,hFr⟩ := F.exists_congruence U hU
  have hS' : S'.PosSemidef := by
    simpa only [S',bulkGram,conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (H.noise ω)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  obtain ⟨G,hG,_⟩ := selectedRidgeBasis_spec S' hS' hx hy
  change selectedRidgeRoot x y j S' ≤ selectedRidgeRoot x y i S
  rw [← hG j, ← hF i, ← hFr]
  exact principal_root_le Fr e G hC.symm hB.symm i j hij

/-- Every nonleading noise root is bounded above by the second full root on
the same outcome, for either centering convention and the original divisor. -/
theorem PairedBulkRestoration.noiseRoot_le_second_full {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (c : Bool) {n : ℕ} (hn : 0 < n) (ω : Ω n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (j : Fin (Fintype.card (Fin (p n) ⊕ Fin (q n)))) (hj : 1 ≤ j.val) :
    selectedRidgeRoot x y j (bulkGram n (B.noise c n ω)) ≤ selectedRidgeRoot x y
      ⟨1, by simp; omega⟩ (empiricalGram (T c n ω)) := by
  obtain ⟨H,hH⟩ := B.restore c n hn
  rw [← hH]
  exact H.noiseRoot_le_full (IsUnit.of_mul_eq_one_right _ (B.orthogonal n)) ω hx hy _ j hj

end SphericalDesign
end Papers.arxiv_2612_50207
