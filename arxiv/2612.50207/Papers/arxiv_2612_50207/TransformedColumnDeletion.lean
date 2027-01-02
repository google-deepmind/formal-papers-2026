/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrdinaryCCAInvariance
public import Papers.arxiv_2612_50207.RankOneSignalCoordinates

/-! # A reduced ordinary CCA root bounds the second ridge root (Appendix B) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {p q n : ℕ}
local notation "I" => Fin (p + 1) ⊕ Fin q
local notation "J" => Fin p ⊕ Fin q

/-- At every nonnegative penalty pair, the second ridge root of the original sample
is bounded by the first ordinary root after changing X by A and deleting its first column. -/
theorem secondRidgeRoot_le_ordinary_delete_first_transformed
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef)
    (hdim : 2 ≤ max (p + 1) q) (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hA : IsUnit A) :
    let d : 2 ≤ Fintype.card I := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let k : Fin (Fintype.card J) := ⟨0, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    let Xminus := (X * A).submatrix id Fin.succ
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      selectedRidgeRoot x y ((1 : Fin 2).castLE d) (empiricalGram (fromCols X Y)) ≤
        selectedRidgeRoot 0 0 k (empiricalGram (fromCols Xminus Y)) := by
  intro d k Xminus x y hx hy
  let Z := fromCols X Y
  let W := fromCols (X * A) Y
  have hXA : (empiricalGram (X * A)).PosDef := by
    have h := hX.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hA)
    simpa [conjTranspose_eq_transpose_of_trivial, empiricalGram, transpose_mul, Matrix.mul_assoc]
      using h
  have hinv := empirical_ordinaryCCARoots_invariant X Y hX hY A 1 hA isUnit_one
    ((1 : Fin 2).castLE d)
  rw [Matrix.mul_one] at hinv
  have hcols : W.submatrix id (keepAfterDeletingXColumn (q := q) 0) = fromCols Xminus Y := by
    ext i (j | j) <;> rfl
  have hinter := (ordinaryCCARoots_interlace_deleteXColumn (empiricalGram W)
    (empiricalGram_posSemidef W) hXA hY 0 k).1
  change selectedRidgeRoot 0 0 ((1 : Fin 2).castLE d) (empiricalGram W) ≤
    selectedRidgeRoot 0 0 k (empiricalGram (W.submatrix id (keepAfterDeletingXColumn (q := q) 0)))
    at hinter
  rw [hcols] at hinter
  calc
    _ ≤ selectedRidgeRoot 0 0 ((1 : Fin 2).castLE d) (empiricalGram Z) :=
      secondRidgeRoot_le_ordinary _ (empiricalGram_posSemidef Z) hX hY hdim hx hy
    _ = selectedRidgeRoot 0 0 ((1 : Fin 2).castLE d) (empiricalGram W) := hinv.symm
    _ ≤ _ := hinter

/-- A nonzero population factor u determines a single admissible change of coordinates
before the data and the penalties are specified. -/
theorem exists_signal_coordinates_secondRidgeRoot_le_ordinary_delete_first
    (u : Fin (p + 1) → ℝ) (hu : u ≠ 0) :
    ∃ A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ, IsUnit A ∧ Aᵀ *ᵥ u = Pi.single 0 1 ∧
      ∀ {n q : ℕ} (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ),
        (empiricalGram X).PosDef → (empiricalGram Y).PosDef → ∀ hdim : 2 ≤ max (p + 1) q,
        let d : 2 ≤ Fintype.card (Fin (p + 1) ⊕ Fin q) := by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        let k : Fin (Fintype.card (Fin p ⊕ Fin q)) := ⟨0, by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
        let Xminus := (X * A).submatrix id Fin.succ
        ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          selectedRidgeRoot x y ((1 : Fin 2).castLE d) (empiricalGram (fromCols X Y)) ≤
            selectedRidgeRoot 0 0 k (empiricalGram (fromCols Xminus Y)) := by
  obtain ⟨A, hA, huA⟩ := exists_isUnit_transpose_mulVec_eq_first u hu
  exact ⟨A, hA, huA, fun X Y hX hY hdim ↦
    secondRidgeRoot_le_ordinary_delete_first_transformed X Y hX hY hdim A hA⟩

end Papers.arxiv_2612_50207
