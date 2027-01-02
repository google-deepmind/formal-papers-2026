/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrdinaryCCAInvariance
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! # A two-coordinate Schur complement counts roots above a threshold

In the proof of Lemma B.2 the bulk block of the shifted pencil is positive
definite. Its codimension is two, so only the first two roots can reach the
threshold. A negative Schur determinant then puts them strictly on opposite sides.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Module Submodule

variable {d κ : Type*} [Fintype d] [Fintype κ]

open Classical in
/-- The two retained coordinates come first. The other coordinates form the bulk. -/
noncomputable def signalSchurComplement (H : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₂₁

/-- The determinant of a shifted definite pencil factors over its ordered roots,
with one factor per index of the generalized eigenbasis. -/
theorem OrderedPencilBasis.det_shift_eq_prod [DecidableEq d] {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (t : ℝ) :
    (t • B - C).det = B.det * ∏ i, (t - F.root i) := by
  classical
  let T := B⁻¹ * (t • B - C)
  have hu := B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit
  have diagOn (i) : T *ᵥ F.basis i = (t - F.root i) • F.basis i := by
    simp only [T, ← mulVec_mulVec, sub_mulVec, smul_mulVec, F.eigen, ← sub_smul, mulVec_smul]
    rw [mulVec_mulVec, nonsing_inv_mul B hu, one_mulVec]
  have hmat : LinearMap.toMatrix F.basis F.basis T.mulVecLin = diagonal (fun i ↦ t - F.root i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change F.basis.repr (T *ᵥ F.basis j) i = _
    rw [diagOn, map_smul, F.basis.repr_self, diagonal_apply]
    by_cases h : i = j <;> simp [h]
  have hdet := congrArg Matrix.det hmat
  rw [LinearMap.det_toMatrix, Matrix.det_mulVecLin, det_diagonal] at hdet
  rw [← hdet, ← det_mul, show B * T = t • B - C by
    dsimp only [T]
    rw [← Matrix.mul_assoc, mul_nonsing_inv B hu, Matrix.one_mul]]

/-- A positive principal block of codimension two puts every root with zero-based
index at least two strictly below the threshold. -/
private theorem bulk_root_lt [DecidableEq d] {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (t : ℝ) (b : κ ↪ d)
    (hd : Fintype.card d = Fintype.card κ + 2)
    (hb : ((t • B - C).submatrix b b).PosDef)
    (k : Fin (Fintype.card d)) (hk : 2 ≤ k.val) : F.root k < t := by
  classical
  let U := (1 : Matrix d d ℝ).submatrix (Equiv.refl d) b
  let L := U.mulVecLin
  have htr : Uᵀ = (1 : Matrix d d ℝ).submatrix b (Equiv.refl d) := by
    simp [U, transpose_submatrix]
  have restrict (A : Matrix d d ℝ) : Uᵀ * A * U = A.submatrix b b := by
    rw [htr, one_submatrix_mul b (Equiv.refl d) A]
    dsimp only [U]
    rw [mul_submatrix_one]
    rfl
  have hU : Uᵀ * U = 1 := by simpa only [Matrix.mul_one, submatrix_one_embedding] using restrict 1
  have hinj : Function.Injective L := by
    apply Function.LeftInverse.injective (g := Uᵀ.mulVecLin)
    intro v
    change Uᵀ *ᵥ (U *ᵥ v) = v
    rw [mulVec_mulVec, hU, one_mulVec]
  let V := span ℝ (Set.range (F.leading k))
  have hmeet : V ⊓ LinearMap.range L ≠ ⊥ := by
    intro h
    have hn := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr h)
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card] at hn
    have hV : finrank ℝ V = k.val + 1 := F.leading_finrank k
    omega
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
  obtain ⟨v, hv⟩ := hw.2
  have hv₀ : v ≠ 0 := by rintro rfl; exact hw₀ (hv.symm.trans L.map_zero)
  have hpos := hb.dotProduct_mulVec_pos hv₀
  rw [← restrict] at hpos
  simp only [star_trivial, ← mulVec_mulVec, dotProduct_transpose_mulVec] at hpos
  change U *ᵥ v = w at hv
  rw [hv, dotProduct_comm, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpos
  apply ((F.courantFischer k).1 w hw.1 hw₀).trans_lt
  have hp : 0 < w ⬝ᵥ (B *ᵥ w) := by simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hw₀
  exact (div_lt_iff₀ hp).mpr (by linarith only [hpos])

private theorem first_two_straddle {N : ℕ} (hn : 2 ≤ N) (r : Fin N → ℝ) (hr : Antitone r)
    (t : ℝ) (htail : ∀ k, 2 ≤ k.val → r k < t) (hd : (∏ k, (t-r k)) < 0) :
    r ((1 : Fin 2).castLE hn) < t ∧ t < r ((0 : Fin 2).castLE hn) := by
  classical
  let i := (0 : Fin 2).castLE hn
  let j := (1 : Fin 2).castLE hn
  let f := fun k ↦ t-r k
  let s := Finset.univ.erase i
  have hji : j ≠ i := fun h ↦ by have hv := congrArg Fin.val h; change 1 = 0 at hv; omega
  have hj : j ∈ s := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hp : 0 ≤ ∏ k ∈ s.erase j, f k := by
    apply Finset.prod_nonneg
    intro k hk
    obtain ⟨h₂,h₁⟩ := Finset.mem_erase.mp hk
    have h₁' := (Finset.mem_erase.mp h₁).1
    apply sub_nonneg.mpr (htail k _).le
    have h₀ : k.val ≠ 0 := fun h ↦ h₁' (Fin.ext h)
    have h₁₀ : k.val ≠ 1 := fun h ↦ h₂ (Fin.ext h)
    omega
  have hprod : f i * (f j * ∏ k ∈ s.erase j, f k) < 0 := by
    rw [Finset.mul_prod_erase s f hj, Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
    exact hd
  rw [← mul_assoc] at hprod
  have hneg : f i * f j < 0 := lt_of_not_ge fun h ↦ (mul_nonneg h hp).not_gt hprod
  have horder : r j ≤ r i := hr (show i ≤ j from Nat.zero_le _)
  change r j < t ∧ t < r i
  rcases mul_neg_iff.mp hneg with h | h <;> dsimp [f] at h <;> constructor <;> linarith

/-- For a symmetric definite pencil, a positive bulk block and a negative
two-dimensional Schur determinant give a strict threshold between its first two roots.
The equivalence can place the two signal coordinates anywhere in the original pencil. -/
theorem OrderedPencilBasis.straddle_of_schur_det_neg [DecidableEq d] {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) (t : ℝ) (e : (Fin 2 ⊕ κ) ≃ d) :
    let H := (t • B - C).submatrix e e
    let dim : 2 ≤ Fintype.card d := by have := Fintype.card_congr e; simp at this; omega
    H.toBlocks₂₂.PosDef → (signalSchurComplement H).det < 0 →
      F.root ((1 : Fin 2).castLE dim) < t ∧ t < F.root ((0 : Fin 2).castLE dim) := by
  classical
  intro H dim hbulk hschur
  have hd : Fintype.card d = Fintype.card κ + 2 := by
    simpa only [Fintype.card_sum, Fintype.card_fin, add_comm] using (Fintype.card_congr e).symm
  let _ := hbulk.isUnit.invertible
  have hdet : H.det = H.toBlocks₂₂.det * (signalSchurComplement H).det := by
    conv_lhs => rw [← fromBlocks_toBlocks H]
    simpa only [signalSchurComplement, invOf_eq_nonsing_inv] using
      det_fromBlocks₂₂ H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂
  have hs : (t • B - C).det < 0 := calc
    _ = H.det := (det_submatrix_equiv_self e _).symm
    _ = _ := hdet
    _ < 0 := mul_neg_of_pos_of_neg hbulk.det_pos hschur
  rw [F.det_shift_eq_prod] at hs
  have hprod : (∏ k, (t - F.root k)) < 0 :=
    lt_of_not_ge fun h ↦ (mul_nonneg F.metric_pos.det_pos.le h).not_gt hs
  let b : κ ↪ d := ⟨fun i ↦ e (.inr i), e.injective.comp Sum.inr_injective⟩
  apply first_two_straddle _ F.root F.decreasing t _ hprod
  intro k hk
  apply bulk_root_lt F t b hd _ k hk
  exact hbulk

section Sample

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "N" => Fintype.card J

/-- For the empirical ridge CCA pencil, the leading index is the only index
above t, and the second root is strictly below t. The block conditions may be
checked after any invertible change of pencil coordinates, including the rotations
that put the two population signal directions first. Choose U = 1 in those coordinates. -/
theorem sampleRidgeRoots_above_eq_singleton_of_schur_det_neg
    (Z : Matrix (Fin n) J ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (t : ℝ) (U : Matrix J J ℝ) (hU : IsUnit U) (e : (Fin 2 ⊕ κ) ≃ J) :
    let S := empiricalGram Z
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let H := (Uᵀ * (t • B - ridgeCrossMatrix S) * U).submatrix e e
    let dim : 2 ≤ N := by have hd := Fintype.card_congr e; simp at hd ⊢; omega
    let r := fun k ↦ selectedRidgeRoot x y k S
    H.toBlocks₂₂.PosDef → (signalSchurComplement H).det < 0 →
      (Finset.univ.filter fun k ↦ t < r k) = {((0 : Fin 2).castLE dim)} ∧
      r ((1 : Fin 2).castLE dim) < t := by
  classical
  intro S B H dim r hbulk hschur
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z) hx hy
  obtain ⟨G,hG⟩ := F.exists_congruence U hU
  have shift : t • (Uᵀ*B*U) - Uᵀ*ridgeCrossMatrix S*U = Uᵀ*(t • B-ridgeCrossMatrix S)*U := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hb : ((t • (Uᵀ*B*U) - Uᵀ*ridgeCrossMatrix S*U).submatrix e e).toBlocks₂₂.PosDef := by
    rw [shift]
    exact hbulk
  have hs : (signalSchurComplement ((t • (Uᵀ*B*U) - Uᵀ*ridgeCrossMatrix S*U).submatrix e e)).det < 0 := by
    rw [shift]
    exact hschur
  obtain ⟨h₂,h₁⟩ := G.straddle_of_schur_det_neg t e hb hs
  have eqr (k) : G.root k = r k := (congrFun hG k).trans (hr k)
  rw [eqr] at h₁ h₂
  refine ⟨?_, h₂⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have hk : (1 : Fin 2).castLE dim ≤ k := by
      have h₀ : k.val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      change 1 ≤ k.val
      omega
    have hle := G.decreasing hk
    rw [eqr, eqr] at hle
    exact (hle.trans h₂.le).not_gt h
  · rintro rfl
    exact h₁

end Sample
end Papers.arxiv_2612_50207
