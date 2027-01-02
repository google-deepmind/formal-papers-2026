/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OrdinaryCCADimensionOrder
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic

/-! # The squared ordinary CCA root and the sample CCA matrix

Bao, Hu, Pan and Zhou (2019, Section 1.1) use the eigenvalues of the q-by-q matrix
C_yx. Eliminating the first block of a pencil eigenvector gives this matrix. The
argument below also handles a zero leading root and repeated eigenvalues.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Module Set

variable {p q n : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- Bao et al.'s Y-side CCA matrix, evaluated at the four blocks of a joint Gram matrix. -/
noncomputable def ccaMatrixYX (S : M) : Matrix (Fin q) (Fin q) ℝ :=
  S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂

private theorem inv_mulVec_eq_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : A.PosDef)
    (v w : Fin d → ℝ) : A⁻¹ *ᵥ v = w ↔ v = A *ᵥ w := by
  have hu := A.isUnit_iff_isUnit_det.mp h.isUnit
  constructor
  · intro he
    rw [← he, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  · intro he
    rw [he, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

private theorem ordinary_root_blocks (S : M)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef) (r : ℝ) :
    IsRidgeRoot S 0 0 r ↔ ∃ (a : Fin p → ℝ) (b : Fin q → ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
      (S.toBlocks₁₁⁻¹ * S.toBlocks₁₂) *ᵥ b = r • a ∧
      (S.toBlocks₂₂⁻¹ * S.toBlocks₂₁) *ᵥ a = r • b := by
  simp only [← mulVec_mulVec, inv_mulVec_eq_iff _ hX, inv_mulVec_eq_iff _ hY, mulVec_smul]
  constructor
  · rintro ⟨w, hw, he⟩
    simp only [ridgeCrossMatrix, ridgeMatrix, zero_smul, add_zero, fromBlocks_mulVec,
      zero_mulVec, zero_add] at he
    refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, ?_, funext fun i ↦ congrFun he (.inl i),
      funext fun j ↦ congrFun he (.inr j)⟩
    by_contra! hz
    apply hw
    funext i
    cases i with
    | inl i => exact congrFun hz.1 i
    | inr i => exact congrFun hz.2 i
  · rintro ⟨a, b, hn, ha, hb⟩
    refine ⟨Sum.elim a b, ?_, ?_⟩
    · intro hz
      rcases hn with h | h
      · exact h (funext fun i ↦ congrFun hz (.inl i))
      · exact h (funext fun j ↦ congrFun hz (.inr j))
    · simp only [ridgeCrossMatrix, ridgeMatrix, zero_smul, add_zero, fromBlocks_mulVec,
        zero_mulVec, zero_add]
      funext i
      cases i with
      | inl i => exact congrFun ha i
      | inr i => exact congrFun hb i

private theorem mem_spectrum_iff_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_mulVecLin, ← End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, hn, hv⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hv, hn⟩

/-- A positive pencil root corresponds in both directions to its square in the spectrum
of C_yx. Zero can have different multiplicities in the two matrices. -/
theorem ordinary_positive_root_iff_sq_mem_spectrum (S : M)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef) {r : ℝ} (hr : 0 < r) :
    IsRidgeRoot S 0 0 r ↔ r^2 ∈ spectrum ℝ (ccaMatrixYX S) := by
  let U := S.toBlocks₁₁⁻¹ * S.toBlocks₁₂
  let V := S.toBlocks₂₂⁻¹ * S.toBlocks₂₁
  have hprod : ccaMatrixYX S = V * U := by simp only [ccaMatrixYX, U, V, Matrix.mul_assoc]
  rw [ordinary_root_blocks S hX hY, mem_spectrum_iff_mulVec, hprod]
  constructor
  · rintro ⟨a, b, hn, ha, hb⟩
    change U *ᵥ b = r • a at ha
    change V *ᵥ a = r • b at hb
    refine ⟨b, ?_, ?_⟩
    · rintro rfl
      have hz : r • a = 0 := ha.symm.trans (mulVec_zero _)
      exact hn.elim (fun h ↦ h ((smul_eq_zero.mp hz).resolve_left hr.ne')) (fun h ↦ h rfl)
    · rw [← mulVec_mulVec, ha, mulVec_smul, hb, smul_smul, sq]
  · rintro ⟨b, hn, hb⟩
    refine ⟨U *ᵥ b, r • b, Or.inr (smul_ne_zero hr.ne' hn), mulVec_smul .., ?_⟩
    change V *ᵥ (U *ᵥ b) = r • r • b
    rw [mulVec_mulVec, hb, smul_smul, sq]

/-- In the ordered generalized eigenbasis for (S_yx S_xx⁻¹ S_xy, S_yy), Bao's matrix
is diagonal with nonnegative entries. In particular this covers singular cross blocks. -/
theorem ccaMatrixYX_ordered_diagonal (S : M) (hS : S.PosSemidef)
    (hX : S.toBlocks₁₁.PosDef) (hY : S.toBlocks₂₂.PosDef) :
    ∃ (b : Basis (Fin q) ℝ (Fin q → ℝ)) (d : Fin q → ℝ),
      Antitone d ∧ (∀ j, 0 ≤ d j) ∧
      (ccaMatrixYX S).mulVecLin.toMatrix b b = diagonal d := by
  let K := S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂
  have hsym : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.isHermitian.apply (.inr i) (.inl j)).symm
  have hK : K.PosSemidef := by
    simpa only [K, hsym, conjTranspose_eq_transpose_of_trivial] using
      hX.inv.posSemidef.conjTranspose_mul_mul_same S.toBlocks₁₂
  let G := OrderedPencilBasis.ofPosDef K S.toBlocks₂₂ hK.isHermitian hY
  let e : Fin q ≃o Fin (Fintype.card (Fin q)) := Fin.castOrderIso (Fintype.card_fin q).symm
  let b := G.basis.reindex e.symm.toEquiv
  let d := fun j ↦ G.root (e j)
  have hb (j) : b j = G.basis (e j) := by simp [b]
  have he (j) : (ccaMatrixYX S).mulVecLin (b j) = d j • b j := by
    change ccaMatrixYX S *ᵥ b j = _
    rw [show ccaMatrixYX S = S.toBlocks₂₂⁻¹ * K by simp only [ccaMatrixYX, K, Matrix.mul_assoc],
      ← mulVec_mulVec, inv_mulVec_eq_iff _ hY, mulVec_smul, hb]
    exact G.eigen (e j)
  refine ⟨b, d, G.decreasing.comp_monotone e.monotone, ?_, ?_⟩
  · intro j
    have h := hK.dotProduct_mulVec_nonneg (G.basis (e j))
    simpa only [star_trivial, G.eigen, dotProduct_smul, G.orth, ite_true, smul_eq_mul,
      mul_one, d] using h
  · ext i j
    rw [LinearMap.toMatrix_apply, he]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]

/-- The squared leading ordinary CCA root is the greatest eigenvalue of the actual
q-by-q sample CCA matrix C_yx from Bao et al., including when that eigenvalue is zero. -/
theorem ordinaryLeadingRootOfPair_sq_isGreatest_spectrum
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef) :
    IsGreatest (spectrum ℝ (ccaMatrixYX (empiricalGram (fromCols X Y))))
      ((ordinaryLeadingRootOfPair (X,Y))^2) := by
  let S := empiricalGram (fromCols X Y)
  have hS := empiricalGram_posSemidef (fromCols X Y)
  obtain ⟨b, d, _, hn, he⟩ := ccaMatrixYX_ordered_diagonal S hS hX hY
  have hs : spectrum ℝ (ccaMatrixYX S) = range d := by
    rw [← Matrix.spectrum_mulVecLin, ← LinearMap.spectrum_toMatrix _ b, he, spectrum_diagonal]
  let r := ordinaryLeadingRootOfPair (X,Y)
  let k : Fin (Fintype.card (Fin p ⊕ Fin (q+1))) := ⟨0, by simp⟩
  obtain ⟨F, hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S hS hX hY
    (le_refl 0) (le_refl 0)
  have htop : F.root k = r := hF k
  have hr : 0 ≤ r := htop ▸ F.ridgeRoot_nonneg_of_lt_max k (by dsimp [k]; omega)
  have upper {μ : ℝ} (hμ : μ ∈ spectrum ℝ (ccaMatrixYX S)) : μ ≤ r^2 := by
    by_cases hpos : 0 < μ
    · have hm : (Real.sqrt μ)^2 ∈ spectrum ℝ (ccaMatrixYX S) := by
        rwa [Real.sq_sqrt hpos.le]
      have hroot := (ordinary_positive_root_iff_sq_mem_spectrum S hX hY
        (Real.sqrt_pos.2 hpos)).2 hm
      obtain ⟨i, hi⟩ := (isRidgeRoot_iff_exists_ordered_root S F).1 hroot
      have hle : Real.sqrt μ ≤ r := hi ▸ (htop ▸ F.decreasing (show k ≤ i from Nat.zero_le _))
      simpa only [Real.sq_sqrt hpos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg μ) hle 2
    · exact (le_of_not_gt hpos).trans (sq_nonneg _)
  refine ⟨?_, fun _ hμ ↦ upper hμ⟩
  by_cases hpos : 0 < r
  · exact (ordinary_positive_root_iff_sq_mem_spectrum S hX hY hpos).1
      ((isRidgeRoot_iff_exists_ordered_root S F).2 ⟨k, htop⟩)
  · have hz := le_antisymm (le_of_not_gt hpos) hr
    have hmem : d 0 ∈ spectrum ℝ (ccaMatrixYX S) := hs ▸ mem_range_self 0
    have heq : d 0 = r^2 := le_antisymm (upper hmem) (by rw [hz]; simpa using hn 0)
    exact heq ▸ hmem

/-- Equality with the maximum written as the supremum of the real matrix spectrum. -/
theorem ordinaryLeadingRootOfPair_sq_eq_sSup_spectrum
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef) :
    (ordinaryLeadingRootOfPair (X,Y))^2 =
      sSup (spectrum ℝ (ccaMatrixYX (empiricalGram (fromCols X Y)))) :=
  (ordinaryLeadingRootOfPair_sq_isGreatest_spectrum X Y hX hY).csSup_eq.symm

/-- The X-side matrix in equation (1.2) has the same largest eigenvalue. -/
theorem ordinaryLeadingRootOfPair_sq_isGreatest_spectrum_XY
    (X : Matrix (Fin n) (Fin (p+1)) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef) :
    let S := empiricalGram (fromCols X Y)
    IsGreatest (spectrum ℝ (S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁))
      ((ordinaryLeadingRootOfPair (X,Y))^2) := by
  intro S
  rw [ordinaryLeadingRootOfPair_swap X Y hX hY]
  exact ordinaryLeadingRootOfPair_sq_isGreatest_spectrum Y X hY hX

/-- For a nonnegative correlation threshold the exceedance events on the two scales agree. -/
theorem lt_ordinaryLeadingRootOfPair_iff_sq_lt_sSup_spectrum
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin (q+1)) ℝ)
    (hX : (empiricalGram X).PosDef) (hY : (empiricalGram Y).PosDef) {t : ℝ} (ht : 0 ≤ t) :
    t < ordinaryLeadingRootOfPair (X,Y) ↔
      t^2 < sSup (spectrum ℝ (ccaMatrixYX (empiricalGram (fromCols X Y)))) := by
  let S := empiricalGram (fromCols X Y)
  obtain ⟨F, hF⟩ := exists_orderedRidgeBasis_of_definite_marginals S
    (empiricalGram_posSemidef _) hX hY (le_refl 0) (le_refl 0)
  let k : Fin (Fintype.card (Fin p ⊕ Fin (q+1))) := ⟨0, by simp⟩
  have htop : F.root k = ordinaryLeadingRootOfPair (X,Y) := hF k
  have hr := F.ridgeRoot_nonneg_of_lt_max k (by dsimp [k]; omega)
  rw [htop] at hr
  rw [← ordinaryLeadingRootOfPair_sq_eq_sSup_spectrum X Y hX hY]
  exact (sq_lt_sq₀ ht hr).symm

end Papers.arxiv_2612_50207
