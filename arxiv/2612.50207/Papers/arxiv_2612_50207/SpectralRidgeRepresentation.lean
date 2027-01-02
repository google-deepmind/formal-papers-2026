/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SpectralRidgeIdentity
public import Papers.arxiv_2612_50207.SpectralRidgePair
public import Papers.arxiv_2612_50207.SpectralRidgeTransfer
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Finite-sample ridge representation of the spectral procedure in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q

private theorem top_shift_and_eigenvector {d : Type*} [Fintype d] [DecidableEq d]
    {W : Matrix d d ℝ} (hW : W.IsHermitian) (dim : 0 < Fintype.card d) :
    let L := hW.eigenvalues₀ ⟨0,dim⟩
    (L • (1 : Matrix d d ℝ) - W).PosSemidef ∧
      ∃ z : d → ℝ, z ≠ 0 ∧ W *ᵥ z = L • z := by
  classical
  intro L
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) (β := d)
  let j := e ⟨0,dim⟩
  have hroot : hW.eigenvalues j = L := by
    simp only [j, IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, L]
  constructor
  · apply Matrix.le_iff.mp
    rw [← Algebra.algebraMap_eq_smul_one]
    apply le_algebraMap_of_spectrum_le _ hW
    intro r hr
    obtain ⟨i,rfl⟩ := hW.spectrum_real_eq_range_eigenvalues ▸ hr
    exact hW.eigenvalues₀_antitone (show (⟨0,dim⟩ : Fin (Fintype.card d)) ≤ e.symm i
      from Nat.zero_le _)
  · exact ⟨(hW.eigenvectorBasis j).ofLp, fun hz ↦ hW.eigenvectorBasis.toBasis.ne_zero j
      (WithLp.ofLp_injective 2 hz), hroot ▸ hW.mulVec_eigenvectorBasis j⟩

/-- Separate nonzero changes of scale preserve the fresh-score squared correlation. -/
theorem scoreCorrSq_smul_blocks (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Sxy : Matrix (Fin p) (Fin q) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    scoreCorrSq Sxx Sxy Syy (c • a) (d • b) = scoreCorrSq Sxx Sxy Syy a b := by
  simp only [scoreCorrSq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    div_eq_mul_inv, _root_.mul_inv_rev, mul_pow]
  field_simp [hc,hd]

/-- Multiplying the transformed spectral vector by `r` rescales its two original
coefficient blocks by `r / √gx` and `r / √gy`, respectively. -/
theorem spectralScale_blocks (gx gy r : ℝ) (z : J → ℝ) :
    let v := r • (spectralScale p q gx gy *ᵥ z)
    v ∘ Sum.inl = (r / Real.sqrt gx) • (z ∘ Sum.inl) ∧
      v ∘ Sum.inr = (r / Real.sqrt gy) • (z ∘ Sum.inr) := by
  constructor <;> funext i <;>
    simp [Function.comp_apply, spectralScale, mulVec_diagonal, div_eq_mul_inv, mul_assoc]

/-- The exact finite-sample representation in Corollary C.5. For a positive largest
eigenvalue, every nonzero vector in its eigenspace gives a leading ridge direction after a
positive normalization. The original two blocks attain the ridge objective; they have
the same fresh-score squared correlation as the normalized pair for any covariance. -/
theorem spectralRidge_representation (Z : Matrix (Fin n) J ℝ)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) :
    let dim : 2 ≤ Fintype.card J := by simp; omega
    let gx := (p : ℝ)/n
    let gy := (q : ℝ)/n
    let κ := (gx * gy) ^ (1/4 : ℝ)
    let W := spectralMatrix Z κ
    let L := (spectralMatrix_isHermitian Z κ).eigenvalues₀ ((0 : Fin 2).castLE dim)
    let pen := (gx*L/κ, gy*L/κ)
    let S := empiricalGram Z
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ pen.1 pen.2
    let D := spectralScale p q gx gy
    0 < L →
      0 < pen.1 ∧ 0 < pen.2 ∧
      L • (1 : Matrix J J ℝ) - W = D * (κ • B - ridgeCrossMatrix S) * D ∧
      (L • (1 : Matrix J J ℝ) - W).PosSemidef ∧
      selectedRidgeRoot pen.1 pen.2 ((0 : Fin 2).castLE dim) S = κ ∧
      ∀ z : J → ℝ, z ≠ 0 → W *ᵥ z = L • z →
        let a := z ∘ Sum.inl
        let b := z ∘ Sum.inr
        let w := D *ᵥ z
        ridgeCrossMatrix S *ᵥ w = κ • (B *ᵥ w) ∧
        a ≠ 0 ∧ b ≠ 0 ∧ ridgePairObjective S pen a b = κ ∧
        (∀ a' b', a' ≠ 0 → b' ≠ 0 → |ridgePairObjective S pen a' b'| ≤ κ) ∧
        ∃ r : ℝ, 0 < r ∧ IsNormalizedLeadingRidgeDirection S dim pen (r • w) ∧
          ∀ Sxx Sxy Syy, scoreCorrSq Sxx Sxy Syy ((r • w) ∘ Sum.inl) ((r • w) ∘ Sum.inr)
            = scoreCorrSq Sxx Sxy Syy a b := by
  intro dim gx gy κ W L pen S B D hL
  have hgx : 0 < gx := by dsimp only [gx]; positivity
  have hgy : 0 < gy := by dsimp only [gy]; positivity
  have hk : 0 < κ := Real.rpow_pos_of_pos (mul_pos hgx hgy) _
  have hx : 0 < pen.1 := div_pos (mul_pos hgx hL) hk
  have hy : 0 < pen.2 := div_pos (mul_pos hgy hL) hk
  have hS := empiricalGram_posSemidef Z
  have hid := spectralRidge_identity Z hn hp hq hk L
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact spectralScale_transpose p q gx gy
  obtain ⟨hub,z₀,hz₀,he₀⟩ := top_shift_and_eigenvector (spectralMatrix_isHermitian Z κ)
    (show 0 < Fintype.card J by omega)
  have transfer := spectralRidgeDirection_of_congruence S hS dim hx hy D W hD
    (spectralScale_isUnit p q hgx hgy) hub hid
  have hroot := (transfer z₀ hz₀ he₀).1
  refine ⟨hx,hy,hid,hub,hroot,?_⟩
  intro z hz he a b w
  obtain ⟨_,heq,r,hr,hfit⟩ := transfer z hz he
  obtain ⟨ha,hb,hat,hall⟩ := hfit.maximizes_ridgePairObjective hS hx hy (hroot.symm ▸ hk)
  have hblocks : (r • w) ∘ Sum.inl = (r / Real.sqrt gx) • a ∧
      (r • w) ∘ Sum.inr = (r / Real.sqrt gy) • b := spectralScale_blocks gx gy r z
  obtain ⟨hleft,hright⟩ := hblocks
  have hc := div_pos hr (Real.sqrt_pos.mpr hgx)
  have hd := div_pos hr (Real.sqrt_pos.mpr hgy)
  have hval := (congrArg₂ (ridgePairObjective S pen) hleft hright).trans
    (ridgePairObjective_smul_of_pos S pen a b hc hd)
  refine ⟨heq, fun h ↦ ha (hleft.trans (by rw [h,smul_zero])),
    fun h ↦ hb (hright.trans (by rw [h,smul_zero])), hval.symm.trans (hat.trans hroot),
    ?_, r, hr, hfit, ?_⟩
  · exact fun a' b' ha' hb' ↦ (hall a' b' ha' hb').trans_eq (hat.trans hroot)
  · intro Sxx Sxy Syy
    exact (congrArg₂ (scoreCorrSq Sxx Sxy Syy) hleft hright).trans
      (scoreCorrSq_smul_blocks Sxx Sxy Syy a b hc.ne' hd.ne')

end Papers.arxiv_2612_50207
