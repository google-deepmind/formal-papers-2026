/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SpectralRidgeIdentity
public import Papers.arxiv_2612_50207.MeasurableRidgeBasis
public import Papers.arxiv_2612_50207.LeadingRootShiftOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Comparing a spectral eigenvalue with a fixed level -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

private theorem spectral_shift_psd_iff {d : Type*} [Fintype d] [DecidableEq d]
    {W : Matrix d d ℝ} (hW : W.IsHermitian) (dim : 0 < Fintype.card d) (c : ℝ) :
    (c • (1 : Matrix d d ℝ) - W).PosSemidef ↔ hW.eigenvalues₀ ⟨0,dim⟩ ≤ c := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) (β := d)
  let first : Fin (Fintype.card d) := ⟨0,dim⟩
  have ht : hW.eigenvalues (e first) = hW.eigenvalues₀ first := by
    simp only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  rw [← Matrix.le_iff, ← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le (R := ℝ) (a := W) hW.isSelfAdjoint]
  constructor
  · intro h
    exact ht ▸ h _ (hW.eigenvalues_mem_spectrum_real (e first))
  · rintro h t ht'
    obtain ⟨i,rfl⟩ := hW.spectrum_real_eq_range_eigenvalues ▸ ht'
    exact (hW.eigenvalues₀_antitone (show first ≤ e.symm i from Nat.zero_le _)).trans h

/-- At any positive trial level `c`, the spectral eigenvalue exceeds `c` exactly when
the leading ridge root at the corresponding trial penalties exceeds `κ`. This comparison
also covers repeated leading eigenvalues and arbitrary residual rows with divisor `n`. -/
theorem spectralMatrix_gt_iff_ridgeRoot_gt {n p q : ℕ}
    (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    let first : Fin (Fintype.card (Fin p ⊕ Fin q)) := ⟨0, by simp; omega⟩
    let gx := (p : ℝ) / n
    let gy := (q : ℝ) / n
    c < (spectralMatrix_isHermitian Z κ).eigenvalues₀ first ↔
      κ < selectedRidgeRoot (gx*c/κ) (gy*c/κ) first (empiricalGram Z) := by
  intro first gx gy
  let S := empiricalGram Z
  let D := spectralScale p q gx gy
  let M := κ • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (gx*c/κ) (gy*c/κ) - ridgeCrossMatrix S
  have hg : 0 < gx := by dsimp only [gx]; positivity
  have hk : 0 < gy := by dsimp only [gy]; positivity
  have hD : Dᴴ = D := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact spectralScale_transpose p q gx gy
  have congr : (D * M * D).PosSemidef ↔ M.PosSemidef := by
    have hunit : IsUnit D := spectralScale_isUnit p q hg hk
    simpa only [Matrix.star_eq_conjTranspose, hD] using
      hunit.posSemidef_star_left_conjugate_iff (x := M)
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S (empiricalGram_posSemidef Z)
    (div_pos (mul_pos hg hc) hκ) (div_pos (mul_pos hk hc) hκ)
  have ord := F.shift_posSemidef_iff_leading_le first.isLt κ
  have shift := spectral_shift_psd_iff (spectralMatrix_isHermitian Z κ) first.isLt c
  rw [spectralRidge_identity Z hn hp hq hκ c] at shift
  have weak := shift.symm.trans (congr.trans ord)
  rw [hr] at weak
  simpa only [not_le] using not_congr weak

end Papers.arxiv_2612_50207
