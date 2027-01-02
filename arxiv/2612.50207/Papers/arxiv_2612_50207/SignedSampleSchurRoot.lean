/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeadingRootShiftOrder
public import Papers.arxiv_2612_50207.RidgeSchurOrder
public import Papers.arxiv_2612_50207.SignedSampleSchurFormula
import Mathlib.Tactic

/-! # The sign of the sample Schur complement at the leading ridge root (Proposition C.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- At a positive evaluation level, the Schur complement is positive semidefinite
exactly when the level reaches the largest sample ridge root. It is positive
definite exactly above that root. The two Gram matrices use the same divisor n,
which can differ from the number of rows when the data are given as contrasts. -/
theorem signedSampleSchur_order_iff (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (dim : 0 < Fintype.card I) (hn : 0 < n)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    let s := selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y))
    ((signedSampleSchur n X Y x y t).PosSemidef ↔ s ≤ t) ∧
      ((signedSampleSchur n X Y x y t).PosDef ↔ s < t) := by
  intro s
  let W := fromCols X Y
  let S := bulkGram n W
  let K := bulkShiftedPencil n W x y t
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  obtain ⟨F,hr,_⟩ := selectedRidgeBasis_spec S hS hx hy
  have hs : F.root ⟨0,dim⟩ = s := hr _
  have hformula : K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁ =
      signedSampleSchur n X Y x y t :=
    samplePencil_schurComplement_eq_signedSampleSchur n X Y x hy ht hn
  obtain ⟨_,hpsd,hpd⟩ := ridgeSchurOrder S hS x hy ht
  rw [← hformula, ← hs]
  exact ⟨hpsd.symm.trans (F.shift_posSemidef_iff_leading_le dim t),
    hpd.symm.trans (F.shift_posDef_iff_leading_lt dim t)⟩

/-- At a positive leading root the Schur complement is positive semidefinite
and singular, regardless of the multiplicity of the root. -/
theorem signedSampleSchur_at_leadingRoot (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (dim : 0 < Fintype.card I) (hn : 0 < n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let s := selectedRidgeRoot x y ⟨0,dim⟩ (bulkGram n (fromCols X Y))
    0 < s → (signedSampleSchur n X Y x y s).PosSemidef ∧
      (signedSampleSchur n X Y x y s).det = 0 := by
  intro s hs
  obtain ⟨hnonstrict,hstrict⟩ := signedSampleSchur_order_iff n X Y dim hn hx hy hs
  have hpsd := hnonstrict.mpr le_rfl
  refine ⟨hpsd, ?_⟩
  by_contra hdet
  exact (lt_irrefl s) (hstrict.mp (hpsd.posDef_iff_det_ne_zero.mpr hdet))

end Papers.arxiv_2612_50207
