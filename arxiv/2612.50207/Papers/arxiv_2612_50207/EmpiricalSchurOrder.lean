/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootProbability
import Mathlib.Tactic

/-! # Monotonicity of the empirical signal Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι]

/-- A Hermitian matrix has a Hermitian signal Schur complement, including
when its totalized bulk inverse is zero. -/
theorem signalSchurComplement_isHermitian {H : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ}
    (hH : H.IsHermitian) : (signalSchurComplement H).IsHermitian := by
  classical
  have hx : H.toBlocks₁₂ᴴ = H.toBlocks₂₁ := congrArg Matrix.toBlocks₂₁ hH.eq
  have hb : H.toBlocks₂₂.IsHermitian := hH.submatrix Sum.inr
  unfold signalSchurComplement
  rw [← hx, ← IsHermitian.fromBlocks₂₂ _ _ hb, hx, fromBlocks_toBlocks]
  exact hH

omit [Fintype ι] in
private theorem empiricalShiftedBlocks_hermitian {n a b : ℕ} (Z : Matrix (Fin n) (Fin a ⊕ Fin b) ℝ)
    (U : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (e : Fin 2 ⊕ ι ≃ Fin a ⊕ Fin b)
    (x y t : ℝ) : (empiricalShiftedBlocks Z x y t U e).IsHermitian := by
  let S := empiricalGram Z
  have hS := (empiricalGram_posSemidef Z).isHermitian
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    cases i <;> cases j <;> first | exact hS.apply _ _ | simp [ridgeCrossMatrix]
  have hB : (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y).IsHermitian :=
    ((hS.submatrix Sum.inl).add (isHermitian_one.smul (show IsSelfAdjoint x from rfl))).fromBlocks
      (by simp) ((hS.submatrix Sum.inr).add (isHermitian_one.smul (show IsSelfAdjoint y from rfl)))
  apply IsHermitian.submatrix
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_conjTranspose_mul_mul U ((hB.smul (show IsSelfAdjoint t from rfl)).sub hC)

/-- The empirical signal Schur matrix is Hermitian for all real penalties and
shifts and for every fixed change of coordinates. -/
theorem empiricalSignalSchur_isHermitian {n a b : ℕ} (Z : Matrix (Fin n) (Fin a ⊕ Fin b) ℝ)
    (U : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (e : Fin 2 ⊕ ι ≃ Fin a ⊕ Fin b)
    (x y t : ℝ) : (signalSchurComplement (empiricalShiftedBlocks Z x y t U e)).IsHermitian :=
  signalSchurComplement_isHermitian (empiricalShiftedBlocks_hermitian Z U e x y t)

/-- Subtracting a signal block from a Hermitian matrix leaves a positive
semidefinite matrix exactly when the block is below the Schur complement. -/
private theorem signalBlock_le_iff {H : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ}
    (hH : H.IsHermitian) (hb : H.toBlocks₂₂.PosDef) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ≤ signalSchurComplement H ↔ fromBlocks A 0 0 (0 : Matrix ι ι ℝ) ≤ H := by
  classical
  let D := H.toBlocks₂₂
  let V := H.toBlocks₁₂
  have hx : Vᴴ = H.toBlocks₂₁ := congrArg Matrix.toBlocks₂₁ hH.eq
  have hfull : H - fromBlocks A 0 0 (0 : Matrix ι ι ℝ) =
      fromBlocks (H.toBlocks₁₁ - A) V Vᴴ D := by
    rw [hx]
    ext (i|i) (j|j) <;> simp [V,D,toBlocks₁₁,toBlocks₂₂,toBlocks₁₂,toBlocks₂₁]
  let : Invertible D := hb.isUnit.invertible
  rw [Matrix.le_iff, Matrix.le_iff, hfull, PosDef.fromBlocks₂₂ _ _ (show D.PosDef from hb)]
  rw [hx]
  change (H.toBlocks₁₁ - V * D⁻¹ * H.toBlocks₂₁ - A).PosSemidef ↔
    (H.toBlocks₁₁ - A - V * D⁻¹ * H.toBlocks₂₁).PosSemidef
  rw [sub_right_comm]

/-- Ordering two Hermitian matrices orders their signal Schur complements
as soon as the lower matrix has a positive definite bulk block. -/
theorem signalSchurComplement_mono_of_bulk_posDef
    {H G : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ} (hH : H.IsHermitian)
    (h : H ≤ G) (hb : H.toBlocks₂₂.PosDef) :
    G.toBlocks₂₂.PosDef ∧ signalSchurComplement H ≤ signalSchurComplement G := by
  have hd := Matrix.le_iff.mp h
  have hd₂ : (G.toBlocks₂₂-H.toBlocks₂₂).PosSemidef := hd.submatrix Sum.inr
  have hG : G.IsHermitian := by
    simpa only [sub_add_cancel] using hd.isHermitian.add hH
  have hb' : G.toBlocks₂₂.PosDef := by
    simpa only [sub_add_cancel] using PosDef.posSemidef_add hd₂ hb
  refine ⟨hb', (signalBlock_le_iff hG hb' _).mpr ?_⟩
  exact ((signalBlock_le_iff hH hb _).mp le_rfl).trans h

/-- Raising both ridge penalties and the nonnegative shift preserves bulk
positivity and increases the signal Schur complement in the Löwner order. -/
theorem empiricalSchur_mono {n a b : ℕ} (Z : Matrix (Fin n) (Fin a ⊕ Fin b) ℝ)
    (U : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (e : Fin 2 ⊕ ι ≃ Fin a ⊕ Fin b)
    {z w : ℝ × ℝ} {t₁ t₂ : ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) (ht₁ : 0 ≤ t₁)
    (hzw : z ≤ w) (hts : t₁ ≤ t₂)
    (hb : (empiricalShiftedBlocks Z z.1 z.2 t₁ U e).toBlocks₂₂.PosDef) :
    (empiricalShiftedBlocks Z w.1 w.2 t₂ U e).toBlocks₂₂.PosDef ∧
      signalSchurComplement (empiricalShiftedBlocks Z z.1 z.2 t₁ U e) ≤
        signalSchurComplement (empiricalShiftedBlocks Z w.1 w.2 t₂ U e) := by
  let S := empiricalGram Z
  let B (v : ℝ × ℝ) := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ v.1 v.2
  let C := ridgeCrossMatrix S
  have hS := empiricalGram_posSemidef Z
  have hB : 0 ≤ B z := by
    simpa only [zero_smul] using
      ridgeMatrix_lower_bound S.toBlocks₁₁ S.toBlocks₂₂ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr)
        hz₁.le hz₂.le
  have hd : B w - B z = ridgeMatrix 0 0 (w.1-z.1) (w.2-z.2) := by
    ext (i|i) (j|j) <;> simp [B,ridgeMatrix,sub_smul]
  have hBw : B z ≤ B w := by
    rw [Matrix.le_iff, hd]
    exact (show 0 ≤ ridgeMatrix (0 : Matrix (Fin a) (Fin a) ℝ) (0 : Matrix (Fin b) (Fin b) ℝ)
      (w.1-z.1) (w.2-z.2) from by
      simpa only [zero_smul] using ridgeMatrix_lower_bound _ _ .zero .zero
        (sub_nonneg.mpr hzw.1) (sub_nonneg.mpr hzw.2)).posSemidef
  have hordered : t₁ • B z - C ≤ t₂ • B w - C :=
    sub_le_sub_right ((smul_le_smul_of_nonneg_right hts hB).trans
      (smul_le_smul_of_nonneg_left hBw (ht₁.trans hts))) C
  apply signalSchurComplement_mono_of_bulk_posDef (empiricalShiftedBlocks_hermitian Z U e z.1 z.2 t₁) _ hb
  apply Matrix.le_iff.mpr
  have hh := ((Matrix.le_iff.mp hordered).conjTranspose_mul_mul_same U).submatrix e
  have submat (A D : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) :
      (A-D).submatrix e e = A.submatrix e e - D.submatrix e e := by ext; rfl
  simpa only [empiricalShiftedBlocks, conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,
    Matrix.sub_mul, submat, S,B,C] using hh

end Papers.arxiv_2612_50207
