/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeRoots
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! # The Schur complement of the second view in a ridge pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- At a positive shift, a positive ridge penalty on the second view makes its
diagonal block positive definite. Both weak and strict positivity of the full
pencil are then equivalent to the corresponding condition on the first-view
Schur complement. -/
theorem ridgeSchurOrder {p q : ℕ} (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hS : S.PosSemidef) (x : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    let K := t • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - ridgeCrossMatrix S
    let G := K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁
    K.toBlocks₂₂.PosDef ∧ (K.PosSemidef ↔ G.PosSemidef) ∧ (K.PosDef ↔ G.PosDef) := by
  intro K G
  let D := K.toBlocks₂₂
  let V := K.toBlocks₁₂
  have hp : D = t • (S.toBlocks₂₂ + y • 1) := by
    ext i j
    simp [D,K,toBlocks₂₂,ridgeMatrix,ridgeCrossMatrix]
  have hD : D.PosDef := hp ▸ (PosDef.posSemidef_add (hS.submatrix Sum.inr) (PosDef.one.smul hy)).smul ht
  have hs : S.toBlocks₁₂ᴴ = S.toBlocks₂₁ := congrArg Matrix.toBlocks₂₁ hS.isHermitian.eq
  have hV : Vᴴ = K.toBlocks₂₁ := by
    have hv₁ : V = -S.toBlocks₁₂ := by
      ext i j
      simp [V,K,toBlocks₁₂,ridgeMatrix,ridgeCrossMatrix]
    have hv₂ : K.toBlocks₂₁ = -S.toBlocks₂₁ := by
      ext i j
      simp [K,toBlocks₂₁,ridgeMatrix,ridgeCrossMatrix]
    rw [hv₁,hv₂,conjTranspose_neg,hs]
  let : Invertible D := hD.isUnit.invertible
  have hblock : fromBlocks K.toBlocks₁₁ V Vᴴ D = K := by rw [hV,fromBlocks_toBlocks]
  have hg : K.toBlocks₁₁ - V * D⁻¹ * Vᴴ = G := by rw [hV]
  have hweak : K.PosSemidef ↔ G.PosSemidef := by
    simpa only [hblock,hg] using PosDef.fromBlocks₂₂ K.toBlocks₁₁ V hD
  have hdet : K.det = D.det * G.det := by
    conv_lhs => rw [← fromBlocks_toBlocks K]
    simpa only [D,G,invOf_eq_nonsing_inv] using
      det_fromBlocks₂₂ K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂
  refine ⟨hD,hweak,⟨?_,?_⟩⟩
  · intro hK
    apply (hweak.mp hK.posSemidef).posDef_iff_det_ne_zero.mpr
    intro hz
    exact hK.det_pos.ne' (by rw [hdet,hz,mul_zero])
  · intro hG
    exact (hweak.mpr hG.posSemidef).posDef_iff_det_ne_zero.mpr
      (hdet ▸ mul_ne_zero hD.det_pos.ne' hG.det_pos.ne')

end Papers.arxiv_2612_50207
