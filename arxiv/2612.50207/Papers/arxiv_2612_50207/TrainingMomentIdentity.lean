/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformScoreVariances
public import Papers.arxiv_2612_50207.FittedTrainingCovariance
import Mathlib.Tactic

/-! # The training covariance for every normalized leading ridge direction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- At a positive leading root, each block has ridge energy one half and the
training cross covariance equals half the root. The identity holds for every
normalized direction in a tied leading eigenspace. -/
theorem IsNormalizedLeadingRidgeDirection.trainingScoreCovariance_eq
    {S : Matrix I I ℝ} {dim : 2 ≤ Fintype.card I} {z : ℝ × ℝ} {w : I → ℝ}
    (hw : IsNormalizedLeadingRidgeDirection S dim z w) (hS : S.IsHermitian)
    (hs : 0 < selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S) :
    let s := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S
    let a := w ∘ Sum.inl
    let b := w ∘ Sum.inr
    scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ a b =
      !![1/2-z.1*‖toLp 2 a‖^2, s/2; s/2, 1/2-z.2*‖toLp 2 b‖^2] := by
  intro s a b
  let L := S.toBlocks₁₁ + z.1 • 1
  let M := S.toBlocks₂₂ + z.2 • 1
  obtain ⟨hn,he⟩ := hw
  change ridgeCrossMatrix S *ᵥ w = s • (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2 *ᵥ w) at he
  simp only [ridgeCrossMatrix,ridgeMatrix,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero] at he
  have hleft : S.toBlocks₁₂ *ᵥ b = s • (L *ᵥ a) := funext fun i ↦ congrFun he (Sum.inl i)
  have hright : S.toBlocks₂₁ *ᵥ a = s • (M *ᵥ b) := funext fun i ↦ congrFun he (Sum.inr i)
  rw [ridgeMatrix,fromBlocks_mulVec,dotProduct_block] at hn
  simp only [zero_mulVec,add_zero,zero_add] at hn
  change a ⬝ᵥ (L *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = 1 at hn
  have hsym : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.apply (Sum.inr i) (Sum.inl j)).symm
  have balance : b ⬝ᵥ (M *ᵥ b) = a ⬝ᵥ (L *ᵥ a) := by
    apply mul_left_cancel₀ (show s ≠ 0 from hs.ne')
    change s • (b ⬝ᵥ (M *ᵥ b)) = s • (a ⬝ᵥ (L *ᵥ a))
    rw [← dotProduct_smul, ← dotProduct_smul, ← hright, ← hleft, hsym,
      dotProduct_transpose_mulVec]
  have ha : a ⬝ᵥ (L *ᵥ a) = 1/2 := by linarith only [hn,balance]
  have hb : b ⬝ᵥ (M *ᵥ b) = 1/2 := balance.trans ha
  have hxy : a ⬝ᵥ (S.toBlocks₁₂ *ᵥ b) = s/2 := by
    rw [hleft,dotProduct_smul,smul_eq_mul,ha]
    ring
  simp only [L,M,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dot_self_eq_normSq] at ha hb
  simp only [scoreCovariance,eq_sub_of_add_eq ha,eq_sub_of_add_eq hb,hxy]

end Papers.arxiv_2612_50207
