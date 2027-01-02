/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BlockNormalization
import Mathlib.Tactic

/-! # Separate block distances under a common sign -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation:max "leftVec " v:arg => toLp 2 ((v) ∘ Sum.inl)
local notation:max "rightVec " v:arg => toLp 2 ((v) ∘ Sum.inr)

private theorem sum_block_norms_le (z : I → ℝ) :
    ‖leftVec z‖ + ‖rightVec z‖ ≤ Real.sqrt 2 * ‖toLp 2 z‖ := by
  have hsq : ‖toLp 2 z‖ ^ 2 = ‖leftVec z‖ ^ 2 + ‖rightVec z‖ ^ 2 := by
    simp only [← dot_self_eq_normSq]
    exact dotProduct_block _ _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq]
  nlinarith only [sq_nonneg (‖leftVec z‖ - ‖rightVec z‖)]

/-- The sum of the two normalized block errors is at most `√2 t` for the same
sign, when the concatenated normalized coefficient vectors are within `t` up to sign. -/
theorem normalizedBlocksWithin_sum_distances (v w : I → ℝ) {t : ℝ}
    (h : normalizedBlocksWithin v w t) :
    let a := normalize (leftVec v)
    let b := normalize (rightVec v)
    let x := normalize (leftVec w)
    let y := normalize (rightVec w)
    ‖a - x‖ + ‖b - y‖ ≤ Real.sqrt 2 * t ∨ ‖a + x‖ + ‖b + y‖ ≤ Real.sqrt 2 * t := by
  intro a b x y
  rcases min_le_iff.mp h.2.2 with hsub | hadd
  · left
    exact (sum_block_norms_le (normalizeBlocks v - normalizeBlocks w)).trans
      (mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _))
  · right
    exact (sum_block_norms_le (normalizeBlocks v + normalizeBlocks w)).trans
      (mul_le_mul_of_nonneg_left hadd (Real.sqrt_nonneg _))

end Papers.arxiv_2612_50207
