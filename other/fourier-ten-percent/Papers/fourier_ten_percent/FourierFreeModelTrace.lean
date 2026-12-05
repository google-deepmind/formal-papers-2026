/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModel
import Mathlib.Tactic.NormNum

/-! Matrix coefficients, adjoints, and vacuum expectations in the reduced-word
Hilbert space. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix Finset Monoid.CoprodI
open scoped InnerProductSpace ComplexConjugate

section Blocks
variable {I T W : Type*} [DecidableEq I] [Fintype I] (e : W ≃ I × T)

/-- The matrix coefficient between two point masses has the same tail at both ends. -/
theorem block_single [DecidableEq W] [DecidableEq T] (A : Matrix I I ℂ)
    (w u : W) (c : ℂ) :
    block e A (lp.single 2 u c) w =
      if (e w).2 = (e u).2 then A (e w).1 (e u).1 * c else 0 := by
  rw [block_apply]
  have coord (j : I) : e.symm (j,(e w).2) = u ↔ j = (e u).1 ∧ (e w).2 = (e u).2 := by
    rw [e.symm_apply_eq]
    exact Prod.ext_iff
  simp only [lp.single_apply, Pi.single_apply, coord]
  by_cases h : (e w).2 = (e u).2
  · simp [lp.single_apply, Pi.single_apply, coord, h, mul_ite]
  · simp [lp.single_apply, Pi.single_apply, coord, h]

/-- Every block representation respects conjugate transpose. -/
theorem block_adjoint (A : Matrix I I ℂ) :
    (block e A).adjoint = block e Aᴴ := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro u
  apply ContinuousLinearMap.ext
  intro c
  apply lp.ext
  funext w
  change (block e A).adjoint (lp.single 2 u c) w =
    block e Aᴴ (lp.single 2 u c) w
  have h := (block e A).adjoint_inner_right (lp.single 2 w (1 : ℂ)) (lp.single 2 u c)
  rw [lp.inner_single_left, lp.inner_single_right] at h
  simp only [RCLike.inner_apply, map_one, mul_one] at h
  rw [h, block_single, block_single]
  by_cases ht : (e w).2 = (e u).2
  · rw [ite_eq_left ht, ite_eq_left ht.symm]
    simp [Matrix.conjTranspose_apply, mul_comm]
  · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht)]
    simp
end Blocks

section Vacuum
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

omit [∀ s, Fintype (G s)] in
private theorem split_empty_first (s : S) :
    ((splitWord (G := G) s) Word.empty).1 = 1 := by
  change (Word.equivPair s (Word.empty : Word G)).head = 1
  rw [Word.equivPair_eq_of_fstIdx_ne (by simp [Word.fstIdx, Word.empty])]

/-- The empty-word vector recovers the distinguished matrix coefficient of a factor. -/
theorem vacuumMean_block (s : S) (A : Matrix (G s) (G s) ℂ) :
    vacuumMean (block (splitWord s) A) = A 1 1 := by
  classical
  simp [vacuumMean, vacuum, block_single, split_empty_first]

end Vacuum
end FourierFreeModel

end

end Papers.fourier_ten_percent
