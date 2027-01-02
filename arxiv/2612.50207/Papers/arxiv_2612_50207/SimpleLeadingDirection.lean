/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PencilResidual
import Mathlib.Tactic

/-! # Eigenvectors at a simple leading root of a definite pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

/-- Every nonzero eigenvector at a simple leading root is a nonzero scalar multiple
of the chosen leading basis vector, regardless of its normalization. -/
theorem OrderedPencilBasis.exists_nonzero_smul_leading_of_eigen {d : Type*} [Fintype d]
    {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B) (dim : 2 ≤ Fintype.card d)
    (hg : F.root ((1 : Fin 2).castLE dim) < F.root ((0 : Fin 2).castLE dim))
    (v : d → ℝ) (hv : v ≠ 0)
    (he : C *ᵥ v = F.root ((0 : Fin 2).castLE dim) • (B *ᵥ v)) :
    ∃ a : ℝ, a ≠ 0 ∧ v = a • F.basis ((0 : Fin 2).castLE dim) := by
  classical
  let k := (0 : Fin 2).castLE dim
  let k₂ := (1 : Fin 2).castLE dim
  let g := F.root k - F.root k₂
  have hsep (j) (hj : j ≠ k) : g ≤ |F.root j - F.root k| := by
    have hj' : k₂ ≤ j := by
      change 1 ≤ j.val
      by_contra! h
      exact hj (Fin.ext (by change j.val = 0; omega))
    rw [abs_sub_comm]
    exact (sub_le_sub_left (F.decreasing hj') _).trans (le_abs_self _)
  have hres : pencilResidual C B (F.root k) v = 0 := by
    simp only [k, pencilResidual, sub_mulVec, smul_mulVec, he, sub_self]
  let a := F.basis.repr v k
  have heq : v = a • F.basis k := by
    apply sub_eq_zero.mp
    by_contra hne
    have hpos := F.metric_pos.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    have hbound := F.off_direction_energy_le_residual k v (F.root k) g (sub_pos.mpr hg) hsep
    dsimp only at hbound
    exact hpos.not_ge (hbound.trans (by rw [hres]; simp))
  exact ⟨a, fun h ↦ hv (by simpa only [h, zero_smul] using heq), heq⟩

end Papers.arxiv_2612_50207
