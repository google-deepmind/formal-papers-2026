/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PencilResidual
import Mathlib.Tactic

/-! # Identifying the largest generalized eigenvalue of a definite pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {d : Type*} [Fintype d] {C B : Matrix d d ℝ}

/-- A positive semidefinite upper bound on the pencil bounds each generalized eigenvalue. -/
theorem pencil_eigenvalue_le_of_posSemidef {t r : ℝ} (hB : B.PosDef)
    (hupper : (t • B - C).PosSemidef) {w : d → ℝ} (hw : w ≠ 0)
    (he : C *ᵥ w = r • (B *ᵥ w)) : r ≤ t := by
  have h := hupper.dotProduct_mulVec_nonneg w
  have hp := hB.dotProduct_mulVec_pos hw
  simp only [star_trivial, sub_mulVec, smul_mulVec, he, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h
  exact (mul_le_mul_iff_left₀ (show 0 < w ⬝ᵥ (B *ᵥ w) by simpa only [star_trivial] using hp)).mp
    (sub_nonneg.mp h)

/-- A positive semidefinite bound on a definite pencil and a vector attaining the
bound identify the largest of all its signed generalized eigenvalues. -/
theorem isGreatest_pencil_eigenvalue_of_posSemidef
    {t : ℝ}
    (hB : B.PosDef) (hupper : (t • B - C).PosSemidef)
    {w : d → ℝ} (hw : w ≠ 0) (he : C *ᵥ w = t • (B *ᵥ w)) :
    IsGreatest {r : ℝ | ∃ v : d → ℝ, v ≠ 0 ∧ C *ᵥ v = r • (B *ᵥ v)} t := by
  refine ⟨⟨w, hw, he⟩, ?_⟩
  rintro r ⟨v, hv, hev⟩
  exact pencil_eigenvalue_le_of_posSemidef hB hupper hv hev

/-- An attained upper bound is the first ordered root, also when this root is repeated. -/
theorem OrderedPencilBasis.leading_root_eq_of_posSemidef (F : OrderedPencilBasis C B)
    (dim : 0 < Fintype.card d) {t : ℝ} (hupper : (t • B - C).PosSemidef)
    {w : d → ℝ} (hw : w ≠ 0) (he : C *ᵥ w = t • (B *ᵥ w)) :
    F.root ⟨0, dim⟩ = t := by
  classical
  apply le_antisymm (pencil_eigenvalue_le_of_posSemidef F.metric_pos hupper
    (F.basis.ne_zero ⟨0, dim⟩) (F.eigen ⟨0, dim⟩))
  have hc : ∃ j, F.basis.repr w j ≠ 0 := by
    by_contra! h
    apply hw
    apply F.basis.repr.injective
    ext j
    simpa using h j
  obtain ⟨j, hj⟩ := hc
  have hzero : pencilResidual C B t w = 0 := by
    rw [pencilResidual, sub_mulVec, smul_mulVec, he, sub_self]
  have hsum := F.residual_energy_eq t w
  simp only [hzero, dotProduct_zero, mulVec_zero] at hsum
  have hle := Finset.single_le_sum (f := fun k ↦ ((F.root k - t) * F.basis.repr w k)^2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hz := le_antisymm (hle.trans_eq hsum.symm) (sq_nonneg _)
  have hr : F.root j = t := by simpa [sq, mul_eq_zero, hj, sub_eq_zero] using hz
  exact hr ▸ F.decreasing (show (⟨0, dim⟩ : Fin (Fintype.card d)) ≤ j from Nat.zero_le _)

end Papers.arxiv_2612_50207
