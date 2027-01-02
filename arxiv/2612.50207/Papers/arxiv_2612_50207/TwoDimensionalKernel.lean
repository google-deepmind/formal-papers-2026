/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! # A singular symmetric two-dimensional matrix with positive trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Module Submodule

/-- For a real symmetric matrix of size two, a positive trace and a nonzero null
vector determine the sign and rank of the matrix and identify its full kernel. -/
theorem two_rankOne_of_kernel_trace (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hM : M.IsHermitian) (ht : 0 < M.trace) (hv : v ≠ 0) (hk : M *ᵥ v = 0) :
    M.PosSemidef ∧ M.rank = 1 ∧ LinearMap.ker M.mulVecLin = Submodule.span ℝ {v} := by
  classical
  have hd : M.det = 0 := by
    by_contra h
    apply hv
    have h' := congrArg (fun z ↦ M⁻¹ *ᵥ z) hk
    simpa only [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h),
      one_mulVec, mulVec_zero] using h'
  have hs := hM.trace_eq_sum_eigenvalues
  have hp := hM.det_eq_prod_eigenvalues
  change M.trace = ∑ i, hM.eigenvalues i at hs
  change M.det = ∏ i, hM.eigenvalues i at hp
  rw [Fin.sum_univ_two] at hs
  rw [hd, Fin.prod_univ_two] at hp
  have hpos : M.PosSemidef := by
    apply hM.posSemidef_iff_eigenvalues_nonneg.mpr
    have he : 0 ≤ hM.eigenvalues 0 ∧ 0 ≤ hM.eigenvalues 1 := by
      rcases mul_eq_zero.mp hp.symm with h | h <;> constructor <;> linarith only [hs, ht, h]
    intro i
    fin_cases i
    · exact he.1
    · exact he.2
  have hspan : Submodule.span ℝ {v} ≤ LinearMap.ker M.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hk)
  have hdim : finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv
  have hdimker := Submodule.finrank_mono hspan
  rw [hdim] at hdimker
  have hsum := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hsum
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  have hr : M.rank ≠ 0 := by
    intro hr
    have htop : LinearMap.ker M.mulVecLin = ⊤ := by
      apply Submodule.eq_of_le_of_finrank_eq le_top
      rw [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hzero : M = 0 := by
      ext i j
      have hj : Pi.single j (1 : ℝ) ∈ LinearMap.ker M.mulVecLin := htop ▸ mem_top
      change M *ᵥ Pi.single j 1 = 0 at hj
      simpa only [mulVec_single_one, col_apply, Pi.zero_apply, Matrix.zero_apply] using congrFun hj i
    simp [hzero] at ht
  refine ⟨hpos, by omega, (Submodule.eq_of_le_of_finrank_eq hspan ?_).symm⟩
  omega

end Papers.arxiv_2612_50207
