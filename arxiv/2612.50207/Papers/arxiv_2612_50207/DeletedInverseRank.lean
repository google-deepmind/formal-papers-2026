/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedTraceInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Finite-rank comparison of the projected inverse traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℝ

private theorem rank_le_sum_of_range (T A B : Mat)
    (h : ∀ x, T *ᵥ x ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :
    T.rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  apply (Submodule.finrank_mono (show LinearMap.range T.mulVecLin ≤
    LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin from
    fun _ ⟨x, hx⟩ ↦ hx ▸ h x)).trans
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- A difference of two updates has rank at most the sum of their ranks. -/
theorem deletedInverse_rank_sub_le (A B : Mat) : (A-B).rank ≤ A.rank + B.rank := by
  apply rank_le_sum_of_range
  intro x
  rw [sub_mulVec]
  apply Submodule.sub_mem
  · exact (show LinearMap.range A.mulVecLin ≤ _ from le_sup_left) ⟨x,rfl⟩
  · exact (show LinearMap.range B.mulVecLin ≤ _ from le_sup_right) ⟨x,rfl⟩

private theorem rank_add_le (A B : Mat) : (A+B).rank ≤ A.rank + B.rank := by
  apply rank_le_sum_of_range
  intro x
  rw [add_mulVec]
  apply Submodule.add_mem
  · exact (show LinearMap.range A.mulVecLin ≤ _ from le_sup_left) ⟨x,rfl⟩
  · exact (show LinearMap.range B.mulVecLin ≤ _ from le_sup_right) ⟨x,rfl⟩

variable [DecidableEq ι]

private theorem hermitian_abs_trace_le {T : Mat} (hT : T.IsHermitian) :
    |T.trace| ≤ (T.rank : ℝ) * ‖T‖ := by
  classical
  let s := Finset.univ.filter (fun i ↦ hT.eigenvalues i ≠ 0)
  have hcard : s.card = T.rank := by
    rw [hT.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have he (i : ι) : |hT.eigenvalues i| ≤ ‖T‖ := by
    let : Nonempty ι := ⟨i⟩
    apply (show ‖hT.eigenvalues i‖ ≤ ‖T‖ from spectrum.norm_le_norm_of_mem ?_)
    rw [hT.spectrum_real_eq_range_eigenvalues]
    exact ⟨i,rfl⟩
  have ht : T.trace = ∑ i ∈ s, hT.eigenvalues i := by
    rw [hT.trace_eq_sum_eigenvalues]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hs
    exact not_not.mp (fun hne ↦ hs (Finset.mem_filter.mpr ⟨hi,hne⟩))
  rw [ht]
  calc
    _ ≤ ∑ i ∈ s, |hT.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, ‖T‖ := Finset.sum_le_sum fun i _ ↦ he i
    _ = _ := by simp [hcard]

/-- Testing a low rank real matrix by its trace costs a rank factor
independent of the ambient dimension. Symmetrization suffices here. -/
theorem deletedInverse_abs_trace_le (T : Mat) :
    |T.trace| ≤ 2 * (T.rank : ℝ) * ‖T‖ := by
  have hherm : (T + Tᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
      add_comm]
  have htr := hermitian_abs_trace_le hherm
  have hr : ((T + Tᵀ).rank : ℝ) ≤ (T.rank : ℝ) + (T.rank : ℝ) := by
    exact_mod_cast (rank_add_le T Tᵀ).trans_eq (by rw [rank_transpose])
  have ht : ‖Tᵀ‖ = ‖T‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact norm_star T
  have hn := (norm_add_le T Tᵀ).trans_eq (by rw [ht])
  have h := htr.trans (mul_le_mul hr hn (norm_nonneg _) (by positivity))
  rw [trace_add, trace_transpose, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

/-- If D inverts B off a subspace of dimension a and K−B has rank r,
then the defect of using D with K has rank at most a+r. -/
theorem deletedInverse_defect_rank_le (K B D : Mat) (a r : ℕ)
    (hB : (1 - B*D).rank ≤ a) (hKB : (K-B).rank ≤ r) :
    (1 - K*D).rank ≤ a+r := by
  rw [show 1 - K*D = (1-B*D) - (K-B)*D by noncomm_ring]
  exact (deletedInverse_rank_sub_le _ _).trans
    (Nat.add_le_add hB ((rank_mul_le_left _ _).trans hKB))

/-- Compare any reduced inverse with a bulk inverse by tracing their
difference against a contraction. Only the ranks of the defects enter. -/
theorem deletedInverse_trace_sub_le (P G K D : Mat) (w : ι → ℝ) (b : ℕ)
    (hGK : G*K = 1 - unitVectorProjector w) (hdef : (1 - K*D).rank ≤ b)
    (hP : ‖P‖ ≤ 1) :
    |(P*G).trace - (P*D).trace| ≤ (2 * ((b+1 : ℕ) : ℝ)) * (‖G‖ + ‖D‖) := by
  have he : G-D = G*(1-K*D) - (1-G*K)*D := by noncomm_ring
  have hsingle : (1-G*K).rank ≤ 1 := by
    rw [hGK, sub_sub_cancel]
    exact rank_vecMulVec_le w w
  have hR : (G-D).rank ≤ b+1 := by
    rw [he]
    exact (deletedInverse_rank_sub_le _ _).trans
      (Nat.add_le_add ((rank_mul_le_right _ _).trans hdef) ((rank_mul_le_left _ _).trans hsingle))
  have hpr : ((P*(G-D)).rank : ℝ) ≤ ((b+1 : ℕ) : ℝ) := by
    exact_mod_cast (rank_mul_le_right _ _).trans hR
  have hnorm : ‖P*(G-D)‖ ≤ ‖G‖ + ‖D‖ := calc
    _ ≤ ‖P‖ * ‖G-D‖ := norm_mul_le _ _
    _ ≤ 1 * ‖G-D‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using norm_sub_le G D
  rw [← trace_sub, ← Matrix.mul_sub]
  exact (deletedInverse_abs_trace_le _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpr (by norm_num)) hnorm (norm_nonneg _)
      (by positivity))

end Papers.arxiv_2612_50207
