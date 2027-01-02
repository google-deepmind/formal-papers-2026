/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LeastEigenvalueGap
public import Papers.arxiv_2612_50207.RidgeMatrixBounds
import Mathlib.Tactic

/-! # The zero eigenvalue of the limiting signal block in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder

/-- A positive semidefinite two-dimensional matrix of rank one has eigenvalues
equal to its trace and zero, in decreasing order. -/
theorem rankOne_two_eigenvalues (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.PosSemidef) (hrank : M.rank = 1) :
    0 < M.trace ∧ hM.isHermitian.eigenvalues₀ 0 = M.trace ∧ hM.isHermitian.eigenvalues₀ 1 = 0 := by
  classical
  have hne : M ≠ 0 := by rintro rfl; simp at hrank
  have ht : 0 < M.trace :=
    lt_of_le_of_ne hM.trace_nonneg fun h ↦ hne (hM.trace_eq_zero_iff.mp h.symm)
  have hd : M.det = 0 := by
    by_contra hd
    have h := Matrix.rank_of_det_ne_zero hd
    simp [hrank] at h
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have he (i : Fin (Fintype.card (Fin 2))) :
      hM.isHermitian.eigenvalues (e i) = hM.isHermitian.eigenvalues₀ i := by
    change hM.isHermitian.eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  have hs := hM.isHermitian.trace_eq_sum_eigenvalues
  have hp := hM.isHermitian.det_eq_prod_eigenvalues
  change M.trace = ∑ i, hM.isHermitian.eigenvalues i at hs
  change M.det = ∏ i, hM.isHermitian.eigenvalues i at hp
  rw [← e.sum_comp] at hs
  rw [← e.prod_comp, hd] at hp
  let f := hM.isHermitian.eigenvalues₀
  have hs' : M.trace = f 0 + f 1 :=
    hs.trans ((Finset.sum_congr rfl fun i _ ↦ he i).trans
      (Fin.sum_univ_two (fun i : Fin 2 ↦ f i)))
  have hp' : 0 = f 0 * f 1 :=
    hp.trans ((Finset.prod_congr rfl fun i _ ↦ he i).trans
      (Fin.prod_univ_two (fun i : Fin 2 ↦ f i)))
  have ho : f 1 ≤ f 0 := hM.isHermitian.eigenvalues₀_antitone (by decide)
  change 0 < M.trace ∧ f 0 = M.trace ∧ f 1 = 0
  rcases mul_eq_zero.mp hp'.symm with h | h <;> exact ⟨ht, by linarith, by linarith⟩

/-- The direct sum of the limiting signal matrix and the positive bulk has a
null vector. Its quadratic form on the orthogonal complement of that vector
is bounded below by the smaller of the bulk lower bound and the signal trace. -/
theorem rankOne_block_kernel_gap {j : Type*} [Fintype j] [DecidableEq j]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix j j ℝ) (b : ℝ)
    (hM : M.PosSemidef) (hrank : M.rank = 1) (hb : 0 < b) (hB : b • 1 ≤ B) :
    let D := fromBlocks M 0 0 B
    0 < M.trace ∧ D.PosSemidef ∧ ∃ u : Fin 2 ⊕ j → ℝ, u ≠ 0 ∧ D *ᵥ u = 0 ∧
      ∀ z : Fin 2 ⊕ j → ℝ, u ⬝ᵥ z = 0 → min b M.trace * (z ⬝ᵥ z) ≤ z ⬝ᵥ (D *ᵥ z) := by
  intro D
  obtain ⟨ht, hmax, hmin⟩ := rankOne_two_eigenvalues M hM hrank
  obtain ⟨v, hv, hz, hform⟩ :=
    exists_least_eigenvector_gap M hM.isHermitian (by decide) 0 M.trace hmin
      (by simpa using hmax.ge)
  simp only [zero_smul, sub_zero] at hz hform
  have hB' : B.PosSemidef := ((PosSemidef.one.smul hb.le).nonneg.trans hB).posSemidef
  have hD : D.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (hM.isHermitian.fromBlocks (by simp) hB'.isHermitian) fun z ↦ ?_
    rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
    simpa using add_nonneg (hM.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (hB'.dotProduct_mulVec_nonneg (z ∘ Sum.inr))
  let u : Fin 2 ⊕ j → ℝ := Sum.elim v 0
  refine ⟨ht, hD, u, fun heq ↦ hv (congrArg (fun f ↦ f ∘ Sum.inl) heq), ?_, ?_⟩
  · ext (i|i) <;> simp [D, u, fromBlocks_mulVec, hz, Function.comp_def]
    change (B *ᵥ (0 : j → ℝ)) i = 0
    simp
  intro z horth
  have hort : v ⬝ᵥ (z ∘ Sum.inl) = 0 := by
    rw [dotProduct_block] at horth
    simpa [u, Function.comp_def] using horth
  have hx := hform (z ∘ Sum.inl) hort
  have hy := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hy
  change min b M.trace * (z ⬝ᵥ z) ≤ z ⬝ᵥ (fromBlocks M 0 0 B *ᵥ z)
  rw [dotProduct_block z z, mul_add, fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (min_le_right b M.trace)
      (dotProduct_star_self_nonneg _)).trans hx
  · exact (mul_le_mul_of_nonneg_right (min_le_left b M.trace)
      (dotProduct_star_self_nonneg _)).trans hy

end Papers.arxiv_2612_50207
