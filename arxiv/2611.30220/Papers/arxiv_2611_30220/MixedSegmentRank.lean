/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedConcavity
public import Papers.arxiv_2611_30220.ModulusPlateau

/-! # Rank of an interior mixture of distinct marginal states -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ConditionalContinuity

open Matrix ClassicalCurve Representations Pinching Measurement Set
open scoped MatrixOrder ComplexOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- Strong concavity makes the subentropy of an interior mixture of two distinct
normalized marginals positive. A rank-one state would have zero subentropy. -/
theorem segment_rank_gt_one_of_ne (M N : Matrix D D ℂ) (hm : M.PosSemidef) (hn : N.PosSemidef)
    (htm : M.trace = 1) (htn : N.trace = 1) (hne : M ≠ N) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    1 < ((1-s) • M + s • N).rank := by
  classical
  let C := (1-s) • M + s • N
  have hs₀ := hs.1
  have hs₁ : 0 < 1-s := sub_pos.mpr hs.2
  have hC : C.PosSemidef := (hm.smul hs₁.le).add (hn.smul hs₀.le)
  have htC : C.trace = 1 := by simp [C, trace_add, trace_smul, htm, htn, Complex.real_smul]
  have hsQ := Ancilla.matrixSubentropy_strictConcave.2
    (show M.PosSemidef ∧ M.trace = 1 from ⟨hm, htm⟩)
    (show N.PosSemidef ∧ N.trace = 1 from ⟨hn, htn⟩) hne hs₁ hs₀ (by ring)
  have nonneg (Z : Matrix D D ℂ) (h : Z.PosSemidef) (ht : Z.trace = 1) :
      0 ≤ matrixSubentropy Z := by
    rw [subentropy_of_spectrum h.isHermitian]
    exact (classical_zero _ (spectral_mem_simplexWeights h ht)).1
  have hpos : 0 < matrixSubentropy C :=
    (add_nonneg (mul_nonneg hs₁.le (nonneg M hm htm))
      (mul_nonneg hs₀.le (nonneg N hn htn))).trans_lt hsQ
  have hnotone : C.rank ≠ 1 := by
    intro hRank
    have hzero := (classical_zero _ (spectral_mem_simplexWeights hC htC)).2.mpr
      ((DeterminantComparison.rank_one_iff_point_spectrum hC htC).mp hRank)
    exact hpos.ne' ((subentropy_of_spectrum hC.isHermitian).trans hzero)
  have hp : 0 < C.rank := by
    rw [hC.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
    by_contra! he
    have hz : hC.isHermitian.eigenvalues = 0 := funext fun i ↦ by
      by_contra hi
      exact he.false ⟨i, hi⟩
    have hz' := hC.isHermitian.eigenvalues_eq_zero_iff.mp hz
    simp [hz'] at htC
  change 1 < C.rank
  omega

end Papers.arxiv_2611_30220.ConditionalContinuity
