module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Geometry.StretchedClippedPatch
public import Papers.arxiv_2610_02983.Spatial.FinitePatchAssembly

/-! The clipped physical patches have at most three candidate base cells on each axis. -/

public noncomputable section

open MeasureTheory Set Finset

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

private theorem patch_axis_window {b : ∀ j, Fin (G.count j)} {i : CartesianCellIndex G.count}
    {x : SpatialCoordinates d} (hx : x ∈ G.clippedPatch b) (hi : x ∈ G.partition.cell i)
    (j : Fin d) :
    (b j).val ≤ (i.1 j).val + 1 ∧ (i.1 j).val ≤ (b j).val + 1 := by
  have hcoord := G.cell_coordinate_bounds i hi j
  obtain ⟨hlo, hc, hu, _⟩ := G.patch_index_bounds b j
  have hb := (b j).isLt
  have hbase := (i.1 j).isLt
  have hleft : G.patchLowerIndex b j < (i.1 j).val + 1 := by
    by_contra! hn
    have contra := G.coord_le_of_nat (j := j) hn (by omega)
    have smaller : G.patchLower b j < G.coord j (G.cellIndex i.1 j + 1) :=
      (hx j).1.trans_le hcoord.2
    exact smaller.not_ge (by simpa [cellIndex, patchLower] using contra)
  have hright : (i.1 j).val < G.patchUpperIndex b j := by
    by_contra! hn
    exact (hcoord.1.trans_lt (hx j).2).not_ge (G.coord_le_of_nat (j := j) hn hbase.le)
  unfold patchUpperIndex at hright
  unfold patchLowerIndex at hleft
  omega

/-- Pointwise overlap of patches indexed by the actual finite simplices, including permutation
labels. The bound is uniform in the axis counts and in all physical widths. -/
theorem clippedPatch_multiplicity (x : SpatialCoordinates d) :
    finiteCoverMultiplicity (fun i : CartesianCellIndex G.count ↦ G.clippedPatch i.1) x ≤
      3 ^ d * d.factorial := by
  classical
  by_cases hx : x ∈ G.domain
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (G.cells_cover hx)
    let k := G.cellIndex i.1
    let window := Fintype.piFinset fun j ↦ Finset.Icc (k j - 1) (k j + 1)
    have hcard := Finset.card_le_card_of_injOn (cartesianCellLatticeIndex G.count)
      (s := Finset.univ.filter (fun n : CartesianCellIndex G.count ↦ x ∈ G.clippedPatch n.1))
      (t := window ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (by
        intro l hl
        apply Finset.mem_product.mpr
        refine ⟨Fintype.mem_piFinset.mpr (fun j ↦ ?_), Finset.mem_univ _⟩
        obtain ⟨h1,h2⟩ := G.patch_axis_window (Finset.mem_filter.mp hl).2 hi j
        apply Finset.mem_Icc.mpr
        change (i.1 j).val - (1 : ℤ) ≤ ((l.1 j).val : ℤ) ∧
          ((l.1 j).val : ℤ) ≤ (i.1 j).val + 1
        omega)
      (fun _ _ _ _ he ↦ cartesianCellLatticeIndex_injective G.count he)
    have hw : window.card = 3 ^ d := by simpa [window] using cartesianPatch_window_card 1 k
    simpa only [finiteCoverMultiplicity, Finset.card_product, hw, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin] using hcard
  · have hempty : (Finset.univ.filter (fun n : CartesianCellIndex G.count ↦
        x ∈ G.clippedPatch n.1)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun i _ h ↦ hx (G.clippedPatch_subset_domain i.1 h)
    simp only [finiteCoverMultiplicity, hempty, Finset.card_empty, Nat.zero_le]

/-- Square-summing the restricted physical L² norms costs at most the clipping multiplicity. -/
theorem clippedPatch_l2_overlap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Lp E 2 (volume.restrict G.domain)) :
    ∑ i : CartesianCellIndex G.count, ‖subdomainLp (G.clippedPatch_subset_domain i.1) u‖ ^ 2 ≤
      (3 ^ d * d.factorial : ℕ) * ‖u‖ ^ 2 := by
  apply subdomainLp_sq_finite_overlap (fun i : CartesianCellIndex G.count ↦ G.clippedPatch i.1)
    (fun i ↦ (G.clippedPatch_isOpen i.1).measurableSet)
    (fun i ↦ G.clippedPatch_subset_domain i.1)
  exact Filter.Eventually.of_forall fun x ↦ by exact_mod_cast G.clippedPatch_multiplicity x

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
