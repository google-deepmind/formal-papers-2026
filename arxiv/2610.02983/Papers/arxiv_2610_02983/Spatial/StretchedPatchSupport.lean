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
public import Papers.arxiv_2610_02983.Spatial.StretchedNodalMass

/-! A clipped patch contains each simplex incident to a vertex of its central physical cell. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- The interior of each neighboring simplex lies in the open central patch. -/
theorem clippedPatch_neighbor_interior (b : ∀ j, Fin (G.count j)) (l : CartesianCellIndex G.count)
    (hneigh : ∀ j, (b j).val ≤ (l.1 j).val + 1 ∧ (l.1 j).val ≤ (b j).val + 1) :
    interior (G.partition.cell l) ⊆ G.clippedPatch b := by
  intro x hx j
  have hb := (b j).isLt
  have hl := (l.1 j).isLt
  have hn := hneigh j
  have hlo : G.patchLowerIndex b j ≤ (l.1 j).val := by unfold patchLowerIndex; omega
  have hup : (l.1 j).val + 1 ≤ G.patchUpperIndex b j := by unfold patchUpperIndex; omega
  have hu := (G.patch_index_bounds b j).2.2.1
  have h := cartesianKuhnSimplex_interior_box (fun j ↦ G.coord j (G.cellIndex l.1 j))
    (fun j ↦ G.width j (G.cellIndex l.1 j)) (G.width_cell_pos l.1) 0 l.2.symm hx j
  have hi : G.coord j (G.cellIndex l.1 j) < x j ∧ x j < G.coord j (G.cellIndex l.1 j + 1) := by
    simpa [width] using h
  refine ⟨(G.coord_le_of_nat hlo hl.le).trans_lt hi.1, hi.2.trans_le ?_⟩
  simpa only [Nat.cast_succ, patchUpper, cellIndex] using G.coord_le_of_nat hup hu

/-- The physical measure of each nearby simplex is dominated by volume on the central patch. -/
theorem clippedPatch_neighbor_measure (b : ∀ j, Fin (G.count j)) (l : CartesianCellIndex G.count)
    (hneigh : ∀ j, (b j).val ≤ (l.1 j).val + 1 ∧ (l.1 j).val ≤ (b j).val + 1) :
    volume.restrict (G.partition.cell l) ≤ volume.restrict (G.clippedPatch b) := by
  change volume.restrict (simplicialCell (G.cell l.1 l.2).points) ≤ _
  rw [Measure.restrict_congr_set (simplexCell_ae_interior (G.cell l.1 l.2))]
  apply Measure.restrict_mono _ le_rfl
  exact G.clippedPatch_neighbor_interior b l hneigh

theorem clippedPatch_cell_measure (l : CartesianCellIndex G.count) :
    volume.restrict (G.partition.cell l) ≤ volume.restrict (G.clippedPatch l.1) :=
  G.clippedPatch_neighbor_measure l.1 l (fun _ ↦ ⟨by omega, by omega⟩)

private theorem star_neighbor (i : CartesianCellIndex G.count)
    (n : CartesianInteriorIndex G.count) (k : Fin (d + 1))
    (hk : cartesianInteriorLatticeIndex G.count n = kuhnVertexIndex (G.cellIndex i.1) i.2.symm k)
    (p : Equiv.Perm (Fin d)) (t : Fin (d + 1)) :
    ∀ j, (i.1 j).val ≤ (G.starOrigin n p t j).val + 1 ∧
      (G.starOrigin n p t j).val ≤ (i.1 j).val + 1 := by
  have central := (G.starOrigin_iff n i.2 k i.1).mp hk
  intro j
  have hj := congrArg (fun b : ∀ j, Fin (G.count j) ↦ (b j).val) central
  change (i.1 j).val = (n j).val + (if (i.2 j).val < k.val then 0 else 1) at hj
  change (i.1 j).val ≤ (n j).val + (if (p j).val < t.val then 0 else 1) + 1 ∧
    (n j).val + (if (p j).val < t.val then 0 else 1) ≤ (i.1 j).val + 1
  split_ifs at hj ⊢ <;> omega

/-- All physical simplices in the star of an interior vertex of the central cell can be
integrated over its clipped patch. -/
theorem clippedPatch_star_measure (i : CartesianCellIndex G.count)
    (n : CartesianInteriorIndex G.count) (k : Fin (d + 1))
    (hk : cartesianInteriorLatticeIndex G.count n = kuhnVertexIndex (G.cellIndex i.1) i.2.symm k)
    (p : Equiv.Perm (Fin d)) (t : Fin (d + 1)) :
    volume.restrict (G.partition.cell (G.starOrigin n p t, p)) ≤
      volume.restrict (G.clippedPatch i.1) := by
  exact G.clippedPatch_neighbor_measure i.1 _ (G.star_neighbor i n k hk p t)

/-- A physical interior nodal hat at a vertex of the central cell vanishes almost everywhere
outside its clipped physical patch. -/
theorem clippedPatch_hat_zero_off (i : CartesianCellIndex G.count)
    (n : CartesianInteriorIndex G.count)
    (k : Fin (d + 1))
    (hk : cartesianInteriorLatticeIndex G.count n = kuhnVertexIndex (G.cellIndex i.1) i.2.symm k) :
    ∀ᵐ x ∂volume.restrict G.domain, x ∉ G.clippedPatch i.1 →
      G.reconstruction (fun j ↦ if n = j then 1 else 0) x = 0 := by
  classical
  let f : CartesianInteriorIndex G.count → ℝ := fun j ↦ if n = j then 1 else 0
  have hS : MeasurableSet G.domain := (openCoordinateBox_isOpen _ _).measurableSet
  have he := G.partition.nodalLp_ae hS G.partition_faceMatching (G.pointValues f)
  filter_upwards [he, G.partition.ae_mem_cell_interior hS] with x hx hcell
  intro hoff
  obtain ⟨l, hl⟩ := hcell
  have hval (t : Fin (d+1)) : G.cellValues f l.1 l.2 t = 0 := by
    have hn : cartesianInteriorLatticeIndex G.count n ≠
        kuhnVertexIndex (G.cellIndex l.1) l.2.symm t := by
      intro h
      have hstar := (G.starOrigin_iff n l.2 t l.1).mp h
      have near := G.star_neighbor i n k hk l.2 t
      rw [← hstar] at near
      exact hoff (G.clippedPatch_neighbor_interior i.1 l near hl)
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : n = j
    · subst j
      simp [hn]
    · simp [f, hj]
  change G.reconstruction f x = _ at hx ⊢
  rw [hx, G.partition.nodalFunction_on_cell G.partition_faceMatching (G.pointValues f) l
    (interior_subset hl)]
  change simplexNodalInterpolant (G.cell l.1 l.2)
    (fun t ↦ G.pointValues f ((G.cell l.1 l.2).points t)) x = 0
  simp only [simplexNodalInterpolant_apply, G.pointValues_at_vertex, hval, zero_mul,
    Finset.sum_const_zero]

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
