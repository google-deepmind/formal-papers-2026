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
public import Papers.arxiv_2610_02983.Geometry.CartesianClippedBoundary

/-! Local patch faces on the boundary of the physical stretched-grid domain. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid (d + 1))

/-- The faces of the clipped patch that lie on a physical boundary hyperplane. -/
@[expose] def patchPhysicalFaces (b : ∀ j, Fin (G.count j)) : Finset (Fin (d + 1) × Bool) := by
  classical
  exact Finset.univ.filter fun f ↦ if f.2 then
    G.patchUpper b f.1 = G.coord f.1 (G.count f.1) else G.patchLower b f.1 = G.coord f.1 0

theorem patchPhysicalFaces_frontier (b : ∀ j, Fin (G.count j)) (f : Fin (d + 1) × Bool)
    (hf : f ∈ G.patchPhysicalFaces b) :
    coordinateClosedFace f.1 (G.patchLower b) (G.patchUpper b) f.2 ⊆ frontier G.domain := by
  intro x hx
  have hgt (j : Fin (d + 1)) : G.coord j 0 < G.coord j (G.count j) := by
    obtain ⟨hl, _, _, hu⟩ := G.patch_endpoint_bounds b j
    exact hl.trans_lt ((G.patch_pos b j).trans_le hu)
  have hc : x ∈ closure G.domain := by
    rw [domain, closure_openCoordinateBox _ _ hgt]
    exact G.closedPatch_subset_closedDomain b hx.1
  refine ⟨hc, ?_⟩
  have hopen : IsOpen G.domain := openCoordinateBox_isOpen _ _
  rw [hopen.interior_eq]
  intro hmem
  have hb := (Finset.mem_filter.mp hf).2
  have he := hx.2
  rcases f with ⟨j, s⟩
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hb he
  · exact (ne_of_gt (hmem j).1) (he.trans hb)
  · exact (ne_of_lt (hmem j).2) (he.trans hb)

/-- Each point of the closed patch outside the open domain belongs to a touched physical face. -/
theorem closedPatch_boundary_face (b : ∀ j, Fin (G.count j)) {x : SpatialCoordinates (d + 1)}
    (hp : x ∈ closedCoordinateBox (G.patchLower b) (G.patchUpper b)) (hn : x ∉ G.domain) :
    ∃ f ∈ G.patchPhysicalFaces b,
      x ∈ coordinateClosedFace f.1 (G.patchLower b) (G.patchUpper b) f.2 := by
  classical
  have hS := G.closedPatch_subset_closedDomain b hp
  change ¬ ∀ j, G.coord j 0 < x j ∧ x j < G.coord j (G.count j) at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  obtain ⟨hL, _, _, hU⟩ := G.patch_endpoint_bounds b j
  by_cases hl : G.coord j 0 < x j
  · have he : x j = G.coord j (G.count j) := le_antisymm (hS j).2 (hj hl)
    have hb : G.patchUpper b j = G.coord j (G.count j) := le_antisymm hU (he ▸ (hp j).2)
    refine ⟨(j, true), ?_, hp, ?_⟩
    · simpa only [patchPhysicalFaces, Finset.mem_filter, Finset.mem_univ, true_and,
        ite_true] using hb
    · simpa only [mem_ofPred_eq, ite_true, hb] using he
  · have he : x j = G.coord j 0 := le_antisymm (le_of_not_gt hl) (hS j).1
    have hb : G.patchLower b j = G.coord j 0 := le_antisymm (he ▸ (hp j).1) hL
    refine ⟨(j, false), ?_, hp, ?_⟩
    · simpa only [patchPhysicalFaces, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.false_eq_true, ite_false] using hb
    · simpa only [mem_ofPred_eq, Bool.false_eq_true, ite_false, hb] using he

/-- An affine approximant vanishing on all touched faces vanishes at every physical boundary
point of the central closed simplex, including boundary vertices. -/
theorem patch_zero_on_boundary_cell (i : CartesianCellIndex G.count)
    (p : SpatialCoordinates (d + 1) → ℝ)
    (hp : ∀ f ∈ G.patchPhysicalFaces i.1, ∀ x ∈
      coordinateClosedFace f.1 (G.patchLower i.1) (G.patchUpper i.1) f.2, p x = 0)
    {x : SpatialCoordinates (d + 1)} (hx : x ∈ G.partition.cell i)
    (hn : x ∉ G.domain) : p x = 0 := by
  obtain ⟨f, hf, hy⟩ := G.closedPatch_boundary_face i.1 (G.cell_subset_closedPatch i hx) hn
  exact hp f hf x hy

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
