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

public import Papers.arxiv_2610_02983.Spatial.SimplicialDiameter

/-! Actual shared-vertex neighbors and their spatial diameter bound. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)

/-- Two partition simplices are vertex neighbors if they have a vertex in common. -/
@[expose]
def VertexNeighbors (i j : ι) : Prop :=
  ∃ k l : Fin (d+1), (M.simplex i).points k = (M.simplex j).points l

theorem VertexNeighbors.symm {i j : ι} (h : M.VertexNeighbors i j) : M.VertexNeighbors j i := by
  obtain ⟨k,l,hkl⟩ := h
  exact ⟨l,k,hkl.symm⟩

theorem vertexNeighbors_dist_le {i j : ι} (h : M.VertexNeighbors i j)
    {x y : SpatialCoordinates d} (hx : x ∈ M.cell i) (hy : y ∈ M.cell j) :
    dist x y ≤ M.cellDiameter i+M.cellDiameter j := by
  obtain ⟨k,l,hkl⟩ := h
  have hi : (M.simplex i).points k ∈ M.cell i := subset_convexHull ℝ _ (Set.mem_range_self k)
  have hj : (M.simplex i).points k ∈ M.cell j := by
    rw [hkl]
    exact subset_convexHull ℝ _ (Set.mem_range_self l)
  exact (dist_triangle x ((M.simplex i).points k) y).trans
    (add_le_add (M.dist_le_cellDiameter i hx hi) (M.dist_le_cellDiameter j hj hy))

variable [Fintype ι]

theorem vertexNeighbors_dist_le_max {i j : ι} (h : M.VertexNeighbors i j)
    {x y : SpatialCoordinates d} (hx : x ∈ M.cell i) (hy : y ∈ M.cell j) :
    dist x y ≤ 2*M.maxDiameter := by
  have hh := M.vertexNeighbors_dist_le h hx hy
  linarith [M.cellDiameter_le_max i,M.cellDiameter_le_max j]

end Papers.arxiv_2610_02983.SimplicialPartition
