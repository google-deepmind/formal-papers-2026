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

public import Papers.arxiv_2610_02983.Spatial.SimplicialPartition

/-! Actual cell diameters and their finite maximum, including the empty mesh. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)

/-- The metric diameter of the indexed simplex cell. -/
@[expose]
def cellDiameter (i : ι) : ℝ := Metric.diam (M.cell i)

theorem cellDiameter_nonneg (i : ι) : 0 ≤ M.cellDiameter i := Metric.diam_nonneg

theorem dist_le_cellDiameter (i : ι) {x y : SpatialCoordinates d}
    (hx : x ∈ M.cell i) (hy : y ∈ M.cell i) : dist x y ≤ M.cellDiameter i :=
  Metric.dist_le_diam_of_mem (simplicialCell_compact _).isBounded hx hy

variable [Fintype ι]

/-- The largest cell diameter of the finite simplicial partition. -/
@[expose]
def maxDiameter : ℝ :=
    (Finset.univ.sup (fun i => (⟨M.cellDiameter i,M.cellDiameter_nonneg i⟩ : NNReal)) : NNReal)

theorem maxDiameter_nonneg : 0 ≤ M.maxDiameter := NNReal.coe_nonneg _

theorem cellDiameter_le_max (i : ι) : M.cellDiameter i ≤ M.maxDiameter := by
  exact_mod_cast (Finset.le_sup (f :=
    fun j => (⟨M.cellDiameter j,M.cellDiameter_nonneg j⟩ : NNReal))
    (Finset.mem_univ i))

omit [Fintype ι] in
theorem cellScale_le_inball {κ B : ℝ} (hB : 0 ≤ B) (r ℓ : ι → ℝ)
    (hshape : ∀ i, M.cellDiameter i ≤ κ * r i) (hscale : ∀ i, ℓ i ≤ B * M.cellDiameter i) :
    ∀ i, ℓ i ≤ (B*κ)*r i := by
  intro i
  calc
    ℓ i ≤ B*M.cellDiameter i := hscale i
    _ ≤ B*(κ*r i) := mul_le_mul_of_nonneg_left (hshape i) hB
    _ = _ := by ring

end Papers.arxiv_2610_02983.SimplicialPartition
