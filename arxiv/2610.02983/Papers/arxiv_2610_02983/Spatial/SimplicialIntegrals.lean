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

public import Papers.arxiv_2610_02983.Spatial.ConformingLocalPolynomial

/-! Exact integration over a genuine finite simplicial partition. Shared
cell boundaries have zero volume and no term is counted twice. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)

omit [Fintype ι] in
theorem cell_restrict_domain (hS : IsOpen S) (hc : Convex ℝ S) (i : ι) :
    (volume.restrict S).restrict (M.cell i) = volume.restrict (M.cell i) := by
  have hi := simplexCell_ae_interior (M.simplex i)
  rw [Measure.restrict_congr_set (hi.filter_mono ae_restrict_le),
    Measure.restrict_restrict_of_subset (M.cell_interior_subset hS hc i),
    ← Measure.restrict_congr_set hi]

theorem integral_eq_sum_cells (hS : IsOpen S) (hc : Convex ℝ S)
    (f : SpatialCoordinates d → ℝ) (hf : Integrable f (volume.restrict S)) :
    (∫ x in S, f x) = ∑ i, ∫ x in M.cell i, f x := by
  classical
  have he : f =ᵐ[volume.restrict S] (fun x => ∑ i, (M.cell i).indicator f x) := by
    filter_upwards [M.ae_partition hS.measurableSet] with x hx
    obtain ⟨i,hi,hu⟩ := hx
    rw [Finset.sum_eq_single i]
    · exact (Set.indicator_of_mem hi f).symm
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj => hji (hu j hj)) f
    · simp
  calc
    _ = ∫ x in S, ∑ i, (M.cell i).indicator f x := integral_congr_ae he
    _ = ∑ i, ∫ x in S, (M.cell i).indicator f x :=
      integral_finsetSum _ (fun i _ => hf.indicator (simplicialCell_measurable
          (M.simplex i).points))
    _ = ∑ i, ∫ x in M.cell i, f x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator (simplicialCell_measurable (M.simplex i).points),
          M.cell_restrict_domain hS hc i]

end Papers.arxiv_2610_02983.SimplicialPartition
