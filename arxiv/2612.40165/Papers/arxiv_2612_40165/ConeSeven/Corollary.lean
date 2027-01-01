/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.UpperInclusion
public import Papers.arxiv_2612_40165.ConeSeven.Rays
public import Papers.arxiv_2612_40165.ConeSeven.AttainedFacets

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Corollary 5.4 and its closing consequences

The forward inclusion uses the vertex bound, Theorem 1.1 and Klee's
link argument. The reverse inclusion uses the three geometric families
and topological closure. The final statement distinguishes the original
generator set from the closed cone it spans.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

/-- Corollary 5.4. The closed convex cone of cubical seven-dimensional
`g`-vectors is the full nonnegative orthant of `ℝ³`. -/
theorem cubicalConeSeven_eq_orthant : cubicalConeSeven = orthant :=
  le_antisymm cubicalConeSeven_le_orthant AKN.orthant_le_cubicalConeSeven

/-- The quadrant from the final paragraph, before restricting to actual
generators. Lean coordinates 0 and 2 can vary independently. -/
theorem cubicalConeSeven_second_section :
    {x ∈ cubicalConeSeven | x 1 = 0} =
      {x : Triple | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2} := by
  rw [cubicalConeSeven_eq_orthant]
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨mem_orthant.mp hx 0, h, mem_orthant.mp hx 2⟩
  rintro ⟨ha, hb, hc⟩
  refine ⟨mem_orthant.mpr ?_, hb⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb.symm.le
  · exact hc

theorem cubicalConeSeven_three_facets :
    {F : Set Triple | Facet cubicalConeSeven F}.ncard = 3 := by
  rw [cubicalConeSeven_eq_orthant]
  exact three_orthant_facets

/-- Among the three facets, precisely the one cut out by the third zero
contains an attained vector in its relative interior. -/
theorem cubicalConeSeven_attained_facet (F : Set Triple) (hF : Facet cubicalConeSeven F) :
    (cubicalGeneratorsSeven ∩ intrinsicInterior ℝ F).Nonempty ↔
      F = {x ∈ cubicalConeSeven | x 2 = 0} := by
  rw [cubicalConeSeven_eq_orthant] at hF ⊢
  exact only_third_interior F hF

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
