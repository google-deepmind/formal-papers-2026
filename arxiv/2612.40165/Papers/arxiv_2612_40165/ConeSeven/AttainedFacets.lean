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

public import Papers.arxiv_2612_40165.ConeSeven.ZeroCoordinates
public import Papers.arxiv_2612_40165.ConeSeven.OrthantFacets
public import Papers.arxiv_2612_40165.ConeSeven.ElementaryCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Which open facets contain actual cubical vectors?

In the affine span of each facet, its interior is described by two
strict inequalities. Only the third facet meets the generator set there.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

theorem three_orthant_facets : {F : Set Triple | Facet orthant F}.ncard = 3 := by
  have he : {F : Set Triple | Facet orthant F} = Set.range coordinateFacet := by
    ext F
    exact (facet_iff_coordinateFacet F).trans (by simp [Set.mem_range, eq_comm])
  have hi : Function.Injective coordinateFacet := fun _ _ h => coordinateFacet_le h.subset
  rw [he, Set.ncard_range_of_injective hi]
  simp

/-- An explicit two-elementary witness in the relative interior. -/
theorem attained_third_interior :
    ![96, 32, 0] ∈ cubicalGeneratorsSeven ∩ intrinsicInterior ℝ (coordinateFacet 2) := by
  refine ⟨Elementary.generator, mem_coordinateFacet_interior.mpr ⟨rfl, ?_⟩⟩
  intro i hi
  fin_cases i <;> norm_num at *

theorem only_third_interior (F : Set Triple) (hF : Facet orthant F) :
    (cubicalGeneratorsSeven ∩ intrinsicInterior ℝ F).Nonempty ↔ F = coordinateFacet 2 := by
  constructor
  · obtain ⟨i, rfl⟩ := (facet_iff_coordinateFacet F).mp hF
    rintro ⟨x, hx, hi⟩
    obtain ⟨hz, hp⟩ := mem_coordinateFacet_interior.mp hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
    · have he : x = 0 := attained_first_zero.subset ⟨hx, hz⟩
      have hh := hp 1 (by decide)
      rw [he] at hh
      exact (lt_irrefl _ hh).elim
    · obtain ⟨t, h⟩ := attained_second_zero.subset ⟨hx, hz⟩
      have hh := hp 2 (by decide)
      rw [← h] at hh
      simp at hh
    rfl
  rintro rfl
  exact ⟨_, attained_third_interior⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
