/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.ConeDecision
public import Papers.HeineShephard.Five.TestFaces

/-!
# Finding the exposed list of a test polytope

Select the generators which maximize simultaneously for all normals in
the closed cone. For a test polytope their hull is exactly the face at
an interior normal, even if the fan of the test coarsens the grid fan.
-/

namespace Papers.HeineShephard

@[expose] public section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials BodySupport

namespace GridAlgorithm

variable {d : ℕ}

open PolytopeGeometry

/-- All point differences encoding the cone on which every point in V
maximizes on L. -/
def differences (V L : Points d) : Points d := V.flatMap fun x => L.map (x - ·)

theorem differences_iff (V L : Points d) (u : Normal d) :
    Allowed (differences V L) u ↔ ∀ x ∈ V, ∀ y ∈ L,
      u (latticeCast d y) ≤ u (latticeCast d x) := by
  simp only [Allowed, differences, List.forall_mem_flatMap, List.forall_mem_map,
    map_sub, sub_nonneg]

/-- Points of L maximizing on all normals allowed by R. -/
def select (R L : Points d) : Points d :=
  L.filter fun x => L.all fun y => implied R (x - y)

theorem mem_select {R L : Points d} (x : Fin d → ℤ) :
    x ∈ select R L ↔ x ∈ L ∧ ∀ u : Normal d, Allowed R u → ∀ y ∈ L,
      u (latticeCast d y) ≤ u (latticeCast d x) := by
  simp only [select, List.mem_filter, List.all_eq_true, implied_iff, map_sub, sub_nonneg]
  exact and_congr_right (fun _ => ⟨fun h u hu y hy => h y hy u hu, fun h y hy u hu => h u hu y hy⟩)

theorem mem_intHull {L : Points d} {x : Fin d → ℤ} (hx : x ∈ L) :
    latticeCast d x ∈ intHull L :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

theorem maximal_iff {L : Points d} {x : Fin d → ℤ} (hx : x ∈ L) (u : Normal d) :
    latticeCast d x ∈ u.toExposed (intHull L) ↔
      ∀ y ∈ L, u (latticeCast d y) ≤ u (latticeCast d x) := by
  refine ⟨fun h y hy => h.2 _ (mem_intHull hy), fun h => ⟨mem_intHull hx, ?_⟩⟩
  have he : intHull L ⊆ u ⁻¹' Set.Iic (u (latticeCast d x)) := by
    refine convexHull_min ?_ ((convex_Iic _).linear_preimage u.toLinearMap)
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  exact fun _ hy => he hy

variable {Q : Fan d} {F : Q.Face} {L R : Points d} {P : Body d}

theorem mem_selection (hR : ∀ u, Allowed R u ↔ u ∈ F.cone)
    (hL : (P : Set (Space d)) = intHull L) (hP : Q.IsTest P) (x : Fin d → ℤ) :
    x ∈ select R L ↔ x ∈ L ∧ latticeCast d x ∈ F.normal.toExposed (P : Set (Space d)) := by
  rw [mem_select]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun h u hu => ?_⟩
  · rw [hL, maximal_iff hx]
    exact h F.normal ((hR _).mpr F.normal_mem)
  rw [← maximal_iff hx, ← hL]
  exact F.exposed_subset hP F.normal_exposes ((hR _).mp hu) h

theorem selected_hull (hR : ∀ u, Allowed R u ↔ u ∈ F.cone)
    (hL : (P : Set (Space d)) = intHull L) (hP : Q.IsTest P) :
    intHull (select R L) = F.normal.toExposed (P : Set (Space d)) := by
  let S := F.normal.toExposed (P : Set (Space d))
  have he : IsExposed ℝ (P : Set (Space d)) S := ContinuousLinearMap.toExposed.isExposed
  have hf := (hP.finite.exposed F.normal).finite_extremePoints
  apply Set.Subset.antisymm
  · apply convexHull_min _ (he.convex P.convex)
    rintro _ ⟨x, hx, rfl⟩
    exact ((mem_selection hR hL hP x).mp hx).2
  have hh := closure_convexHull_extremePoints (he.isCompact P.isCompact) (he.convex P.convex)
  rw [(hf.isClosed_convexHull ℝ).closure_eq] at hh
  change S ⊆ _
  rw [← hh]
  apply convexHull_mono
  intro x hx
  have hg := he.isExtreme.extremePoints_subset_extremePoints hx
  rw [hL] at hg
  obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hg
  exact ⟨v, (mem_selection hR hL hP _).mpr ⟨hv, extremePoints_subset hx⟩, rfl⟩

theorem selection_nonempty (hR : ∀ u, Allowed R u ↔ u ∈ F.cone)
    (hL : (P : Set (Space d)) = intHull L) (hP : Q.IsTest P) :
    select R L ≠ [] := by
  have he : (intHull (select R L)).Nonempty :=
    (selected_hull hR hL hP).symm ▸ exposed_nonempty _ _
  intro h
  simp [h, intHull] at he

theorem selected_piece (hR : ∀ u, Allowed R u ↔ u ∈ F.cone)
    (hL : (P : Set (Space d)) = intHull L) (hP : Q.IsTest P) {u : Normal d} (hu : u ∈ F.cone) :
    support P u = u (latticeCast d ((select R L).headD 0)) := by
  have hm := List.head_mem (selection_nonempty hR hL hP)
  have he := ((mem_selection hR hL hP _).mp hm).2
  have ht := F.exposed_subset hP F.normal_exposes hu he
  have hd {V : Points d} (hn : V ≠ []) : V.headD 0 = V.head hn := by
    cases V with
    | nil => exact False.elim (hn rfl)
    | cons => rfl
  rw [hd (selection_nonempty hR hL hP)]
  exact ((mem_exposed _ _ _).mp ht).2.symm

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
