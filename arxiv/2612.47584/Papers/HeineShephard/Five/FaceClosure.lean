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

public import Papers.HeineShephard.Five.FaceSelection

/-!
# Recognition of a proper face by its supporting directions

A nonempty proper sublist V represents exactly the listed generators
on a face if filtering by its cone gives V back. For each excluded
generator take a normal that excludes it. The sum of those normals
exposes the requested face.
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

variable {V L : Points d} {Q : Fan d}

/-- A sublist, in the order of the generating list, with its exposed points. -/
noncomputable def cut (L : Points d) (u : Normal d) : Points d := by
  classical
  exact L.filter fun x => latticeCast d x ∈ u.toExposed (intHull L)

theorem mem_cut {u : Normal d} (x : Fin d → ℤ) :
    x ∈ cut L u ↔ x ∈ L ∧ latticeCast d x ∈ u.toExposed (intHull L) := by
  classical
  simp [cut]

private theorem filter_ext {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, (x ∈ L.filter p ↔ x ∈ L.filter q)) :
    L.filter p = L.filter q := by
  refine List.filter_congr ?_
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simpa only [List.mem_filter, and_iff_right hx] using h x hx

theorem cut_hull (hL : (Q.body : Set (Space d)) = intHull L) (F : Q.Face) :
    intHull (cut L F.normal) = F.val := by
  have he := F.exposed.isExtreme
  have hf := (Q.finite.exposed F.normal).finite_extremePoints
  rw [F.normal_exposes] at hf
  apply Set.Subset.antisymm
  · apply convexHull_min _ (F.exposed.convex Q.body.convex)
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ cut L F.normal at hx
    rw [mem_cut, ← hL, F.normal_exposes] at hx
    exact hx.2
  have hh := closure_convexHull_extremePoints (F.exposed.isCompact Q.body.isCompact)
    (F.exposed.convex Q.body.convex)
  rw [(hf.isClosed_convexHull ℝ).closure_eq] at hh
  conv_lhs => rw [← hh]
  apply convexHull_mono
  intro x hx
  have hg := he.extremePoints_subset_extremePoints hx
  rw [hL] at hg
  obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hg
  refine ⟨v, (mem_cut v).mpr ⟨hv, ?_⟩, rfl⟩
  rw [← hL, F.normal_exposes]
  exact extremePoints_subset hx

theorem cut_cone (hL : (Q.body : Set (Space d)) = intHull L) (F : Q.Face) (u : Normal d) :
    Allowed (differences (cut L F.normal) L) u ↔ u ∈ F.cone := by
  rw [differences_iff]
  constructor
  · intro h
    change F.val ⊆ _
    rw [← cut_hull hL F]
    apply convexHull_min _ (ContinuousLinearMap.toExposed.isExposed.convex Q.body.convex)
    rintro _ ⟨x, hx, rfl⟩
    rw [hL]
    exact (maximal_iff ((mem_cut _).mp hx).1 u).mpr (h x hx)
  · intro h x hx y hy
    apply (F.mem_cone u).mp h
    · rw [mem_cut, ← hL, F.normal_exposes] at hx
      exact hx.2
    change _ ∈ (Q.body : Set (Space d))
    rw [hL]
    exact mem_intHull hy

theorem cut_closed (hL : (Q.body : Set (Space d)) = intHull L) (F : Q.Face) :
    select (differences (cut L F.normal) L) L = cut L F.normal := by
  classical
  apply filter_ext L
  intro x _
  change x ∈ select (differences (cut L F.normal) L) L ↔ x ∈ cut L F.normal
  rw [mem_selection (cut_cone hL F) hL Q.test_self, mem_cut, hL]

private theorem separates (he : select (differences V L) L = V) {x : Fin d → ℤ}
    (hx : x ∈ V) (y : Fin d → ℤ) :
    ∃ u : Normal d, Allowed (differences V L) u ∧
      (y ∈ L → y ∉ V → u (latticeCast d y) < u (latticeCast d x)) := by
  by_cases hy : y ∈ L ∧ y ∉ V
  · have hn : y ∉ select (differences V L) L := he.symm ▸ hy.2
    rw [mem_select, and_iff_right hy.1] at hn
    push Not at hn
    obtain ⟨u, hu, z, hz, h⟩ := hn
    exact ⟨u, hu, fun _ _ => h.trans_le ((differences_iff _ _ _).mp hu _ hx z hz)⟩
  exact ⟨0, fun _ _ => le_rfl, fun hl hv => False.elim (hy ⟨hl, hv⟩)⟩

theorem expose_closed (hne : V ≠ []) (hne' : V ≠ L) (he : select (differences V L) L = V) :
    ∃ u : Normal d, u ≠ 0 ∧ cut L u = V := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil V hne
  choose v hv hs using separates he hx
  let u := ∑ y ∈ L.toFinset, v y
  have hu' (z : Space d) : u z = ∑ y ∈ L.toFinset, v y z := by simp [u]
  have hu : Allowed (differences V L) u := by
    intro z hz
    simp only [hu']
    exact Finset.sum_nonneg fun y _ => hv y z hz
  have hc : cut L u = V := by
    conv_rhs => rw [← he]
    classical
    apply filter_ext L
    intro z hz
    change z ∈ cut L u ↔ z ∈ select (differences V L) L
    rw [he, mem_cut, and_iff_right hz, maximal_iff hz]
    refine ⟨fun h => ?_, fun h => (differences_iff _ _ _).mp hu z h⟩
    by_contra hn
    have hxl := ((mem_select _).mp (show x ∈ select (differences V L) L from he.symm ▸ hx)).1
    apply (h x hxl).not_gt
    simp only [hu']
    exact Finset.sum_lt_sum (fun y _ => (differences_iff _ _ _).mp (hv y) _ hx _ hz)
      ⟨z, List.mem_toFinset.mpr hz, hs z hz hn⟩
  refine ⟨u, fun h => hne' ?_, hc⟩
  rw [← hc, h]
  classical
  apply List.filter_eq_self.mpr
  intro y hy
  exact decide_eq_true ((maximal_iff hy 0).mpr (fun _ _ => le_rfl))

end GridAlgorithm

end Comparison

end

end Papers.HeineShephard
