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

public import Papers.HeineShephard.Five.RationalTests
public import Papers.HeineShephard.Five.RationalMajorants

/-!
# Rational data on the cones of the grid fan

A fixed finite set of rational inequalities specifies each cone. For
each rational test polytope, one rational point specifies its support
throughout that cone. Coordinate projection makes the face volume
rational too.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport Set

variable {d s : ℕ} {Q : Fan d}

theorem rational_face_volume (F : Q.Face) {P : Body d}
    (h : RationalHull (P : Set (Space d))) : ∃ q : ℚ, F.faceVolume P = q := by
  have hc : ∀ x, RationalVector x → RationalVector (F.chart x) := by
    intro x hx j
    obtain ⟨i, hi⟩ := F.chart_coordinates j
    rw [hi]
    exact hx i
  exact ((h.exposed F.normal).image F.chart.toLinearMap hc).rational_volume
    ((exposed_nonempty P F.normal).image F.chart)

theorem rational_piece (F : Q.Face) {P : Body d} (ht : Q.IsTest P)
    (h : RationalHull (P : Set (Space d))) :
    ∃ p : Space d, RationalVector p ∧ ∀ u ∈ F.cone, support P u = u p := by
  obtain ⟨V, _, hv, he⟩ := h.exposed F.normal
  obtain ⟨p, hp⟩ : V.Nonempty := by
    by_contra! hz
    have hn := exposed_nonempty P F.normal
    simp [he, hz] at hn
  have hp' : p ∈ F.normal.toExposed (P : Set (Space d)) := by
    rw [he]
    exact subset_convexHull ℝ _ hp
  exact ⟨p, hv p hp, fun u hu => ((mem_exposed P u p).mp
    (F.exposed_subset ht F.normal_exposes hu hp')).2.symm⟩

/-- Rational vectors cutting out a closed cone by homogeneous inequalities. -/
structure ConeData (d : ℕ) where
  /-- All differences of two specified vertices. -/
  vectors : Finset (Space d)
  /-- Every vector has rational coordinates. -/
  rational : ∀ x ∈ vectors, RationalVector x

/-- A closed system of rational linear inequalities in a normal. -/
def ConeData.accepts (C : ConeData d) (u : Normal d) : Prop :=
  ∀ x ∈ C.vectors, 0 ≤ u x

theorem rational_cone (h : RationalHull (Q.body : Set (Space d))) (F : Q.Face) :
    ∃ C : ConeData d, ∀ u, u ∈ F.cone ↔ C.accepts u := by
  classical
  have hf : RationalHull F.val := F.normal_exposes ▸ h.exposed F.normal
  obtain ⟨V, hv, hr, he⟩ := hf
  obtain ⟨W, hw, hr', he'⟩ := h
  let S := (fun z : Space d × Space d => z.1 - z.2) '' (V ×ˢ W)
  have hs : S.Finite := (hv.prod hw).image _
  have hrat : ∀ x ∈ hs.toFinset, RationalVector x := by
    intro x hx
    obtain ⟨⟨v, w⟩, ⟨hv', hw'⟩, rfl⟩ := hs.mem_toFinset.mp hx
    change RationalVector (v - w)
    rw [sub_eq_add_neg]
    exact (hr v hv').add (hr' w hw').neg
  refine ⟨⟨hs.toFinset, hrat⟩, fun u => ?_⟩
  rw [F.mem_cone]
  change (∀ x ∈ F.val, ∀ y ∈ (Q.body : Set (Space d)), u y ≤ u x) ↔
    ∀ x ∈ hs.toFinset, 0 ≤ u x
  rw [he, he']
  constructor
  · intro hm x hx
    obtain ⟨⟨v, w⟩, ⟨hv', hw'⟩, rfl⟩ := hs.mem_toFinset.mp hx
    change 0 ≤ u (v - w)
    rw [map_sub]
    exact sub_nonneg.mpr (hm v (subset_convexHull ℝ _ hv') w (subset_convexHull ℝ _ hw'))
  · intro hm x hx y hy
    refine convexHull_min (fun v hv' => ?_) (convex_halfSpace_ge u.toLinearMap.isLinear (u y)) hx
    refine convexHull_min (fun w hw' => ?_) (convex_halfSpace_le u.toLinearMap.isLinear (u v)) hy
    have h' := hm (v - w) (hs.mem_toFinset.mpr ⟨(v, w), ⟨hv', hw'⟩, rfl⟩)
    rwa [map_sub, sub_nonneg] at h'

end Papers.HeineShephard.Comparison

end
