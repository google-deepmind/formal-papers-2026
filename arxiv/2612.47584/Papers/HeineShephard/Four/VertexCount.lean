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

public import Papers.HeineShephard.Four.PolygonSides

/-!
# Counting the vertices of a planar polygon

Assign to each irredundant supporting line its last vertex in the
positive boundary orientation. At this vertex, the normal of any other
incident side is positive on the first side's direction. Antisymmetry
of the determinant makes the assignment injective.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Pointwise

namespace Papers.HeineShephard.VolumePolynomials

open PolytopeGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An affine image of a polytope cannot have more vertices. -/
theorem affine_vertex_bound {S : Set E} (h : IsFiniteHull S) (f : E →ᵃ[ℝ] F) :
    ((f '' S).extremePoints ℝ).ncard ≤ (S.extremePoints ℝ).ncard := by
  have he : S = convexHull ℝ (S.extremePoints ℝ) := by
    have hh := closure_convexHull_extremePoints h.isCompact h.convex
    rwa [(h.finite_extremePoints.isClosed_convexHull ℝ).closure_eq, eq_comm] at hh
  have he' : f '' S = convexHull ℝ (f '' S.extremePoints ℝ) :=
    (congrArg (f '' ·) he).trans (f.image_convexHull _)
  rw [he']
  exact (ncard_le_ncard extremePoints_convexHull_subset
    (h.finite_extremePoints.image f)).trans (ncard_image_le h.finite_extremePoints)

theorem translated_vertex_bound {A : ConvexBody E} (h : IsFiniteHull (A : Set E)) (p : E) :
    ((translateBody p A : Set E).extremePoints ℝ).ncard ≤
      ((A : Set E).extremePoints ℝ).ncard := by
  let f : E →ᵃ[ℝ] E := ⟨fun x => p + x, LinearMap.id, by
    intro x u
    simp [add_left_comm]⟩
  rw [coe_translateBody]
  exact affine_vertex_bound h f

namespace PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges Planar OAI.Paper092
open SupportGeometry

variable {A : ConvexBody Plane}

private theorem oriented_endpoint (D : FixedFacets (fun _ : Fin 1 => (A : Set Plane)))
    (i : Fin D.count) :
    ∃ x ∈ (A : Set Plane).extremePoints ℝ,
      D.normal i x = support (A : Set Plane) (D.normal i) ∧
      ∀ j, j ≠ i → D.normal j x = support (A : Set Plane) (D.normal j) →
        0 < D.normal j (edgeOfFunctional (D.normal i)) := by
  let d := edgeOfFunctional (D.normal i)
  have he : normal d = D.normal i := normal_edgeOfFunctional _
  have hn : d ≠ 0 := fun h => D.normal_ne_zero i
    (he.symm.trans ((congrArg normal h).trans normal_pair_zero))
  obtain ⟨p, hp, hs⟩ := D.strict_face_point i
  simp only [Fin.sum_univ_one] at hp hs
  have hm : p ∈ A := by
    have hc := D.body_eq 1 (fun _ => one_pos)
    simp only [Pi.one_apply, one_smul, one_mul, Fin.sum_univ_one] at hc
    apply (Set.ext_iff.mp hc p).mpr
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact hp.le
    · exact (hs j hj).le
  let S := (D.normal i).toExposed (A : Set Plane)
  have hS : IsExposed ℝ (A : Set Plane) S := ContinuousLinearMap.toExposed.isExposed
  have hpS : p ∈ S := by
    dsimp only [S]
    rw [exposed_eq_support_level A.isCompact A.nonempty]
    exact ⟨hm, hp⟩
  let l := -normal (turn d)
  have hF : IsExposed ℝ S (l.toExposed S) := ContinuousLinearMap.toExposed.isExposed
  have hc := hS.isCompact A.isCompact
  obtain ⟨x, hx⟩ := (hF.isCompact hc).extremePoints_nonempty
    (PolytopeFaces.exposed_nonempty l hc ⟨p, hpS⟩)
  have hxS : x ∈ S := hx.1.1
  have hx' : D.normal i x = support (A : Set Plane) (D.normal i) := by
    dsimp only [S] at hxS
    rw [exposed_eq_support_level A.isCompact A.nonempty] at hxS
    exact hxS.2
  refine ⟨x, hS.isExtreme.extremePoints_subset_extremePoints
    (hF.isExtreme.extremePoints_subset_extremePoints hx), hx', ?_⟩
  intro j hj hj'
  have hlt : D.normal j p < D.normal j x := hj'.symm ▸ hs j hj
  have heq : normal d p = normal d x := by rw [he, hp, hx']
  have ht : normal (turn d) x < normal (turn d) p := by
    apply lt_of_le_of_ne (neg_le_neg_iff.mp (hx.1.2 p hpS))
    exact fun h => hlt.ne (congrArg (D.normal j) (normal_turn_inj hn heq h.symm))
  have hz : normal (x - p) d = 0 := by
    simp only [normal_apply, Prod.fst_sub, Prod.snd_sub] at heq ⊢
    linarith
  have ht' : 0 < normal (x - p) (turn d) := by
    simp only [normal_apply, Prod.fst_sub, Prod.snd_sub] at ht ⊢
    linarith
  obtain ⟨a, ha, he'⟩ := same_orientation hn hz ht'
  have hi : 0 < D.normal j (x - p) := by rw [map_sub]; exact sub_pos.mpr hlt
  rw [he', map_smul, smul_eq_mul] at hi
  exact pos_of_mul_pos_right hi ha.le

theorem facet_count_le_vertices (D : FixedFacets (fun _ : Fin 1 => (A : Set Plane)))
    (hf : IsFiniteHull (A : Set Plane)) :
    D.count ≤ ((A : Set Plane).extremePoints ℝ).ncard := by
  choose x hx hd hs using oriented_endpoint D
  have hi : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hij' := hs i j (Ne.symm hne) (by rw [hij]; exact hd j)
    have hji' := hs j i hne (by rw [← hij]; exact hd i)
    have hz (v w : Plane →L[ℝ] ℝ) :
        v (edgeOfFunctional w) + w (edgeOfFunctional v) = 0 := by
      let d := edgeOfFunctional v
      let e := edgeOfFunctional w
      change v e + w d = 0
      rw [← show normal d = v from normal_edgeOfFunctional v,
        ← show normal e = w from normal_edgeOfFunctional w, normal_apply, normal_apply]
      ring
    exact (add_pos hij' hji').ne' (hz _ _)
  have h := ncard_le_ncard (range_subset_iff.mpr hx) hf.finite_extremePoints
  rwa [ncard_range_of_injective hi, Nat.card_fin] at h

/-- Each vertex suffices for at most one term of an irredundant edge list. -/
theorem representation_of_vertices (hf : IsFiniteHull (A : Set Plane))
    (hp : 0 < volume.real (A : Set Plane)) :
    ∃ n ≤ ((A : Set Plane).extremePoints ℝ).ncard, ∃ a : Fin n → Plane, Represents A a := by
  obtain ⟨p, hp⟩ := interior_nonempty_of_area_pos A hp
  let Q := translateBody (-p) A
  have hQ : IsFiniteHull (Q : Set Plane) := isFiniteHull_translateBody hf (-p)
  have hint : (0 : Plane) ∈ interior (Q : Set Plane) := by
    rw [show Q = _ from rfl, coe_translateBody, interior_vadd]
    exact ⟨p, hp, neg_add_cancel p⟩
  have hsum : (interior (∑ _ : Fin 1, (Q : Set Plane))).Nonempty := by
    rw [Fin.sum_univ_one]
    exact ⟨_, hint⟩
  obtain ⟨D⟩ := exists_fixedFacets (fun _ : Fin 1 => (Q : Set Plane))
    (fun _ => hQ) (fun _ => Q.nonempty) hsum
  have he : translateBody p Q = A := by
    rw [show Q = _ from rfl, translateBody_translate, add_neg_cancel, translateBody_zero]
  have hc := (facet_count_le_vertices D hQ).trans (translated_vertex_bound hf (-p))
  obtain ⟨a, ha⟩ := representation_of_fixedFacets Q D hint
  exact ⟨D.count, hc, a, by simpa only [he] using ha.translate p⟩

end PlanarInteraction

end Papers.HeineShephard.VolumePolynomials

end

end
