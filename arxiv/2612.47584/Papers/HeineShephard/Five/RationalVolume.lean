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

public import Papers.HeineShephard.Five.RationalFrame
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

/-!
# Rational volumes

Translate a full-dimensional rational polytope by a rational interior
point. Each cone from that point over a facet contributes a rational
multiple of a lower-dimensional rational polytope's volume. The
argument includes points in dimension zero and flat polytopes.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.RationalHull

open VolumePolynomials PolytopeGeometry MeasureTheory Filter Set
open scoped Pointwise Topology

variable {d : ℕ}

private theorem centered {S : Set (Space (d + 1))} (h : RationalHull S)
    (hi : 0 ∈ interior S)
    (ih : ∀ {B : Set (Space d)}, RationalHull B → B.Nonempty → ∃ q : ℚ, volume.real B = q) :
    ∃ q : ℚ, volume.real S = q := by
  let A := fun _ : Fin 1 => S
  let t := fun _ : Fin 1 => (1 : ℝ)
  have ht (j) : 0 < t j := zero_lt_one
  have hn : S.Nonempty := ⟨0, interior_subset hi⟩
  have hint : 0 ∈ interior (∑ j, A j) := by simpa [A] using hi
  obtain ⟨D⟩ := exists_fixedFacets A (fun _ => h.finite) (fun _ => hn) ⟨0, hint⟩
  have hh := D.height_pos (fun _ => h.finite.isCompact) (fun _ => interior_subset hi)
    hint t ht
  have hb : HalfspacePyramids.body (D.normalized t) = S := by
    simpa [A, t] using D.normalized_body t ht hh
  have hc : IsCompact (HalfspacePyramids.body (D.normalized t)) := hb.symm ▸ h.finite.isCompact
  have hf (i : Fin D.count) : HalfspacePyramids.face (D.normalized t) i =
      (D.normal i).toExposed S := by
    simpa [A, t] using D.normalized_face (fun _ => h.finite.isCompact) (fun _ => hn) t ht hh i
  have hr (i : Fin D.count) : ∃ q : ℚ,
      volume.real (PyramidVolume.radialHull (HalfspacePyramids.face (D.normalized t) i)) = q := by
    have hu : ∀ x ∈ HalfspacePyramids.face (D.normalized t) i, D.normalized t i x = 1 :=
      fun x hx => hx.2
    rw [hf] at hu ⊢
    obtain ⟨B, r, hB, hnB, he⟩ := (h.exposed (D.normal i)).radial
      (PolytopeFaces.exposed_nonempty _ h.finite.isCompact hn) _ hu
    obtain ⟨q, hq⟩ := ih hB hnB
    exact ⟨r * q, by rw [he, hq, Rat.cast_mul]⟩
  choose q hq using hr
  refine ⟨∑ i, q i, ?_⟩
  rw [← hb, HalfspacePyramids.realVolume_body_eq_sum_radialHull
    (D.normalized t) hc (D.normalized_injective t hh), Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hq i

/-- Rational polytopes have rational Lebesgue volume. -/
theorem rational_volume {S : Set (Space d)} (h : RationalHull S) (hne : S.Nonempty) :
    ∃ q : ℚ, volume.real S = q := by
  induction d with
  | zero =>
    have hu : S = Set.univ := by
      obtain ⟨x, hx⟩ := hne
      exact Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    refine ⟨1, ?_⟩
    simp [hu, measureReal_def, volume_pi]
  | succ d ih =>
    rcases (interior S).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨0, by rw [measureReal_def, volume_eq_zero_of_empty_interior h.finite.convex he,
        ENNReal.toReal_zero, Rat.cast_zero]⟩
    obtain ⟨f, hf⟩ := rational_approximations
    obtain ⟨k, hk⟩ := ((specialize_tendsto hf x).eventually
      (isOpen_interior.eventually_mem hx)).exists
    let y := specialize (f k) x
    have hi : 0 ∈ interior ({-y} + S) := by
      rw [Set.singleton_add]
      change 0 ∈ interior (Homeomorph.addLeft (-y) '' S)
      rw [← Homeomorph.image_interior]
      exact ⟨y, hk, neg_add_cancel y⟩
    obtain ⟨q, hq⟩ := centered ((singleton (specialize_rational _ _).neg).add h) hi ih
    rw [Set.singleton_add, measureReal_def, Set.image_add_left, measure_preimage_add] at hq
    exact ⟨q, hq⟩

end Papers.HeineShephard.Comparison.RationalHull

end
