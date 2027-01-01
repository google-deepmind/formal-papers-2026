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

public import Papers.HeineShephard.Four.SideCount
public import Papers.HeineShephard.PlanarRealization.Width

/-!
# Counting actual polygon sides

An oriented side is counted by its exposed direction, in the same sense
as Theorem 3.1. Every such direction occurs in a finite edge representation.
For the reverse inequality take the irredundant facets. A strict point of a
facet can move a small distance tangent to its supporting line while all
other inequalities stay strict.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

open PolytopeGeometry Planar Filter
open scoped Topology

/-- A list of oriented edge vectors yields a polygon with no more sides
than entries. A direction counts when the exposed face contains two
distinct points. This includes the two opposite sides of a segment. -/
theorem represented_polygon (ha : Represents A a) :
    IsFiniteHull (A : Set Plane) ∧
      HasCommonDirections (fun _ : Fin 1 => fromPlane A) (Fintype.card ι) := by
  classical
  refine ⟨finiteHull_of_representation ha, univ.image (coord.symm ∘ a),
    card_image_le.trans (card_univ.le), ?_⟩
  rintro _ d hd ⟨x, hx, y, hy, hne, hface⟩
  have he : ∀ z ∈ A, normal (coord d) z ≤ normal (coord d) (coord x) ∧
      normal (coord d) z ≤ normal (coord d) (coord y) := by
    intro z hz
    have hz' := hface (coord.symm z) ⟨z, hz, rfl⟩
    change normal (coord d) (coord (coord.symm z)) ≤ normal (coord d) (coord x) ∧
      normal (coord d) (coord (coord.symm z)) ≤ normal (coord d) (coord y) at hz'
    rwa [coord.apply_symm_apply] at hz'
  have hdz : coord d ≠ 0 := fun h => hd (coord.injective (h.trans (map_zero _).symm))
  obtain ⟨i, t, ht, hi⟩ := represented_direction ha hdz
    (mem_fromPlane.mp hx) (mem_fromPlane.mp hy) (coord.injective.ne hne) he
  refine ⟨_, mem_image_of_mem (coord.symm ∘ a) (mem_univ i), t, ht, ?_⟩
  simp only [Function.comp_apply, hi, map_smul, coord.symm_apply_apply]

private theorem direction_ne_zero {l : Plane →L[ℝ] ℝ} (hl : l ≠ 0) :
    edgeOfFunctional l ≠ 0 := by
  intro h
  exact hl ((normal_edgeOfFunctional l).symm.trans
    ((congrArg normal h).trans normal_pair_zero))

private theorem strict_side (D : FixedFacets (fun _ : Fin 1 => (A : Set Plane)))
    (i : Fin D.count) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ x ∈ A, D.normal i x ≤ D.normal i p ∧
      D.normal i x ≤ D.normal i q := by
  let h (i) := SupportGeometry.support (A : Set Plane) (D.normal i)
  have he (x : Plane) : x ∈ A ↔ ∀ k, D.normal k x ≤ h k := by
    have hc := D.body_eq 1 (fun _ => one_pos)
    simp only [Pi.one_apply, one_smul, one_mul, Fin.sum_univ_one] at hc
    exact Set.ext_iff.mp hc x
  obtain ⟨p, hp, hs⟩ := D.strict_face_point i
  simp only [Fin.sum_univ_one] at hp hs
  have hp' : p ∈ A := (he p).mpr fun k => by
    rcases eq_or_ne k i with rfl | hk
    · exact hp.le
    · exact (hs k hk).le
  let d := edgeOfFunctional (D.normal i)
  have hd : D.normal i d = 0 := by
    calc
      _ = normal d d := congrArg (fun l : Plane →L[ℝ] ℝ => l d)
        (normal_edgeOfFunctional (D.normal i)).symm
      _ = 0 := by rw [normal_apply, mul_comm, sub_self]
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, D.normal k (p + t • d) ≤ h k := by
    refine Filter.eventually_all.mpr fun k => ?_
    by_cases hk : k = i
    · subst k
      exact Eventually.of_forall fun t => by simp [hd, hp, h]
    have hc : Continuous (fun t : ℝ => D.normal k (p + t • d)) := by fun_prop
    have hl : D.normal k (p + (0 : ℝ) • d) < h k := by simpa using hs k hk
    exact ((hc.tendsto 0).eventually (gt_mem_nhds hl)).mono fun _ ht => ht.le
  obtain ⟨t, ht, ht'⟩ := ((hn.filter_mono (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨p, hp', p + t • d, (he _).mpr ht, ?_, ?_⟩
  · intro hn'
    have hne := direction_ne_zero (D.normal_ne_zero i)
    exact smul_ne_zero (show 0 < t from ht').ne' hne (add_left_cancel
      (hn'.symm.trans (add_zero p).symm))
  · intro x hx
    have hl := (he x).mp hx i
    rw [map_add, map_smul, hd, smul_zero, add_zero, hp]
    exact ⟨hl, hl⟩

private theorem fixed_count_le {m : ℕ} (p : Plane)
    (D : FixedFacets (fun _ : Fin 1 => (A : Set Plane)))
    (hs : HasCommonDirections (fun _ : Fin 1 => fromPlane (translateBody p A)) m) :
    D.count ≤ m := by
  obtain ⟨E, hE, h⟩ := hs
  have he (i : Fin D.count) :
      ∃ f : E, ∃ t : ℝ, 0 < t ∧ normal (coord f) = t • D.normal i := by
    let d := edgeOfFunctional (D.normal i)
    have hd : coord.symm d ≠ 0 := fun hz => direction_ne_zero (D.normal_ne_zero i)
      (coord.symm.injective (hz.trans (map_zero _).symm))
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := strict_side D i
    have hm (z : Plane) (hz : z ∈ A) : coord.symm (p + z) ∈ fromPlane (translateBody p A) :=
      ⟨p + z, ⟨p, rfl, z, hz, rfl⟩, rfl⟩
    have hh : ∃ f ∈ E, ∃ t : ℝ, 0 < t ∧ f = t • coord.symm d := by
      apply h 0 _ hd
      refine ⟨_, hm _ hx, _, hm _ hy, coord.symm.injective.ne
        (fun h => hne (add_left_cancel h)), ?_⟩
      intro z hz
      have hz' := mem_fromPlane.mp hz
      rw [← SetLike.mem_coe, coe_translateBody] at hz'
      obtain ⟨w, hw, hwz⟩ := hz'
      change p + w = coord z at hwz
      have hl (v) : faceValue (coord.symm d) v = D.normal i (coord v) := by
        change normal (coord (coord.symm d)) (coord v) = _
        rw [coord.apply_symm_apply, show normal d = D.normal i from normal_edgeOfFunctional _]
      rw [hl, hl, hl, coord.apply_symm_apply, coord.apply_symm_apply, ← hwz,
        map_add, map_add, map_add]
      exact ⟨add_le_add_right (hxy w hw).1 _, add_le_add_right (hxy w hw).2 _⟩
    obtain ⟨f, hf, t, ht, rfl⟩ := hh
    refine ⟨⟨_, hf⟩, t, ht, ?_⟩
    simp only [d, map_smul, coord.apply_symm_apply, normal_smul, normal_edgeOfFunctional]
  choose f t ht hf using he
  have hi : Function.Injective f := by
    intro i j hij
    apply D.positive_ray_injective i j (div_pos (ht j) (ht i))
    rw [div_eq_inv_mul, ← smul_smul, ← hf, ← hij, hf, inv_smul_smul₀ (ht i).ne']
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  exact hc.trans hE

/-- Conversely, the number of oriented sides of a positive-area polygon
bounds the length of a mixed-area edge representation. Take one term
per irredundant supporting halfspace. -/
theorem representation_of_sides {m : ℕ} (hf : IsFiniteHull (A : Set Plane))
    (hp : 0 < volume.real (A : Set Plane))
    (hs : HasCommonDirections (fun _ : Fin 1 => fromPlane A) m) :
    ∃ n ≤ m, ∃ a : Fin n → Plane, Represents A a := by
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
  have hc := fixed_count_le p D (m := m) (by rwa [he])
  obtain ⟨a, ha⟩ := representation_of_fixedFacets Q D hint
  exact ⟨D.count, hc, a, by simpa only [he] using ha.translate p⟩

/-- Geometric form of the side-count bound. The counts bound all genuine
exposed directions of each polygon, independently of any representation. -/
theorem logarithmic_sides {i j k : ℕ}
    (hA : IsFiniteHull (A : Set Plane)) (hB : IsFiniteHull (B : Set Plane))
    (hC : IsFiniteHull (C : Set Plane))
    (hi : HasCommonDirections (fun _ : Fin 1 => fromPlane A) i)
    (hj : HasCommonDirections (fun _ : Fin 1 => fromPlane B) j)
    (hk : HasCommonDirections (fun _ : Fin 1 => fromPlane C) k)
    {R u v T ε d : ℝ} (hR : 1 < R) (hu : R ≤ u) (hv : 1 - ε ≤ v)
    (hT : 0 < T) (hε : 0 < ε)
    (hw : width A = 1) (hh : height A = R)
    (hw' : width B = 1) (hh' : height B = 1)
    (hw'' : width C = 1) (hh'' : height C = 1)
    (hx : volume.real (A : Set Plane) = u * T)
    (hy : volume.real (B : Set Plane) = v * T)
    (hz : volume.real (C : Set Plane) = v * T)
    (hd : 6 * triple A B C = (R + 1) * T)
    (hsmall : (1 + 4 * R / (R - 1) ^ 2) * ε ≤ 1 / 2)
    (hgain : d * ε ^ 2 * Real.log (1 / ε) ≤ u - R) :
    d / (4 * (1 + 4 * R / (R - 1) ^ 2) ^ 2) * Real.log (1 / ε) ≤
      (min i (min j k) : ℕ) := by
  have hr := zero_lt_one.trans hR
  have hu' := hr.trans_le hu
  have hv' : 0 < v := by
    have hl : 0 ≤ 4 * R / (R - 1) ^ 2 * ε := by positivity
    linarith
  obtain ⟨i', h₁, a, ha⟩ := representation_of_sides hA (by rw [hx]; positivity) hi
  obtain ⟨j', h₂, b, hb⟩ := representation_of_sides hB (by rw [hy]; positivity) hj
  obtain ⟨k', h₃, c, hc⟩ := representation_of_sides hC (by rw [hz]; positivity) hk
  have hl : cornerLoss A B C = (R + 1) * (1 - T) := by
    rw [cornerLoss, hw, hh, hw', hh', hw'', hh'', hd]
    ring
  have h := logarithmic_side_count ha hb hc hR hu hv hT hε hw' hh' hl
    (by rw [deficit, hw, hh, hx, one_mul]) (by rw [deficit, hw', hh', hy, one_mul])
    (by rw [deficit, hw'', hh'', hz, one_mul]) hsmall hgain
  simp only [Fintype.card_fin] at h
  exact h.trans (Nat.cast_le.mpr (min_le_min h₁ (min_le_min h₂ h₃)))

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
