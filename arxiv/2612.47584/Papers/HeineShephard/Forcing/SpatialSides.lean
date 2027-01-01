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

public import Papers.HeineShephard.Four.OnePolygon
public import Papers.HeineShephard.Five.PlanarRatios

/-!
# Vertex lower bounds in the original spatial realization

For any aspect ratio in (4.1), partial degrees force three planes.
After translation and diagonal normalization the measured quantities
are exact. Each normalized polygon is a linear image of its translated
spatial body, so the vertex estimate applies in the original frame.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Papers.HeineShephard.Comparison

open VolumePolynomials VolumePolynomials.PlanarInteraction VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner VolumePolynomials.HigherLift
open VolumePolynomials.SectionFour VolumePolynomials.PolytopeGeometry

variable {R u b ε d T : ℝ} {K : Fin 3 → Body 3}

private theorem planar_dimensions (hR : 1 < R) (hu : R ≤ u) (hb : 1 / 2 ≤ b)
    (hK : Realizes K (family R u b)) (i : Fin 3) : affineDimension (K i) = 2 := by
  have he : family R u b = mixedArray ![u, u, b, b, b * R, b, R + 1] := by
    apply coefficients_eq_of_evaluate_nonneg
    intro t _
    rw [evaluate_family, evaluate_mixedArray]
    simp [sevenTermValue]
    ring
  have hh (β : MultiIndex 3 3) (hβ : family R u b β ≠ 0) : partialExponent {i} β ≤ 2 := by
    have hex : ∃ j, termIndex 0 j = β := by
      by_contra! h
      exact hβ (by simp [he, mixedArray, h])
    obtain ⟨j, rfl⟩ := hex
    fin_cases j <;> fin_cases i <;> simp [partialExponent, termExponent]
  have hl : ∃ α, 0 < family R u b α ∧ partialExponent {i} α = 2 := by
    let j : Fin 7 := ![0, 2, 5] i
    refine ⟨termIndex 0 j, ?_, ?_⟩
    · rw [cubic_coefficient]
      fin_cases i <;> norm_num [j] <;> linarith
    · fin_cases i <;> simp [partialExponent, j, termExponent]
  simpa only [partialBodySum, Finset.sum_singleton] using
    degree_dimension_eq_of_support_bound hK {i} hh hl

private theorem scale_gain {m : ℕ} (ht : 0 < T) (hR : 1 < R) (hu : R ≤ u) (hb : 1 - ε ≤ b)
    (he : 0 < ε) (hs : (1 + 4 * R / (R - 1) ^ 2) * ε ≤ 1 / 2)
    (h₁ : 0 ≤ R - u * T) (h₂ : 0 ≤ 1 - b * T)
    (h₃ : ((R + 1) * (1 - T)) ^ 2 ≤ 4 * ((R - u * T) * (1 - b * T)))
    (h₄ : ((R + 1) * (1 - T)) ^ 2 ≤ 8 * m * (R - u * T) * (1 - b * T) * (1 - b * T)) :
    u - R ≤ 4 * (1 + 4 * R / (R - 1) ^ 2) ^ 2 * m * ε ^ 2 := by
  let L := 1 + 4 * R / (R - 1) ^ 2
  have hr := zero_lt_one.trans hR
  have ha : R - u * T ≤ R * (1 - T) := by
    linarith only [mul_le_mul_of_nonneg_right hu ht.le]
  have hl := nonneg_of_mul_nonneg_right (h₁.trans ha) hr
  have hb' : 1 - b * T ≤ 1 - T + ε := by
    linarith only [mul_le_mul_of_nonneg_right hb ht.le, mul_nonneg he.le hl]
  have hδ : 1 - T ≤ 4 * R / (R - 1) ^ 2 * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hR))]
    rcases hl.eq_or_lt with h | h
    · rw [← h, zero_mul]
      positivity
    apply le_of_mul_le_mul_right _ h
    have hi := mul_le_mul ha hb' h₂ (mul_nonneg hr.le hl)
    linarith only [h₃, hi]
  have hw : (R + 1) * (1 - T) ≤ (R - u * T) + 2 * m * (1 - b * T) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₄, sq_nonneg ((R - u * T) - 2 * m * (1 - b * T) ^ 2)]
  have he' : 1 - T + ε ≤ L * ε := by unfold L; linarith only [hδ]
  have hx := pow_le_pow_left₀ h₂ (hb'.trans he') 2
  have hy : 1 / 2 ≤ T := by linarith only [he'.trans hs, he]
  change u - R ≤ 4 * L ^ 2 * m * ε ^ 2
  linarith only [hl, hw, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu)]

private theorem box_bound {A B C : ConvexBody Plane} {m : ℕ} {J : ℝ} (hj : 0 < J)
    (hw : width B = 1) (hw' : width C = 1) (hh : height C = 1)
    (h : entries A B C J = ![u, u, b, b, b * R, b, R + 1])
    (hR : 1 < R) (hu : R ≤ u) (hb : 1 - ε ≤ b)
    (he : 0 < ε) (hs : (1 + 4 * R / (R - 1) ^ 2) * ε ≤ 1 / 2)
    (hm : ∃ X ∈ ({A, B, C} : Set (ConvexBody Plane)), IsFiniteHull (X : Set Plane) ∧
      ((X : Set Plane).extremePoints ℝ).ncard ≤ m) :
    u - R ≤ 4 * (1 + 4 * R / (R - 1) ^ 2) ^ 2 * m * ε ^ 2 := by
  have hr := zero_lt_one.trans hR
  have hu' := hr.trans_le hu
  have hb₀ : 0 < b := by linarith [show 0 ≤ 4 * R / (R - 1) ^ 2 * ε by positivity]
  have hy := congrFun h 0
  have ha := congrFun h 1
  have hx := congrFun h 2
  have hb' := congrFun h 3
  have hz := congrFun h 4
  have hc := congrFun h 5
  have hd := congrFun h 6
  simp only [entries, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw, hw', hh,
    mul_one] at hy ha hx hb' hz hc hd
  rw [ha] at hy
  rw [hb'] at hx
  rw [hc] at hz
  have hx' := mul_left_cancel₀ hb₀.ne' (hx.trans (mul_one b).symm)
  have hy' := mul_left_cancel₀ hu'.ne' (hy.trans (mul_one u).symm)
  have hz' := mul_left_cancel₀ hb₀.ne' hz
  have scale {x y : ℝ} (h : J * x = y) : x = y * J⁻¹ := by
    rw [← h]
    field_simp
  have ha' := scale ha
  have hb'' := scale hb'
  have hc' := scale hc
  have hd' := scale hd
  obtain ⟨_, h₃, h₄⟩ := one_polygon_bounds
    (by rw [ha']; positivity) (by rw [hb'']; positivity) (by rw [hc']; positivity) hw hy' hm
  have h₁ := area_le_width_mul_height A
  have h₂ := area_le_width_mul_height B
  rw [ha', hx', hz', one_mul] at h₁
  rw [hb'', hw, hy', one_mul] at h₂
  simp only [cornerLoss, deficit, hx', hy', hz', hw, hw', hh, ha', hb'', hc', hd', one_mul, mul_one,
    show 1 + R - (R + 1) * J⁻¹ = (R + 1) * (1 - J⁻¹) by ring] at h₃ h₄
  exact scale_gain (inv_pos.mpr hj) hR hu hb he hs (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) h₃ h₄

private theorem map_bound {X : Body 3} (hf : IsFiniteHull (X : Set (VolumePolynomials.Space 3)))
    (p : VolumePolynomials.Space 3) (f : VolumePolynomials.Space 3 →L[ℝ] Plane)
    (g : Plane →L[ℝ] Plane) :
    let A := mapBody g (mapBody f (translateBody p X))
    IsFiniteHull (A : Set Plane) ∧ ((A : Set Plane).extremePoints ℝ).ncard ≤
      ((X : Set (VolumePolynomials.Space 3)).extremePoints ℝ).ncard := by
  dsimp only
  rw [mapBody_comp, coe_mapBody]
  have h := isFiniteHull_translateBody hf p
  exact ⟨h.linear_image (g.comp f).toLinearMap,
    (affine_vertex_bound h (g.comp f).toLinearMap.toAffineMap).trans
      (translated_vertex_bound hf p)⟩

/-- A logarithmic vertex bound for each polygon in an arbitrary realization.
The other two sets may be nonpolytopal. -/
theorem spatial_vertices (hR : 1 < R) (hu : R ≤ u) (hb : 1 - ε ≤ b)
    (he : 0 < ε) (hs : (1 + 4 * R / (R - 1) ^ 2) * ε ≤ 1 / 2)
    (hgain : d * ε ^ 2 * Real.log (1 / ε) ≤ u - R)
    (hK : Realizes K (family R u b)) (i : Fin 3) :
    affineDimension (K i) = 2 ∧
      (IsFiniteHull (K i : Set (VolumePolynomials.Space 3)) →
        d / (4 * (1 + 4 * R / (R - 1) ^ 2) ^ 2) * Real.log (1 / ε) ≤
          ((K i : Set (VolumePolynomials.Space 3)).extremePoints ℝ).ncard) := by
  have hr := zero_lt_one.trans hR
  have hb' : 1 / 2 ≤ b := by linarith [show 0 ≤ 4 * R / (R - 1) ^ 2 * ε by positivity]
  have hdim := planar_dimensions hR hu hb' hK
  refine ⟨hdim i, ?_⟩
  intro hf
  choose p hp using fun j => (K j).nonempty
  let L (j : Fin 3) := translateBody (-p j) (K j)
  have hl : Planes L := by
    refine ⟨fun j => zero_mem_translateBody_neg (hp j), fun j => ?_⟩
    dsimp only [L]
    rw [linearHull_translate_eq_vectorSpan _ (hp j)]
    exact hdim j
  have hr : Realizes L (family R u b) := hK.translate (fun j => -p j)
  have hv : seven L = ![u, u, b, b, b * R, b, R + 1] := by
    funext j
    have hh := congrFun (hl.coefficients.symm.trans ((coefficientMap_realizes L).unique hr))
      (termIndex 0 j)
    rwa [mixedArray_index, cubic_coefficient] at hh
  have hpos : ∀ i, 1 / 3 ≤ seven L i := by
    intro j
    rw [hv]
    fin_cases j <;> norm_num <;> nlinarith
  have ht : linearHull (L 0) ⊓ linearHull (L 1) ⊓ linearHull (L 2) = ⊥ := by
    by_contra hn
    have h := hl.product_identity (hl.pair hpos) hn
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have h₁ : 0 < u := by linarith
    have h₂ : 0 < b := by linarith
    linarith only [h, mul_pos (mul_pos h₁ (sq_pos_of_pos h₂)) (sub_pos.mpr hR)]
  obtain ⟨f, g, k, J, hj, hj'⟩ := hl.coordinate_maps ht
  rw [hj'] at hv hpos
  obtain ⟨f', g', k', r, hr', hx, hy, hz, h⟩ := normalize_entries
    (fun j => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (hpos j)) hj
  let m := ((K i : Set (VolumePolynomials.Space 3)).extremePoints ℝ).ncard
  have hm : u - R ≤ 4 * (1 + 4 * R / (R - 1) ^ 2) ^ 2 * m * ε ^ 2 := by
    refine box_bound hr' hx hy hz (h.trans hv) hR hu hb he hs ?_
    fin_cases i
    · exact ⟨_, Or.inl rfl, map_bound hf (-p 0) f f'⟩
    · exact ⟨_, Or.inr (Or.inl rfl), map_bound hf (-p 1) g g'⟩
    · exact ⟨_, Or.inr (Or.inr rfl), map_bound hf (-p 2) k k'⟩
  change _ ≤ (m : ℝ)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  linarith only [hgain, hm]

end Papers.HeineShephard.Comparison

end

end
