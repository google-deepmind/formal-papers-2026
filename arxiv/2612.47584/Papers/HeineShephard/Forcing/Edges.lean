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

public import PaperLib.Geometry.Convex.SupportFunction
public import Papers.HeineShephard.Forcing.Nonpolytopal

/-!
# The exposed edges forced by (6.6)

The square of the shear has operator norm at most three in the maximum
norm, so two substitutions in (6.6) give a contraction with factor 3/4.
This determines the entire planar summand up to translation and a shear.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear
open MixedVolume.IndexedSeries MixedVolume.SeriesSupport
open scoped Pointwise

variable {K L J : K2} {v w : P2}

private theorem shear_norm (f : L2) (hf : ‖f‖ ≤ 1) : ‖(f.comp R).comp R‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  refine (f.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans ?_)
  change ‖R (R x)‖ ≤ 3 * ‖x‖
  rw [R_apply, R_apply, Prod.norm_def, Prod.norm_def]
  have hx : ‖x.1‖ ≤ max ‖x.1‖ ‖x.2‖ := le_max_left _ _
  have hy : ‖x.2‖ ≤ max ‖x.1‖ ‖x.2‖ := le_max_right _ _
  exact max_le (by linarith [norm_add_le x.1 x.2, norm_add_le (x.1 + x.2) x.2])
    (by linarith [norm_nonneg x.2])

private theorem unique_fixed_point
    (hk : J + shear K = translateBody v (K + K))
    (hl : J + shear L = translateBody v (L + L)) : K = L := by
  have he (f : L2) : support K (f.comp R) - support L (f.comp R) =
      2 * (support K f - support L f) := by
    have h₁ := congrArg (fun P => support P f) hk
    have h₂ := congrArg (fun P => support P f) hl
    simp only [BodySupport.support_add, shear, support_map, support_translate] at h₁ h₂
    linarith
  have hd : dist K L ≤ 3 / 4 * dist K L := by
    conv_lhs => rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
    refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hnorm : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    have hu := mul_le_mul_of_nonneg_right (shear_norm f hnorm)
      (dist_nonneg (x := K) (y := L))
    have h₁ := support_le_add_norm_mul_dist K L ((f.comp R).comp R)
    have h₂ := support_le_add_norm_mul_dist L K ((f.comp R).comp R)
    rw [dist_comm L K] at h₂
    dsimp only
    rw [ConvexBody.supportFun_def, ConvexBody.supportFun_def]
    change |support K f - support L f| ≤ _
    exact abs_le.mpr ⟨by linarith [he f, he (f.comp R)], by linarith [he f, he (f.comp R)]⟩
  exact dist_le_zero.mp (by linarith)

/-- In (6.6), fixing `J` determines `K` up to translation. -/
theorem shear_unique (hk : J + shear K = translateBody v (K + K))
    (hl : J + shear L = translateBody w (L + L)) :
    K = translateBody (R (w - v)) L := by
  let a := R (w - v)
  have he : R a + w = v + (a + a) := by ext <;> simp [a] <;> ring
  apply unique_fixed_point hk
  change J + mapBody R (translateBody a L) =
    translateBody v (translateBody a L + translateBody a L)
  rw [mapBody_translate, translateBody_add, translateBody_translate,
    show J + translateBody (R a) (mapBody R L) =
      translateBody (R a) (J + shear L) by
        simpa [shear] using translateBody_add 0 (R a) J (mapBody R L),
    hl, translateBody_translate, he]

private theorem segment_of_zero_area (hh : ht J = 1) (hj : polar J J = 0) :
    ∃ (a : ℝ) (b : P2), J = translateBody b (bar (a, 1)) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_breadth J yAxis
  have hy : p.2 - q.2 = 1 := hpq.trans hh
  have he : p - q = (p.1 - q.1, 1) := Prod.ext rfl hy
  refine ⟨p.1 - q.1, (1 / 2 : ℝ) • (p + q), ?_⟩
  apply ConvexBody.ext
  apply Set.Subset.antisymm _ (by rw [← he]; exact bar_inside hp hq)
  intro x hx
  have hb := (polar_endpoint hp hq J).trans_eq hj
  rw [he] at hb
  have h₁ := (sub_le_breadth J _ hx hq).trans hb
  have h₂ := (sub_le_breadth J _ hq hx).trans hb
  simp only [detDir_apply, one_mul] at h₁ h₂
  have hu : x.2 - q.2 ≤ 1 := (sub_le_breadth J yAxis hx hq).trans_eq hh
  have hl : p.2 - x.2 ≤ 1 := (sub_le_breadth J yAxis hp hx).trans_eq hh
  rw [coe_translateBody]
  let t := x.2 - (p.2 + q.2) / 2
  refine ⟨t • (p.1 - q.1, (1 : ℝ)), bar_mem.mpr ⟨t, ?_, rfl⟩, ?_⟩
  · unfold t
    constructor <;> linarith
  dsimp only
  rw [vadd_eq_add]
  ext <;> simp [t]
  · nlinarith only [h₁, h₂, congrArg ((p.1 - q.1) * ·) hy]
  · ring

private theorem tilted_equation (a : ℝ) (b : P2) :
    translateBody b (bar (a, 1)) + shear (mapBody (tilt a 1) Z) =
      translateBody b (mapBody (tilt a 1) Z + mapBody (tilt a 1) Z) := by
  have ht : (tilt a 1).comp R = R.comp (tilt a 1) := by
    apply ContinuousLinearMap.ext
    intro x
    ext <;> simp
    ring
  rw [← mapBody_add, series_equation, mapBody_add, E, bar_map, shear, shear, mapBody_comp,
    mapBody_comp, ht, show tilt a 1 (0, 1) = (a, 1) by simp]
  simpa using translateBody_add b 0 (bar (a, 1)) (mapBody (R.comp (tilt a 1)) Z)

/-- A full-height solution with a zero-area extra body is a shear of the
geometric series, up to translation. The extra body is nonhorizontal. -/
theorem shear_model (hh : ht K = 1) (hj : polar J J = 0)
    (hk : J + shear K = translateBody v (K + K)) :
    ∃ (a : ℝ) (b c : P2), J = translateBody b (bar (a, 1)) ∧
      K = translateBody c (mapBody (tilt a 1) Z) := by
  have hh' : ht J = 1 := by
    have he := congrArg ht hk
    have ht (x : P2) (P : K2) : ht (translateBody x P) = ht P := breadth_translate _ _ _
    rw [ht, ht_add, ht_add, shear, R, ht_tilt, abs_one, one_mul, hh] at he
    linarith
  obtain ⟨a, b, he⟩ := segment_of_zero_area hh' hj
  subst J
  exact ⟨a, b, _, rfl, shear_unique hk (tilted_equation a b)⟩

/-- Translating a body translates its whole exposed face. -/
theorem exposed_translate (l : L2) (K : K2) (v : P2) :
    l.toExposed (translateBody v K : Set P2) = v +ᵥ l.toExposed (K : Set P2) := by
  rw [coe_translateBody]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    intro z hz
    simpa [vadd_eq_add] using h (v +ᵥ z) ⟨z, hz, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa [vadd_eq_add] using h z hz

/-- The exposed edge at slope `a + j` has vertical length `2^(-j-1)`. -/
theorem series_edges (a : ℝ) (v : P2) (j : ℕ) :
    ∃ b : P2, (xAxis - (a + j) • yAxis).toExposed
      (translateBody v (mapBody (tilt a 1) Z) : Set P2) =
        (translateBody b (bar (((1 / 2 : ℝ) ^ (j + 1)) • (a + j, (1 : ℝ)))) : Set P2) := by
  let l := xAxis - (a + j) • yAxis
  let u (i : ℕ) := tilt a 1 (term i)
  have he (i : ℕ) : u i = ((1 / 2 : ℝ) ^ (i + 1)) • (a + i, (1 : ℝ)) := by
    simp [u, term, add_comm]
    ring
  have hf (i : ℕ) : l (u i) = ((1 / 2 : ℝ) ^ (i + 1)) * (i - (j : ℝ)) := by
    rw [he, map_smul, smul_eq_mul]
    simp [l]
  have hne (i : ℕ) (hi : i ≠ j) : l (u i) ≠ 0 := by
    rw [hf]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast hi))
  obtain ⟨b, hb⟩ := exposed_face_eq_centered_segment l u
    (summable_norm_linear_image (tilt a 1) term term_summable) j (by rw [hf]; simp) hne
  refine ⟨v + b, ?_⟩
  rw [exposed_translate, ← he j, Z, map_segmentSeriesBody]
  change v +ᵥ l.toExposed (segmentSeries u) = _
  rw [hb, coe_translateBody, add_vadd]
  congr 1
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, bar_mem.mpr ⟨t, t.property, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := bar_mem.mp hy
    exact ⟨⟨t, ht⟩, rfl⟩

/-- For every realization of (6.5), the two normalized planar copies have
exposed edges in every direction `(a + j, 1)` for a single real `a`. -/
theorem forced_edges {X : Fin 5 → Body 3} (h : Realizes X (fun α => (fiveCubic α : ℝ))) :
    ∃ (K : K2) (a : ℝ), Equivalent ((X ∘ five.symm) ∘ some) (marked K 1 1) ∧
      ∀ j : ℕ, ∃ b : P2, (xAxis - (a + j) • yAxis).toExposed (K : Set P2) =
        (translateBody b (bar (((1 / 2 : ℝ) ^ (j + 1)) • (a + j, (1 : ℝ)))) : Set P2) := by
  rw [five_cast] at h
  obtain ⟨T, K, J, v, hd, ht, _, hj, hh, hk⟩ :=
    projection_frame (X := X ∘ five.symm) (cubic_recovers five five_table_symmetric h)
  obtain ⟨a, _, c, _, he⟩ := shear_model hh hj hk
  exact ⟨K, a, ⟨T, hd, ht⟩, by rw [he]; exact series_edges a c⟩

end Papers.HeineShephard.Arithmetic.Forcing
end
