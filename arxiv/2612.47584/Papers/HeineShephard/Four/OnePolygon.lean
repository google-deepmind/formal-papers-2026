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

public import Papers.HeineShephard.Four.VertexCount
public import Papers.HeineShephard.VolumePolynomial.NormalizedThreshold

/-!
# A single polygon in a triple of arbitrary convex sets

Keep every polygon fixed while approximating the remaining sets.
The squared mixed loss has two simultaneous bounds. One comes from
the unit widths of the middle set, the other from the vertex count
of any one of the polygons.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges PolytopeGeometry

variable {A B C : ConvexBody Plane} {m : ℕ}

private theorem edge_approximation (hA : 0 < volume.real (A : Set Plane)) :
    ∃ P : ℕ → ConvexBody Plane, Tendsto P atTop (𝓝 A) ∧
      ∀ᶠ n in atTop, width (P n) = width A ∧ height (P n) = height A ∧
        ∃ k : ℕ, (IsFiniteHull (A : Set Plane) → k ≤ ((A : Set Plane).extremePoints ℝ).ncard) ∧
          ∃ a : Fin k → Plane, Represents (P n) a := by
  by_cases hf : IsFiniteHull (A : Set Plane)
  · obtain ⟨k, hk, a, ha⟩ := representation_of_vertices hf hA
    exact ⟨fun _ => A, tendsto_const_nhds, Eventually.of_forall
      fun _ => ⟨rfl, rfl, k, fun _ => hk, a, ha⟩⟩
  have hp (n : ℕ) := exists_inscribed_polygon_preserving_axes A
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose P hP _ hw hh hd using hp
  have ht : Tendsto P atTop (𝓝 A) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨P, ht, ?_⟩
  have hv := (continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp ht
  filter_upwards [hv.eventually (Ioi_mem_nhds hA)] with n hn
  obtain ⟨k, a, ha⟩ := exists_representation (P n) (hP n) hn
  exact ⟨hw n, hh n, k, fun h => (hf h).elim, a, ha⟩

private theorem deficit_limit {P : ℕ → ConvexBody Plane} (h : Tendsto P atTop (𝓝 A)) :
    Tendsto (fun n => deficit (P n)) atTop (𝓝 (deficit A)) :=
  ((continuous_width.continuousAt.tendsto.comp h).mul
    (continuous_height.continuousAt.tendsto.comp h)).sub
    ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp h)

private theorem loss_limit {P Q S : ℕ → ConvexBody Plane}
    (hp : Tendsto P atTop (𝓝 A)) (hq : Tendsto Q atTop (𝓝 B)) (hs : Tendsto S atTop (𝓝 C)) :
    Tendsto (fun n => cornerLoss (P n) (Q n) (S n)) atTop (𝓝 (cornerLoss A B C)) := by
  have ht : Tendsto (fun n => ![P n, Q n, S n]) atTop (𝓝 ![A, B, C]) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa using hp
    · simpa using hq
    · simpa using hs
  have hu : Tendsto (fun n => triple (P n) (Q n) (S n)) atTop (𝓝 (triple A B C)) := by
    simpa [Function.comp_def] using continuous_triple_tuple.continuousAt.tendsto.comp ht
  have h₁ := (continuous_width.continuousAt.tendsto.comp hp).mul
    ((continuous_width.continuousAt.tendsto.comp hq).mul
      (continuous_height.continuousAt.tendsto.comp hs))
  have h₂ := (continuous_height.continuousAt.tendsto.comp hp).mul
    ((continuous_height.continuousAt.tendsto.comp hq).mul
      (continuous_width.continuousAt.tendsto.comp hs))
  simpa only [cornerLoss, Function.comp_apply] using
    (h₁.add h₂).sub ((tendsto_const_nhds (x := (6 : ℝ))).mul hu)

/-- The vertex estimate survives when the other two sets have curved boundaries. -/
theorem one_polygon_bounds
    (ha : 0 < volume.real (A : Set Plane)) (hb : 0 < volume.real (B : Set Plane))
    (hc : 0 < volume.real (C : Set Plane)) (hw : width B = 1) (hh : height B = 1)
    (hm : ∃ X ∈ ({A, B, C} : Set (ConvexBody Plane)), IsFiniteHull (X : Set Plane) ∧
      ((X : Set Plane).extremePoints ℝ).ncard ≤ m) :
    0 ≤ cornerLoss A B C ∧
      cornerLoss A B C ^ 2 ≤ 4 * (deficit A * deficit C) ∧
      cornerLoss A B C ^ 2 ≤ 8 * m * deficit A * deficit B * deficit C := by
  obtain ⟨P, hp, hp'⟩ := edge_approximation ha
  obtain ⟨Q, hq, hq'⟩ := edge_approximation hb
  obtain ⟨S, hs, hs'⟩ := edge_approximation hc
  have h : ∀ᶠ n in atTop,
      0 ≤ cornerLoss (P n) (Q n) (S n) ∧
      cornerLoss (P n) (Q n) (S n) ^ 2 ≤ 4 * (deficit (P n) * deficit (S n)) ∧
      cornerLoss (P n) (Q n) (S n) ^ 2 ≤ 8 * m * deficit (P n) * deficit (Q n) * deficit (S n) := by
    filter_upwards [hp', hq', hs'] with n hn hn' hn''
    obtain ⟨_, _, i, hi, a, ha⟩ := hn
    obtain ⟨h₁, h₂, j, hj, b, hb⟩ := hn'
    obtain ⟨_, _, k, hk, c, hc⟩ := hn''
    have hl := cornerLoss_nonneg ha hb hc
    have hx := deficit_nonneg ha
    have hy := deficit_nonneg hb
    have hz := deficit_nonneg hc
    refine ⟨hl, ?_, ?_⟩
    · have h' := (corner_contraction ha hb hc).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      rw [h₁, h₂, hw, hh, one_mul, Real.sqrt_one, mul_one] at h'
      have hsq := pow_le_pow_left₀ hl h' 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hz)] at hsq
      norm_num at hsq
      exact hsq
    · have hm' : min i (min j k) ≤ m := by
        obtain ⟨X, hX, hf, he⟩ := hm
        rcases hX with rfl | rfl | hX
        · exact (min_le_left _ _).trans ((hi hf).trans he)
        · exact (min_le_right _ _).trans ((min_le_left _ _).trans ((hj hf).trans he))
        · rw [mem_singleton_iff] at hX
          subst X
          exact (min_le_right _ _).trans ((min_le_right _ _).trans ((hk hf).trans he))
      have h' := cornerLoss_sq_sides ha hb hc
      simp only [Fintype.card_fin] at h'
      exact h'.trans (by gcongr)
  have ht := loss_limit hp hq hs
  exact ⟨ge_of_tendsto ht (h.mono fun _ he => he.1),
    le_of_tendsto_of_tendsto (ht.pow 2)
      (tendsto_const_nhds.mul ((deficit_limit hp).mul (deficit_limit hs)))
      (h.mono fun _ he => he.2.1),
    le_of_tendsto_of_tendsto (ht.pow 2)
      (((tendsto_const_nhds.mul (deficit_limit hp)).mul (deficit_limit hq)).mul
        (deficit_limit hs)) (h.mono fun _ he => he.2.2)⟩

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
