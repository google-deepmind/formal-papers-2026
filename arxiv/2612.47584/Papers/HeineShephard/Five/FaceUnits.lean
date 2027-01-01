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

public import Papers.HeineShephard.Five.Flags

/-!
# The volume unit at the end of a flag

Successive projections onto kernels need not be orthogonal. On the direction
space of the last face they give an injective map. Its volume factor is fixed,
independent of the test polytope, and can be absorbed into the normal. If
the dimension drops, the corresponding projected volume vanishes.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Fan.Face

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d : ℕ} {Q : Fan d}
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {F : Q.Face} {T : Space d →L[ℝ] E}

/-- A dimension mismatch forces a vanishing term at the end of the flag. -/
theorem projected_zero (hi : Set.InjOn T F.directions)
    (hd : finrank ℝ F.directions ≠ finrank ℝ E) {P : Body d} (hP : Q.IsTest P) :
    μ.real (F.projected T P : Set E) = 0 := by
  let f : F.directions →ₗ[ℝ] E := T.toLinearMap.comp F.directions.subtype
  have hf : Function.Injective f := fun x y h => Subtype.ext (hi x.property y.property h)
  suffices μ (F.projected T P : Set E) = 0 by rw [measureReal_def, this, ENNReal.toReal_zero]
  by_contra hn
  have he := ((F.projected T P).convex.addHaar_pos_iff_affineSpan_eq_top
    (μ := μ)).mp (pos_iff_ne_zero.mpr hn)
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (F.projected T P).nonempty] at he
  have hle : vectorSpan ℝ (F.projected T P : Set E) ≤ LinearMap.range f := by
    change vectorSpan ℝ (T.toLinearMap.toAffineMap '' (F.part P : Set (Space d))) ≤ _
    rw [← AffineMap.map_vectorSpan, LinearMap.toAffineMap_linear]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, F.test_directions hP F.normal_exposes hx⟩, rfl⟩
  have hs : Function.Surjective f :=
    LinearMap.range_eq_top.mp (top_unique (he ▸ hle))
  exact hd (LinearEquiv.ofBijective f ⟨hf, hs⟩).finrank_eq

/-- All tests use the same positive change of volume units. The argument
also applies in dimension zero. -/
theorem projected_volume (hi : Set.InjOn T F.directions)
    (hd : finrank ℝ F.directions = finrank ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Body d, Q.IsTest P →
      μ.real (F.projected T P : Set E) = c * F.faceVolume P := by
  let f : F.directions →ₗ[ℝ] E := T.toLinearMap.comp F.directions.subtype
  have hf : Function.Injective f := fun x y h => Subtype.ext (hi x.property y.property h)
  let e := LinearEquiv.ofBijective f
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hf⟩
  let g := LinearEquiv.ofBijective (F.chart.toLinearMap.comp F.directions.subtype) F.chart_bijective
  let U := (e.symm.trans g).toContinuousLinearEquiv
  have hU (x : Space d) (hx : x ∈ F.directions) : U (T x) = F.chart x := by
    change g (e.symm (e ⟨x, hx⟩)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  let : MeasureSpace E := ⟨μ⟩
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure μ)
  refine ⟨LinearFrame.volumeFactor U, LinearFrame.volumeFactor_pos U, ?_⟩
  intro P hP
  obtain ⟨p, hp⟩ := (F.part P).nonempty
  let b := U (T p) - F.chart p
  have hu (x : Space d) (hx : x ∈ F.part P) : U (T x) = b + F.chart x := by
    have hh := hU (x - p) (F.test_directions hP F.normal_exposes (vsub_mem_vectorSpan ℝ hx hp))
    rw [map_sub, map_sub, map_sub] at hh
    unfold b
    rw [sub_eq_iff_eq_add.mp hh]
    abel
  have him : U '' (F.projected T P : Set E) =
      b +ᵥ (F.chart '' (F.part P : Set (Space d))) := by
    change U '' (T '' (F.part P : Set (Space d))) = _
    rw [Set.image_image, ← Set.image_vadd, Set.image_image]
    exact Set.image_congr hu
  change volume.real (F.projected T P : Set E) = _
  rw [LinearFrame.realVolume_eq_factor_mul_image U, him]
  simp only [measureReal_def, measure_vadd]
  rfl

end Papers.HeineShephard.Comparison.Fan.Face

end
