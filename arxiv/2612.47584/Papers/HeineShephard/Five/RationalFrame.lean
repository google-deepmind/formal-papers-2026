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

public import Papers.HeineShephard.Five.RationalHull
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume

/-!
# Rational coordinates on pyramid bases

For a rational polytope in an affine hyperplane of height one, choose
a rational functional with the same restriction. Replacing a single
coordinate by this functional has nonzero rational determinant. The
remaining coordinates project injectively on the base.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials MeasureTheory Filter Set
open scoped Pointwise Topology

variable {d : ℕ}

private theorem normalized_functional {S : Set (Space d)} (h : RationalHull S)
    (u : Space d →L[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1) :
    ∃ a : Fin d → ℚ, ∀ x ∈ S, (∑ i, (a i : ℝ) * x i) = 1 := by
  obtain ⟨V, _, hv, rfl⟩ := h
  obtain ⟨f, hf⟩ := rational_approximations
  obtain ⟨k, hk⟩ := ((hf 1).eventually (lt_mem_nhds zero_lt_one)).exists
  have hn : (f k 1 : ℝ) ≠ 0 := ne_of_gt hk
  let a := fun i => f k (u (Pi.single i 1)) / f k 1
  have he (x : Space d) (hx : x ∈ V) : (∑ i, (a i : ℝ) * x i) = 1 := by
    have hu' := hu x (subset_convexHull ℝ _ hx)
    have hsum : (∑ i, x i • (Pi.single i (1 : ℝ) : Space d)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hu'' := congrArg u hsum
    rw [map_sum, hu'] at hu''
    calc
      _ = ∑ i, (f k (u (x i • Pi.single i 1)) : ℝ) / (f k 1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨q, hq⟩ := hv _ hx i
        rw [hq, map_smul, smul_eq_mul, ← Rat.smul_def q, map_smul]
        simp only [a, Rat.cast_div, smul_eq_mul, Rat.cast_mul]
        ring
      _ = _ := by
        rw [← Finset.sum_div, ← Rat.cast_sum, ← map_sum, hu'', div_self hn]
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨ι, _, w, z, _, hw, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [← hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm _ (w i), ← Finset.mul_sum, he _ (hz i), mul_one]

/-- Replace a coordinate by a linear form with rational coefficients. -/
def replaceRow (a : Fin d → ℚ) (i : Fin d) : Space d →ₗ[ℝ] Space d :=
  LinearMap.pi fun j =>
    if j = i then ∑ k, (a k : ℝ) • LinearMap.proj k else LinearMap.proj j

@[simp] theorem replaceRow_at (a : Fin d → ℚ) (i : Fin d) (x : Space d) :
    replaceRow a i x i = ∑ k, (a k : ℝ) * x k := by
  simp [replaceRow, LinearMap.sum_apply]

theorem replaceRow_other (a : Fin d → ℚ) {i j : Fin d} (h : j ≠ i) (x : Space d) :
    replaceRow a i x j = x j := by simp [replaceRow, h]

theorem replaceRow_det (a : Fin d → ℚ) {i : Fin d} (hi : a i ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ |LinearMap.det (replaceRow a i)| = q := by
  have hker : LinearMap.ker (replaceRow a i) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz (j : Fin d) (hj : j ≠ i) : x j = 0 :=
      (replaceRow_other a hj x).symm.trans (congrFun hx j)
    ext j
    by_cases h : j = i
    · subst j
      have hh := congrFun hx i
      rw [replaceRow_at, Finset.sum_eq_single i (fun j _ hj => by rw [hz _ hj, mul_zero])
        (by simp)] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hi)
    · exact hz _ h
  have hn : LinearMap.det (replaceRow a i) ≠ 0 :=
    fun h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h hker
  let M : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.of fun j k => if j = i then a k else if j = k then 1 else 0
  have hm : LinearMap.toMatrix' (replaceRow a i) = (algebraMap ℚ ℝ).mapMatrix M := by
    ext j k
    rw [LinearMap.toMatrix'_apply]
    change replaceRow a i (Pi.single k 1) j = ((M j k : ℚ) : ℝ)
    by_cases h : j = i
    · subst j
      simp [M, Pi.single_apply]
    · rw [replaceRow_other _ h]
      by_cases h' : j = k
      · subst k
        simp [M, h]
      · simp [M, h, h']
  have he : LinearMap.det (replaceRow a i) = (M.det : ℝ) := by
    rw [← LinearMap.det_toMatrix', hm, ← RingHom.map_det]
    rfl
  refine ⟨|M.det|, abs_pos.mpr ?_, by rw [he, Rat.cast_abs]⟩
  exact fun h => hn (by rw [he, h, Rat.cast_zero])

/-- Split off one coordinate, preserving product Lebesgue measure. -/
def splitAxis (i : Fin (d + 1)) : Space (d + 1) ≃ₗ[ℝ] ℝ × Space d where
  toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitAxis_preserving (i : Fin (d + 1)) :
    MeasurePreserving (splitAxis i) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i

/-- A rational pyramid has volume a rational multiple of the volume
of a rational base of lower ambient dimension. -/
theorem RationalHull.radial {S : Set (Space (d + 1))} (h : RationalHull S) (hne : S.Nonempty)
    (u : Space (d + 1) →L[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1) :
    ∃ (B : Set (Space d)) (r : ℚ), RationalHull B ∧ B.Nonempty ∧
      volume.real (PyramidVolume.radialHull S) = (r : ℝ) * volume.real B := by
  obtain ⟨a, ha⟩ := normalized_functional h u hu
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hz
    obtain ⟨x, hx⟩ := hne
    simpa [hz] using ha x hx
  obtain ⟨q, hq, hdet⟩ := replaceRow_det a hi
  let T := replaceRow a i
  let U := (splitAxis i).toContinuousLinearEquiv
  let L : Space (d + 1) →ₗ[ℝ] Space d := LinearMap.pi fun j => LinearMap.proj (i.succAbove j)
  have he (x : Space (d + 1)) : (U (T x)).2 = L x := by
    ext j
    exact replaceRow_other _ (Fin.succAbove_ne i j) x
  have hm : Prod.snd '' (U '' (T '' S)) = L '' S := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => he x
  have hp (x : Space (d + 1)) (hx : x ∈ T '' S) : (U x).1 = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (replaceRow_at a i y).trans (ha y hy)
  have hvol := PyramidVolume.realVolume_radialHull_of_frame U (splitAxis_preserving i)
    (h.finite.isCompact.image T.continuous_of_finiteDimensional) hp
  rw [hm, ← PyramidVolume.image_radialHull] at hvol
  have htr := congrArg ENNReal.toReal
    (Measure.addHaar_image_linearMap volume T (PyramidVolume.radialHull S))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  change volume.real (T '' PyramidVolume.radialHull S) =
    |LinearMap.det T| * volume.real (PyramidVolume.radialHull S) at htr
  rw [htr, hdet, Module.finrank_pi, Fintype.card_fin, abs_one] at hvol
  refine ⟨L '' S, 1 / (d + 1) / q, h.image L (fun _ hx j => hx (i.succAbove j)),
    hne.image L, ?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)
  rw [hvol]
  push_cast
  field_simp

end Papers.HeineShephard.Comparison

end
