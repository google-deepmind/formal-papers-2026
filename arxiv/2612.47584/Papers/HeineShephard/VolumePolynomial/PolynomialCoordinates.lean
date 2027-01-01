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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame

namespace Papers.HeineShephard

@[expose] public section FiberGrowth

noncomputable section

/-!
# Volume growth along a fixed subspace

An embedded `k`-dimensional summand changes only the fibers. Fubini gives
upper growth of order `t^k`, and the contained translate in each nonempty
fiber gives a matching lower bound whenever the summand and quotient
projection have positive volume. Both bounds are literal measure bounds.
-/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.FiberGrowth

open ConvexFibers FiberVolume

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Projection to the second factor as a convex body. -/
def projectionBody (C : ConvexBody (E × U)) : ConvexBody U :=
  mapBody (ContinuousLinearMap.snd ℝ E U) C

theorem coe_projectionBody (C : ConvexBody (E × U)) :
    (projectionBody C : Set U) = projection C := rfl

theorem embedded_sum_fiber (A : ConvexBody E) (C : ConvexBody (E × U)) (y : U) :
    fiberSet (embedBody A + C) y = (A : Set E) + fiberSet C y := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, ⟨b, z⟩, hbz, heq⟩
    have hz : z = y := by simpa using congrArg Prod.snd heq
    subst z
    exact ⟨a, ha, b, hbz, congrArg Prod.fst heq⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, 0), ⟨a, ha, rfl⟩, (b, y), hb, Prod.ext hab (zero_add _)⟩

theorem embedded_sum_fiber_of_notMem (A : ConvexBody E) (C : ConvexBody (E × U))
    {y : U} (hy : y ∉ projection C) : fiberSet (embedBody A + C) y = ∅ := by
  have he : fiberSet C y = ∅ := Set.not_nonempty_iff_eq_empty.mp
    (fun h => hy ((fiberSet_nonempty_iff C y).mp h))
  rw [embedded_sum_fiber, he, Set.add_empty]

theorem embedded_sum_fiber_of_mem (A : ConvexBody E) (C : ConvexBody (E × U))
    {y : U} (hy : y ∈ projection C) :
    fiberSet (embedBody A + C) y = (A + fiberBody C y : ConvexBody E) := by
  rw [embedded_sum_fiber, ConvexBody.coe_add, coe_fiberBody C hy]

theorem map_snd_embedBody (A : ConvexBody E) :
    mapBody (ContinuousLinearMap.snd ℝ E U) (embedBody A) = 0 := by
  apply ConvexBody.ext
  ext y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rfl
  · intro hy
    have hy0 : y = 0 := hy
    subst y
    obtain ⟨a, ha⟩ := A.nonempty
    exact ⟨(a, 0), ⟨a, ha, rfl⟩, rfl⟩

section Coordinates

variable {k q : ℕ}

theorem upper_bound (A : Body k) (C : ConvexBody (Space k × Space q))
    {t : ℝ} (ht : 1 ≤ t) :
    volume.real ((embedBody (t • A) +
      C : ConvexBody (Space k × Space q)) : Set (Space k × Space q)) ≤
      t ^ k * volume.real ((embedBody A +
        C : ConvexBody (Space k × Space q)) : Set (Space k × Space q)) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hpoint (y : Space q) :
      volume.real (fiberSet (embedBody (t • A) + C) y) ≤
        t ^ k * volume.real (fiberSet (embedBody A + C) y) := by
    by_cases hy : y ∈ projection C
    · rw [embedded_sum_fiber_of_mem _ _ hy, embedded_sum_fiber_of_mem _ _ hy]
      have hw : ∀ i : Fin 2, 0 ≤ (![t, 1] : Fin 2 → ℝ) i := by
        intro i
        fin_cases i <;> first | exact ht0 | exact zero_le_one
      have hb : ∀ i : Fin 2, (![t, 1] : Fin 2 → ℝ) i ≤ t := by
        intro i
        fin_cases i <;> first | exact le_rfl | exact ht
      have h := volumeFunction_le (![A, fiberBody C y] : Fin 2 → Body k) ![t, 1] hw ht0 hb
      simpa only [volumeFunction, weightedSum, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, bodyVolume] using h
    · rw [embedded_sum_fiber_of_notMem _ _ hy, embedded_sum_fiber_of_notMem _ _ hy,
        measureReal_empty, mul_zero]
  rw [realVolume_eq_integral_fibers, realVolume_eq_integral_fibers, ← integral_const_mul]
  exact integral_mono (integrable_fiber_realVolume _)
    ((integrable_fiber_realVolume _).const_mul _) hpoint

theorem lower_bound (A : Body k) (C : ConvexBody (Space k × Space q))
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * bodyVolume A * bodyVolume (projectionBody C) ≤
      volume.real ((embedBody (t • A) +
        C : ConvexBody (Space k × Space q)) : Set (Space k × Space q)) := by
  let g : Space q → ℝ := (projection C).indicator (fun _ => t ^ k * bodyVolume A)
  have hg : Integrable g :=
    (integrableOn_const (projection_compact C).measure_ne_top).integrable_indicator
      (projection_compact C).measurableSet
  have hpoint (y : Space q) : g y ≤ volume.real (fiberSet (embedBody (t • A) + C) y) := by
    by_cases hy : y ∈ projection C
    · dsimp only [g]
      rw [Set.indicator_of_mem hy, embedded_sum_fiber_of_mem _ _ hy]
      obtain ⟨p, hp⟩ := (fiberBody C y).nonempty
      have hsub : translateBody p (t • A) ≤ t • A + fiberBody C y := by
        rintro x ⟨u, hu, v, hv, rfl⟩
        have hup : u = p := hu
        subst u
        exact ⟨v, hv, p, hp, add_comm _ _⟩
      have h := bodyVolume_mono hsub
      rwa [bodyVolume_translate, bodyVolume_smul _ ht] at h
    · dsimp only [g]
      rw [Set.indicator_of_notMem hy, embedded_sum_fiber_of_notMem _ _ hy, measureReal_empty]
  have hgint : (∫ y : Space q, g y) = t ^ k * bodyVolume A * bodyVolume (projectionBody C) := by
    dsimp only [g]
    rw [integral_indicator (projection_compact C).measurableSet, setIntegral_const]
    simp only [smul_eq_mul, bodyVolume, coe_projectionBody]
    ring
  rw [realVolume_eq_integral_fibers, ← hgint]
  exact integral_mono hg (integrable_fiber_realVolume _) hpoint

end Coordinates
end VolumePolynomials.FiberGrowth

end
end FiberGrowth

@[expose] public section BodySubspaceCoordinates

noncomputable section

/-! Coordinates adapted to the actual linear hull of a convex body.
The coordinate factors are finite real coordinate spaces with their actual
Lebesgue measures. Complement and basis choices construct an equivalence;
they are not geometric hypotheses added to a realization theorem. -/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SubspaceCoordinates

open FiberGrowth FiberVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Coordinates in the two complementary subspaces obtained from their finite bases. -/
def frame (H U : Submodule ℝ E) (hHU : IsCompl H U) :
    E ≃L[ℝ] (Space (finrank ℝ H) × Space (finrank ℝ U)) :=
  ((H.prodEquivOfIsCompl U hHU).symm.trans
    ((Module.finBasis ℝ H).equivFun.prodCongr
      (Module.finBasis ℝ U).equivFun)).toContinuousLinearEquiv

theorem frame_on_left (H U : Submodule ℝ E) (hHU : IsCompl H U) (x : H) :
    frame H U hHU (x : E) = ((Module.finBasis ℝ H).equivFun x, 0) := by
  change ((Module.finBasis ℝ H).equivFun ((H.prodEquivOfIsCompl U hHU).symm (x : E)).1,
    (Module.finBasis ℝ U).equivFun ((H.prodEquivOfIsCompl U hHU).symm (x : E)).2) = _
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp only [map_zero]

theorem frame_on_right (H U : Submodule ℝ E) (hHU : IsCompl H U) (x : U) :
    frame H U hHU (x : E) = (0, (Module.finBasis ℝ U).equivFun x) := by
  change ((Module.finBasis ℝ H).equivFun ((H.prodEquivOfIsCompl U hHU).symm (x : E)).1,
    (Module.finBasis ℝ U).equivFun ((H.prodEquivOfIsCompl U hHU).symm (x : E)).2) = _
  rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
  simp only [map_zero]

/-- First-coordinate image of the body after the complementary-space decomposition. -/
def coordinateBody (H U : Submodule ℝ E) (hHU : IsCompl H U) (K : ConvexBody E) :
    Body (finrank ℝ H) :=
  mapBody (ContinuousLinearMap.fst ℝ (Space (finrank ℝ H)) (Space (finrank ℝ U)))
    (mapBody (frame H U hHU).toContinuousLinearMap K)

theorem frame_body_eq_embed (H U : Submodule ℝ E) (hHU : IsCompl H U)
    (K : ConvexBody E) (hKH : (K : Set E) ⊆ H) :
    mapBody (frame H U hHU).toContinuousLinearMap K = embedBody (coordinateBody H U hHU K) := by
  have hz (x : E) (hx : x ∈ K) : (frame H U hHU x).2 = 0 := by
    have h := frame_on_left H U hHU ⟨x, hKH hx⟩
    exact congrArg Prod.snd h
  apply ConvexBody.ext
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(frame H U hHU x).1, ⟨frame H U hHU x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    exact Prod.ext rfl (hz x hx).symm
  · rintro ⟨y, ⟨_, ⟨x, hx, rfl⟩, hxy⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    exact Prod.ext hxy (hz x hx)

omit [FiniteDimensional ℝ E] in
theorem linearHull_mapBody {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (K : ConvexBody E) :
    linearHull (mapBody f K) = (linearHull K).map f.toLinearMap :=
  (Submodule.map_span f.toLinearMap (K : Set E)).symm

omit [FiniteDimensional ℝ E] in
theorem linearHull_map_eq_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (hf : Function.Surjective f) (K : ConvexBody E)
    (hK : linearHull K = ⊤) : linearHull (mapBody f K) = ⊤ := by
  rw [linearHull_mapBody, hK, Submodule.map_top, LinearMap.range_eq_top.mpr hf]

theorem coordinateBody_span_top (H U : Submodule ℝ E) (hHU : IsCompl H U)
    (K : ConvexBody E) (hKH : linearHull K = H) :
    linearHull (coordinateBody H U hHU K) = ⊤ := by
  rw [coordinateBody, linearHull_mapBody, linearHull_mapBody, ← Submodule.map_comp, hKH]
  apply top_unique
  intro y _
  let x : H := (Module.finBasis ℝ H).equivFun.symm y
  refine ⟨(x : E), x.property, ?_⟩
  change (frame H U hHU (x : E)).1 = y
  rw [frame_on_left]
  exact (Module.finBasis ℝ H).equivFun.apply_symm_apply y

theorem zero_mem_coordinateBody (H U : Submodule ℝ E) (hHU : IsCompl H U)
    (K : ConvexBody E) (hK : (0 : E) ∈ K) :
    (0 : Space (finrank ℝ H)) ∈ coordinateBody H U hHU K := by
  refine ⟨0, ⟨0, hK, map_zero _⟩, map_zero _⟩

theorem coordinateBody_volume_pos (H U : Submodule ℝ E) (hHU : IsCompl H U)
    (K : ConvexBody E) (hK : (0 : E) ∈ K) (hKH : linearHull K = H) :
    0 < bodyVolume (coordinateBody H U hHU K) :=
  Iff.mpr (bodyVolume_pos_iff_linearHull_eq_top (zero_mem_coordinateBody H U hHU K hK))
    (coordinateBody_span_top H U hHU K hKH)

theorem projection_span_top (H U : Submodule ℝ E) (hHU : IsCompl H U)
    (K L : ConvexBody E) (hKH : (K : Set E) ⊆ H)
    (hfull : linearHull (K + L) = ⊤) :
    linearHull (projectionBody (mapBody (frame H U hHU).toContinuousLinearMap L)) = ⊤ := by
  let T := (frame H U hHU).toContinuousLinearMap
  let snd := ContinuousLinearMap.snd ℝ (Space (finrank ℝ H)) (Space (finrank ℝ U))
  have hfullT := linearHull_map_eq_top T (frame H U hHU).surjective (K + L) hfull
  have hsnd : Function.Surjective snd := fun y => ⟨(0, y), rfl⟩
  have hfullP := linearHull_map_eq_top snd hsnd (mapBody T (K + L)) hfullT
  have heq : mapBody snd (mapBody T (K + L)) = projectionBody (mapBody T L) := by
    rw [mapBody_add, mapBody_add]
    have hK := frame_body_eq_embed H U hHU K hKH
    change mapBody snd (mapBody (frame H U hHU).toContinuousLinearMap K) + _ = _
    rw [hK, map_snd_embedBody, zero_add]
    rfl
  rwa [heq] at hfullP

theorem projection_volume_pos (H U : Submodule ℝ E) (hHU : IsCompl H U)
    (K L : ConvexBody E) (hKH : (K : Set E) ⊆ H) (hL : (0 : E) ∈ L)
    (hfull : linearHull (K + L) = ⊤) :
    0 < bodyVolume (projectionBody (mapBody (frame H U hHU).toContinuousLinearMap L)) := by
  apply Iff.mpr (bodyVolume_pos_iff_linearHull_eq_top _)
    (projection_span_top H U hHU K L hKH hfull)
  exact ⟨0, ⟨0, hL, map_zero _⟩, map_zero _⟩

end VolumePolynomials.SubspaceCoordinates

end
end BodySubspaceCoordinates

@[expose] public section BodyDimensionGrowth

noncomputable section

/-!
# Dimension is the exponent of volume growth

Every full-dimensional sum `K + L` has two-sided growth of exact order
`t^(dim K)` when only `K` is dilated. The proof constructs subspace
coordinates and uses the literal fiber bounds. This supplies the geometric
foundation of Lemma 2.2 in every dimension.
-/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials

/-- Dimension of the vector space spanned by differences of points of the body. -/
def affineDimension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : ℕ := finrank ℝ (vectorSpan ℝ (K : Set E))

theorem affineDimension_eq_direction_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : affineDimension K = finrank ℝ (affineSpan ℝ (K : Set E)).direction := by
  rw [direction_affineSpan]
  rfl

theorem linearHull_translate_eq_vectorSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) {p : E} (hp : p ∈ K) :
    linearHull (translateBody (-p) K) = vectorSpan ℝ (K : Set E) := by
  rw [linearHull, vectorSpan_eq_span_vsub_set_right ℝ hp]
  congr 1
  rw [coe_translateBody]
  change (fun x : E => -p + x) '' (K : Set E) = (fun x : E => x - p) '' (K : Set E)
  congr 1
  funext x
  abel

theorem bodyVolume_pos_iff_affineSpan_eq_top {d : ℕ} (K : Body d) :
    0 < bodyVolume K ↔ affineSpan ℝ (K : Set (Space d)) = ⊤ := by
  have hreal : 0 < bodyVolume K ↔ 0 < volume (K : Set (Space d)) := by
    constructor
    · intro h
      exact (ENNReal.toReal_pos_iff.mp h).1
    · intro h
      exact ENNReal.toReal_pos h.ne' (bodyVolume_finite K)
  have hpos : 0 < volume (K : Set (Space d)) ↔
      (interior (K : Set (Space d))).Nonempty := by
    rw [pos_iff_ne_zero, ← measure_interior_of_null_frontier (K.convex.addHaar_frontier volume)]
    simpa only [Set.ne_empty_iff_nonempty] using
      not_congr (isOpen_interior.measure_eq_zero_iff volume)
  rw [hreal, hpos, K.convex.interior_nonempty_iff_affineSpan_eq_top]

theorem centered_volume_growth {d : ℕ} (K L : Body d)
    (hK : (0 : Space d) ∈ K) (hL : (0 : Space d) ∈ L)
    (hfull : 0 < bodyVolume (K + L)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      c * t ^ finrank ℝ (linearHull K) ≤ bodyVolume (t • K + L) ∧
        bodyVolume (t • K + L) ≤ C * t ^ finrank ℝ (linearHull K) := by
  let H := linearHull K
  obtain ⟨U, hHU⟩ := Submodule.exists_isCompl H
  let T := SubspaceCoordinates.frame H U hHU
  let A := SubspaceCoordinates.coordinateBody H U hHU K
  let B := mapBody T.toContinuousLinearMap L
  let J : ℝ := LinearFrame.volumeFactor T
  have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
  have hKH : (K : Set (Space d)) ⊆ H := fun _ hx => mem_linearHull hx
  have htotal : linearHull (K + L) = ⊤ :=
    (bodyVolume_pos_iff_linearHull_eq_top (zero_mem_body_add hK hL)).mp hfull
  have hA : 0 < bodyVolume A := SubspaceCoordinates.coordinateBody_volume_pos H U hHU K hK rfl
  have hB : 0 < bodyVolume (FiberGrowth.projectionBody B) :=
    SubspaceCoordinates.projection_volume_pos H U hHU K L hKH hL htotal
  have hmap (t : ℝ) : mapBody T.toContinuousLinearMap (t • K + L) =
      FiberVolume.embedBody (t • A) + B := by
    rw [mapBody_add, mapBody_smul]
    have hKA := SubspaceCoordinates.frame_body_eq_embed H U hHU K hKH
    change t • mapBody (SubspaceCoordinates.frame H U hHU).toContinuousLinearMap K + B = _
    rw [hKA]
    congr 1
    exact (mapBody_smul
      (ContinuousLinearMap.inl ℝ (Space (finrank ℝ H)) (Space (finrank ℝ U))) t A).symm
  have hvolume (t : ℝ) : bodyVolume (t • K + L) =
      J * volume.real ((FiberVolume.embedBody (t • A) + B :
        ConvexBody (Space (finrank ℝ H) × Space (finrank ℝ U))) :
        Set (Space (finrank ℝ H) × Space (finrank ℝ U))) := by
    have h := LinearFrame.realVolume_eq_factor_mul_image T (t • K + L : Set (Space d))
    change bodyVolume (t • K + L) = J * volume.real
      (mapBody T.toContinuousLinearMap (t • K +
        L) : Set (Space (finrank ℝ H) × Space (finrank ℝ U))) at h
    rwa [hmap] at h
  have hbase : bodyVolume (K + L) =
      J * volume.real ((FiberVolume.embedBody A + B :
        ConvexBody (Space (finrank ℝ H) × Space (finrank ℝ U))) :
        Set (Space (finrank ℝ H) × Space (finrank ℝ U))) := by
    simpa only [one_smul] using hvolume 1
  refine ⟨J * bodyVolume A * bodyVolume (FiberGrowth.projectionBody B), bodyVolume (K + L),
    mul_pos (mul_pos hJ hA) hB, hfull, ?_⟩
  intro t ht
  constructor
  · rw [hvolume]
    have h := mul_le_mul_of_nonneg_left (FiberGrowth.lower_bound A B (zero_le_one.trans ht)) hJ.le
    change (J * bodyVolume A * bodyVolume (FiberGrowth.projectionBody B)) * t ^ finrank ℝ H ≤ _
    nlinarith only [h]
  · rw [hvolume, hbase]
    have h := mul_le_mul_of_nonneg_left (FiberGrowth.upper_bound A B ht) hJ.le
    change _ ≤ (J * volume.real ((FiberVolume.embedBody A + B :
      ConvexBody (Space (finrank ℝ H) × Space (finrank ℝ U))) :
      Set (Space (finrank ℝ H) × Space (finrank ℝ U)))) * t ^ finrank ℝ H
    nlinarith only [h]

/-- Exact growth order for arbitrary translations and lower-dimensional
summands, under the paper's full-dimensional total-sum hypothesis. -/
theorem volume_growth {d : ℕ} (K L : Body d) (hfull : 0 < bodyVolume (K + L)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      c * t ^ affineDimension K ≤ bodyVolume (t • K + L) ∧
        bodyVolume (t • K + L) ≤ C * t ^ affineDimension K := by
  obtain ⟨p, hp⟩ := K.nonempty
  obtain ⟨q, hq⟩ := L.nonempty
  let K' := translateBody (-p) K
  let L' := translateBody (-q) L
  have hvol (t : ℝ) : bodyVolume (t • K' + L') = bodyVolume (t • K + L) := by
    have h := volumeFunction_translate (![K, L] : Fin 2 → Body d) ![-p, -q] ![t, 1]
    simpa only [volumeFunction, weightedSum, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] using h
  have hfull' : 0 < bodyVolume (K' + L') := by
    have heq : bodyVolume (K' + L') = bodyVolume (K + L) := by
      simpa only [one_smul] using hvol 1
    rwa [heq]
  obtain ⟨c, C, hc, hC, hbound⟩ := centered_volume_growth K' L'
    (zero_mem_translateBody_neg hp) (zero_mem_translateBody_neg hq) hfull'
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht
  have h := hbound t ht
  rw [hvol] at h
  have hdim : finrank ℝ (linearHull K') = affineDimension K := by
    dsimp only [K']
    rw [linearHull_translate_eq_vectorSpan K hp]
    rfl
  simpa only [hdim] using h

theorem exponent_le_of_growth_bound {a b : ℕ} {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ t : ℝ, 1 ≤ t → c * t ^ a ≤ C * t ^ b) : a ≤ b := by
  by_contra hab
  have hba : b + 1 ≤ a := by omega
  let t := max 1 (C / c + 1)
  have ht : 1 ≤ t := le_max_left _ _
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hp := pow_le_pow_right₀ ht hba
  have h := (mul_le_mul_of_nonneg_left hp hc.le).trans (hbound t ht)
  rw [pow_succ] at h
  have hct : c * t ≤ C := by
    apply Iff.mp (mul_le_mul_iff_left₀ (pow_pos htpos b))
    nlinarith only [h]
  have hlarge : C / c + 1 ≤ t := le_max_right _ _
  have hlarge' := mul_le_mul_of_nonneg_left hlarge hc.le
  have hcancel : c * (C / c) = C := mul_div_cancel₀ C hc.ne'
  nlinarith

theorem affineDimension_eq_of_growth {d m : ℕ} (K L : Body d)
    (hfull : 0 < bodyVolume (K + L)) {c C : ℝ} (hc : 0 < c)
    (hbound : ∀ t : ℝ, 1 ≤ t → c * t ^ m ≤ bodyVolume (t • K + L) ∧
      bodyVolume (t • K + L) ≤ C * t ^ m) : affineDimension K = m := by
  obtain ⟨a, A, ha, hA, hgrowth⟩ := volume_growth K L hfull
  apply le_antisymm
  · exact exponent_le_of_growth_bound ha (fun t ht =>
      (hgrowth t ht).1.trans (hbound t ht).2)
  · exact exponent_le_of_growth_bound hc (fun t ht =>
      (hbound t ht).1.trans (hgrowth t ht).2)

end VolumePolynomials

end
end BodyDimensionGrowth

@[expose] public section BodyTopology

/-!
# Compactness of bounded families of convex bodies

This module proves the hyperspace compactness needed in Section 2 from Mathlib's
Vietoris/Hausdorff topology on nonempty compact sets. Convexity and containing
the origin are closed conditions; no support-function representation is assumed.
-/

noncomputable section

open Set TopologicalSpace Metric Filter
open scoped Topology Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Underlying nonempty compact set of a convex body. -/
def bodyToNonemptyCompacts (K : ConvexBody E) : NonemptyCompacts E :=
  ⟨⟨K, K.isCompact⟩, K.nonempty⟩

@[simp] theorem coe_bodyToNonemptyCompacts (K : ConvexBody E) :
    (bodyToNonemptyCompacts K : Set E) = (K : Set E) := rfl

theorem isometry_bodyToNonemptyCompacts : Isometry (bodyToNonemptyCompacts (E := E)) := by
  apply Isometry.of_dist_eq
  intro K L
  rfl

omit [NormedSpace ℝ E] in
theorem isClosed_compacts_subset_relation :
    IsClosed {p : NonemptyCompacts E × NonemptyCompacts E | p.1 ≤ p.2} := by
  have h := isClosed_eq (NonemptyCompacts.lipschitz_sup (α := E)).continuous continuous_snd
  simpa only [sup_eq_right] using h

/-- Compact set of all weighted combinations ax+by of two points of K. -/
def combinationImage (a b : ℝ) (K : NonemptyCompacts E) : NonemptyCompacts E :=
  (K ×ˢ K).map (fun p : E × E => a • p.1 + b • p.2) (by fun_prop)

theorem continuous_combinationImage (a b : ℝ) :
    Continuous (combinationImage (E := E) a b) := by
  exact (Continuous.nonemptyCompacts_map (by fun_prop :
    Continuous (fun p : E × E => a • p.1 + b • p.2))).comp
      (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id))

theorem convex_iff_combinationImage_le (K : NonemptyCompacts E) :
    Convex ℝ (K : Set E) ↔
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → combinationImage a b K ≤ K := by
  constructor
  · intro h a b ha hb hab x hx
    rcases hx with ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
    exact h hy hz ha hb hab
  · intro h x hx y hy a b ha hb hab
    exact h a b ha hb hab ⟨(x,y), ⟨hx,hy⟩, rfl⟩

theorem isClosed_compacts_convex :
    IsClosed {K : NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  simp_rw [convex_iff_combinationImage_le]
  simp only [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ha => isClosed_iInter fun _hb => isClosed_iInter fun _hab =>
      isClosed_compacts_subset_relation.preimage
        ((continuous_combinationImage a b).prodMk continuous_id)

theorem range_bodyToNonemptyCompacts :
    Set.range (bodyToNonemptyCompacts (E := E)) =
      {K : NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  ext K
  constructor
  · rintro ⟨L, rfl⟩
    exact L.convex
  · intro h
    exact ⟨⟨K, h, K.isCompact, K.nonempty⟩, rfl⟩

scoped instance completeSpace_convexBody [CompleteSpace E] : CompleteSpace (ConvexBody E) := by
  have hr : IsClosed (Set.range (bodyToNonemptyCompacts (E := E))) := by
    rw [range_bodyToNonemptyCompacts]
    exact isClosed_compacts_convex
  exact isometry_bodyToNonemptyCompacts.isUniformEmbedding.completeSpace hr.isComplete

theorem continuous_bodyToNonemptyCompacts : Continuous (bodyToNonemptyCompacts (E := E)) :=
  isometry_bodyToNonemptyCompacts.continuous

theorem bodyToNonemptyCompacts_add (K L : ConvexBody E) :
    bodyToNonemptyCompacts (K + L) =
      (bodyToNonemptyCompacts K ×ˢ bodyToNonemptyCompacts L).map
        (fun p : E × E => p.1 + p.2) (by fun_prop) := by
  apply NonemptyCompacts.ext
  ext x
  change x ∈ ((K : Set E) + (L : Set E)) ↔ _
  rw [Set.mem_add]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨(y, z), ⟨hy, hz⟩, rfl⟩
  · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact ⟨y, hy, z, hz, rfl⟩

theorem continuous_add_convexBody :
    Continuous (fun p : ConvexBody E × ConvexBody E => p.1 + p.2) := by
  apply isometry_bodyToNonemptyCompacts.comp_continuous_iff.mp
  simp only [Function.comp_def, bodyToNonemptyCompacts_add]
  exact (Continuous.nonemptyCompacts_map (by fun_prop :
    Continuous (fun p : E × E => p.1 + p.2))).comp
      (NonemptyCompacts.continuous_prod.comp
        ((continuous_bodyToNonemptyCompacts.comp continuous_fst).prodMk
          (continuous_bodyToNonemptyCompacts.comp continuous_snd)))

scoped instance continuousAdd_convexBody : ContinuousAdd (ConvexBody E) :=
  ⟨continuous_add_convexBody⟩

theorem bodyToNonemptyCompacts_smul (r : ℝ) (K : ConvexBody E) :
    bodyToNonemptyCompacts (r • K) =
      (bodyToNonemptyCompacts K).map (fun x => r • x) (by fun_prop) := by
  apply NonemptyCompacts.ext
  rfl

theorem continuous_smul_convexBody :
    Continuous (fun p : ℝ × ConvexBody E => p.1 • p.2) := by
  apply isometry_bodyToNonemptyCompacts.comp_continuous_iff.mp
  simp only [Function.comp_def, bodyToNonemptyCompacts_smul]
  apply Continuous.nonemptyCompacts_map'
    (continuous_bodyToNonemptyCompacts.comp continuous_snd)
  fun_prop

scoped instance continuousSMul_convexBody : ContinuousSMul ℝ (ConvexBody E) :=
  ⟨continuous_smul_convexBody⟩

omit [NormedSpace ℝ E] in
theorem isClosed_compacts_contains (x : E) :
    IsClosed {K : NonemptyCompacts E | x ∈ K} := by
  have h := isClosed_compacts_subset_relation.preimage
    (continuous_const.prodMk continuous_id :
      Continuous (fun K : NonemptyCompacts E => (({x} : NonemptyCompacts E), K)))
  simpa only [Set.preimage_ofPred_eq, NonemptyCompacts.singleton_le_iff] using h

theorem isCompact_normalized_compacts {C : Set E} (hC : IsCompact C) :
    IsCompact {K : NonemptyCompacts E |
      Convex ℝ (K : Set E) ∧ (0 : E) ∈ K ∧ (K : Set E) ⊆ C} := by
  have hbase := NonemptyCompacts.isCompact_subsets_of_isCompact hC
  have hclosed := isClosed_compacts_convex.inter (isClosed_compacts_contains (0 : E))
  have h := hbase.inter_right hclosed
  convert h using 1
  ext K
  simp only [mem_ofPred_eq, mem_inter_iff]
  tauto

theorem isCompact_bodies_in_compact {C : Set E} (hC : IsCompact C) :
    IsCompact {K : ConvexBody E | (0 : E) ∈ K ∧ (K : Set E) ⊆ C} := by
  have hr : IsClosed (Set.range (bodyToNonemptyCompacts (E := E))) := by
    rw [range_bodyToNonemptyCompacts]
    exact isClosed_compacts_convex
  have h := isometry_bodyToNonemptyCompacts.isUniformInducing.isInducing.isCompact_preimage
    hr (isCompact_normalized_compacts hC)
  convert h using 1
  ext K
  simp only [mem_ofPred_eq, mem_preimage, coe_bodyToNonemptyCompacts]
  exact ⟨fun hK => ⟨K.convex, hK⟩, fun hK => hK.2⟩

end VolumePolynomials

end
end BodyTopology

@[expose] public section PolynomialCoordinates

/-!
# Exact correspondence with homogeneous multivariate polynomials

The finite coordinate convention retains every exponent of total degree `d`.
The mutually inverse coefficient maps below justify this point formally.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace VolumePolynomials

/-- Convert a finitely supported exponent of total degree d to a homogeneous multi-index. -/
def multiIndexOfDegree {n d : ℕ} (e : Fin n →₀ ℕ) (he : e.degree = d) : MultiIndex n d := by
  have hle : ∀ i, e i ≤ d := by
    intro i
    rw [← he, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  exact ⟨fun i => ⟨e i, Nat.lt_succ_of_le (hle i)⟩, by
    simpa only [← Finsupp.degree_eq_sum] using he⟩

@[simp] theorem exponent_multiIndexOfDegree {n d : ℕ} (e : Fin n →₀ ℕ)
    (he : e.degree = d) : exponent (multiIndexOfDegree e he) = e := by
  ext i
  rfl

/-- Read the ordinary degree-d coefficients of a multivariate polynomial. -/
def coefficientsOfPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) : Coefficients n d :=
  fun α => p.coeff (exponent α)

@[simp] theorem coefficientsOfPolynomial_coefficientPolynomial {n d : ℕ}
    (c : Coefficients n d) : coefficientsOfPolynomial (coefficientPolynomial c) = c := by
  funext α
  exact coefficientPolynomial_coeff c α

theorem coefficientPolynomial_coefficientsOfPolynomial {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d) :
    coefficientPolynomial (coefficientsOfPolynomial (d := d) p) = p := by
  classical
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = d
  · rw [← exponent_multiIndexOfDegree e he, coefficientPolynomial_coeff]
    rfl
  · have hzero : p.coeff e = 0 := by
      by_contra h
      apply he
      rw [Finsupp.degree_eq_weight_one]
      exact hp h
    have hne : ∀ α : MultiIndex n d, exponent α ≠ e := by
      intro α h
      apply he
      rw [← h]
      exact degree_exponent α
    simp [coefficientPolynomial, MvPolynomial.coeff_monomial, fun α => (hne α).symm, hzero]

/-- All homogeneous degree-`d` polynomials, and only those, are represented by the
finite coefficient vectors used by the geometric realization relation. -/
theorem exists_coefficientPolynomial_iff {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (∃ c : Coefficients n d, coefficientPolynomial c = p) ↔ p.IsHomogeneous d := by
  constructor
  · rintro ⟨c, rfl⟩
    exact coefficientPolynomial_homogeneous c
  · intro hp
    exact ⟨coefficientsOfPolynomial p, coefficientPolynomial_coefficientsOfPolynomial p hp⟩

theorem realizes_of_homogeneous_polynomial {n d : ℕ} (K : Fin n → Body d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous d)
    (hvol : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → MvPolynomial.eval t p = volumeFunction K t) :
    Realizes K (coefficientsOfPolynomial (d := d) p) := by
  intro t ht
  rw [evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial p hp]
  exact hvol t ht

end VolumePolynomials

end
end PolynomialCoordinates

end Papers.HeineShephard
