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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.MixedFacetIdentity
public import Papers.HeineShephard.VolumePolynomial.PlanarApproximation

namespace Papers.HeineShephard

@[expose] public section GeneralInteractionBody

/-! # The interaction body for arbitrary planar convex bodies

The finite construction is passed to a Hausdorff limit in a fixed compact box.
The output identity concerns the actual mixed volumes in the three coordinate
planes. A final square thickening includes zero-area and segment inputs.
-/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092 PolytopeGeometry

theorem area_translate (Q : ConvexBody Plane) (v : Plane) :
    volume.real (translateBody v Q : Set Plane) = volume.real (Q : Set Plane) := by
  rw [← mixedArea_diagonal volume plane_finrank, mixedArea_translate,
    mixedArea_diagonal volume plane_finrank]

theorem area_le_width_mul_height (Q : ConvexBody Plane) :
    volume.real (Q : Set Plane) ≤ width Q * height Q := by
  have hsub : (Q : Set Plane) ⊆
      (Prod.fst '' (Q : Set Plane)) ×ˢ (Prod.snd '' (Q : Set Plane)) := by
    intro p hp
    exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  have hc := (Q.isCompact.image continuous_fst).prod (Q.isCompact.image continuous_snd)
  have h := measureReal_mono (μ := volume) hsub hc.measure_lt_top.ne
  simpa only [width, height, Measure.volume_eq_prod, measureReal_prod_prod] using h

/-- Unit-width and unit-height body representing the triple
interaction by mixed area against every test body. -/
def IsInteraction (B C Q : ConvexBody Plane) : Prop :=
  width Q = 1 ∧ height Q = 1 ∧
    ∀ A : ConvexBody Plane, 6 * triple A B C = 2 * mixedArea volume A Q

theorem IsInteraction.translate {B C Q : ConvexBody Plane}
    (h : IsInteraction B C Q) (v : Plane) : IsInteraction B C (translateBody v Q) := by
  refine ⟨(width_translate Q v).trans h.1, (height_translate Q v).trans h.2.1, ?_⟩
  intro A
  rw [mixedArea_translate_right]
  exact h.2.2 A

theorem interaction_area_unique {B C Q R : ConvexBody Plane}
    (hQ : IsInteraction B C Q) (hR : IsInteraction B C R) :
    volume.real (Q : Set Plane) = volume.real (R : Set Plane) := by
  obtain ⟨v, hv⟩ := eq_translate_of_mixedArea_eq Q R (fun A => by
    have hq := hQ.2.2 A
    have hr := hR.2.2 A
    linarith)
  rw [hv, area_translate]

theorem interaction_closed_limit {B C : ConvexBody Plane}
    (Bn Cn : ℕ → ConvexBody Plane) (hB : Tendsto Bn atTop (𝓝 B))
    (hC : Tendsto Cn atTop (𝓝 C))
    (hQ : ∀ n, ∃ Q : ConvexBody Plane, IsInteraction (Bn n) (Cn n) Q ∧
      max (volume.real (Bn n : Set Plane)) (volume.real (Cn n : Set Plane)) ≤ volume.real
        (Q : Set Plane)) :
    ∃ Q : ConvexBody Plane, IsInteraction B C Q ∧
      max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real
        (Q : Set Plane) := by
  choose Q hQI hQa using hQ
  choose p hp using fun n => (Q n).nonempty
  let R : ℕ → ConvexBody Plane := fun n => translateBody (-(p n)) (Q n)
  have hRI (n : ℕ) : IsInteraction (Bn n) (Cn n) (R n) := (hQI n).translate _
  have hRc (n : ℕ) : R n ∈ centeredUnitBodies :=
    ⟨zero_mem_translateBody_neg (hp n), (hRI n).1, (hRI n).2.1⟩
  have hRa (n : ℕ) : volume.real (R n : Set Plane) = volume.real (Q n : Set Plane) :=
    area_translate _ _
  obtain ⟨L, hLc, φ, hφ, hL⟩ := isCompact_centeredUnitBodies.tendsto_subseq hRc
  have hB' := hB.comp hφ.tendsto_atTop
  have hC' := hC.comp hφ.tendsto_atTop
  refine ⟨L, ⟨hLc.2.1, hLc.2.2, ?_⟩, ?_⟩
  · intro A
    have hleft := (tendsto_const_nhds (x := (6 : ℝ))).mul
      ((continuous_triple A).continuousAt.tendsto.comp (hB'.prodMk_nhds hC'))
    have hright := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((continuous_mixedArea_right A).continuousAt.tendsto.comp hL)
    exact (isClosed_eq continuous_fst continuous_snd).mem_of_tendsto
      (hleft.prodMk_nhds hright) (Filter.Eventually.of_forall (fun n => (hRI (φ n)).2.2 A))
  · have hBa := (continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hB'
    have hCa := (continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hC'
    have hLa := (continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hL
    exact le_of_tendsto_of_tendsto (hBa.max hCa) hLa
      (Filter.Eventually.of_forall (fun n => by
        change max (volume.real (Bn (φ n) : Set Plane))
          (volume.real (Cn (φ n) : Set Plane)) ≤ volume.real (R (φ n) : Set Plane)
        rw [hRa]
        exact hQa (φ n)))

theorem interaction_body_of_positive_area (B C : ConvexBody Plane)
    (hBa : 0 < volume.real (B : Set Plane)) (hCa : 0 < volume.real (C : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, IsInteraction B C Q ∧
      max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real
        (Q : Set Plane) := by
  obtain ⟨Bn, hBn, hBlim⟩ := exists_unit_polygon_sequence B hBa hBw hBh
  obtain ⟨Cn, hCn, hClim⟩ := exists_unit_polygon_sequence C hCa hCw hCh
  apply interaction_closed_limit Bn Cn hBlim hClim
  intro n
  obtain ⟨Q, hQw, hQh, hQV, hQa⟩ := polygon_interaction_body (Bn n) (Cn n)
    (hBn n).1 (hCn n).1 (hBn n).2.2.2.2 (hCn n).2.2.2.2
    (hBn n).2.2.1 (hBn n).2.2.2.1 (hCn n).2.2.1 (hCn n).2.2.2.1
  exact ⟨Q, ⟨hQw, hQh, hQV⟩, hQa⟩

/-- Minkowski sum of the horizontal and vertical centred unit segments. -/
def unitSquare : ConvexBody Plane := unitX + unitY

theorem unitSquare_width : width unitSquare = 1 := by simp [unitSquare, width_add]
theorem unitSquare_height : height unitSquare = 1 := by simp [unitSquare, height_add]
theorem unitSquare_area : volume.real (unitSquare : Set Plane) = 1 := by
  rw [unitSquare, area_add volume plane_finrank, unitX, unitY, area_segmentBody,
    area_segmentBody]
  change 0 + 2 * mixedArea volume unitX unitY + 0 = 1
  simpa only [zero_add, add_zero] using twice_mixedArea_axes

/-- Minkowski interpolation of K with the unit square. -/
def squareThickening (K : ConvexBody Plane) (t : ℝ) : ConvexBody Plane :=
  (1 - t) • K + t • unitSquare

theorem squareThickening_widths (K : ConvexBody Plane) (hKw : width K = 1)
    (hKh : height K = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    width (squareThickening K t) = 1 ∧ height (squareThickening K t) = 1 := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor
  · rw [squareThickening, width_add, width_smul _ h1, width_smul _ ht.1,
      hKw, unitSquare_width]
    ring
  · rw [squareThickening, height_add, height_smul _ h1, height_smul _ ht.1,
      hKh, unitSquare_height]
    ring

theorem squareThickening_area_pos (K : ConvexBody Plane) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < volume.real (squareThickening K t : Set Plane) := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [squareThickening, area_add volume plane_finrank, area_smul _ h1,
    area_smul _ ht.1.le, unitSquare_area]
  have hm := mixedArea_nonnegative volume ((1 - t) • K) (t • unitSquare)
  have ha : 0 ≤ (1 - t) ^ 2 * volume.real (K : Set Plane) :=
    mul_nonneg (sq_nonneg _) measureReal_nonneg
  nlinarith [sq_pos_of_pos ht.1]

theorem squareThickening_tendsto (K : ConvexBody Plane) :
    Tendsto (fun n : ℕ => squareThickening K (1 / ((n : ℝ) + 1))) atTop (𝓝 K) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Tendsto
      (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) • K +
        (1 / ((n : ℝ) + 1)) • unitSquare) atTop
      (𝓝 (((1 : ℝ) - 0) • K + (0 : ℝ) • unitSquare)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul
      (tendsto_const_nhds (x := K))).add
        (ht.smul (tendsto_const_nhds (x := unitSquare)))
  simpa only [sub_zero, one_smul, body_zero_smul, add_zero, squareThickening] using h

/-- Interaction body for arbitrary compact convex unit-width inputs
with zero area. The normalized mixed volumes have their ordinary Lebesgue
meaning in dimensions two and three. -/
theorem exists_interaction_area_ge_max (B C : ConvexBody Plane)
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, IsInteraction B C Q ∧
      max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤ volume.real
        (Q : Set Plane) := by
  apply interaction_closed_limit
    (fun n : ℕ => squareThickening B (1 / ((n : ℝ) + 1)))
    (fun n : ℕ => squareThickening C (1 / ((n : ℝ) + 1)))
    (squareThickening_tendsto B) (squareThickening_tendsto C)
  intro n
  have ht : (1 : ℝ) / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hB := squareThickening_widths B hBw hBh ⟨ht.1.le, ht.2⟩
  have hC := squareThickening_widths C hCw hCh ⟨ht.1.le, ht.2⟩
  exact interaction_body_of_positive_area _ _
    (squareThickening_area_pos B ht) (squareThickening_area_pos C ht)
    hB.1 hB.2 hC.1 hC.2

end VolumePolynomials.PlanarInteraction

end
end GeneralInteractionBody

/-
The active-constraint proof is generalized from
lean/OAI/Geometry/ProjectionVolume/FiniteVertices.lean, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a, see licenses/openai-polytope.json.
Released under the Apache License 2.0; see licenses/vendor/openai_math/license.
The generalization removes unit-normal, distinctness and strict-interior
assumptions, retaining the same finite active-pattern argument.
-/

@[expose] public section FiniteRepresentedPolygons

/-! # Finite edge representations give actual polygons

An extreme point of a finite system of linear inequalities is determined by
its active constraints, even when the system has empty interior. This proves
that the compact Minkowski summands used in the edge construction are finite
convex hulls. No polygonality of an erosion is assumed.
-/

noncomputable section
open Set MeasureTheory Filter Metric Module
open scoped Topology Pointwise BigOperators RealInnerProductSpace

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Intersection of the closed halfspaces defined by the indexed linear inequalities. -/
def finiteInequalities {ι : Type*} (l : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : Set E :=
  {x | ∀ i, l i x ≤ b i}

omit [FiniteDimensional ℝ E] in
theorem finiteInequalities_extreme_unique {ι : Type*} [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (b : ι → ℝ) {x y : E}
    (hx : x ∈ (finiteInequalities l b).extremePoints ℝ)
    (ha : ∀ i, l i x = b i → l i y = b i) : y = x := by
  let := Fintype.ofFinite ι
  classical
  exact PolyhedralSupport.extreme_active_unique l b hx ha

omit [FiniteDimensional ℝ E] in
theorem compact_finiteInequalities_isFiniteHull {ι : Type*} [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (hc : IsCompact (finiteInequalities l b)) :
    IsFiniteHull (finiteInequalities l b) := by
  let := Fintype.ofFinite ι
  classical
  let active (x : E) : Finset ι := Finset.univ.filter (fun i => l i x = b i)
  have hinj : Set.InjOn active ((finiteInequalities l b).extremePoints ℝ) := by
    intro x hx y _ hxy
    apply (finiteInequalities_extreme_unique l b hx ?_).symm
    intro i hix
    have hm : i ∈ active x := by simp [active, hix]
    rw [hxy] at hm
    exact (Finset.mem_filter.mp hm).2
  have hfinite : ((finiteInequalities l b).extremePoints ℝ).Finite :=
    (Set.toFinite (Set.univ : Set (Finset ι))).of_injOn (fun _ _ => Set.mem_univ _) hinj
  have hconv : Convex ℝ (finiteInequalities l b) := by
    simp only [finiteInequalities, Set.ofPred_forall]
    exact convex_iInter (fun i => (convex_Iic (b i)).linear_preimage (l i).toLinearMap)
  refine ⟨_, hfinite, ?_⟩
  have h := closure_convexHull_extremePoints hc hconv
  rw [hfinite.isClosed_convexHull ℝ |>.closure_eq] at h
  exact h.symm

/-- A compact convex summand of a full-dimensional polytope is a polytope.
The summand itself may have arbitrary affine dimension. -/
theorem finiteHull_of_fullDimensional_sum (Q R : ConvexBody E)
    (hpoly : IsFiniteHull ((Q + R : ConvexBody E) : Set E))
    (hint : (interior ((Q + R : ConvexBody E) : Set E)).Nonempty) : IsFiniteHull (Q : Set E) := by
  let T : E ≃L[ℝ] Euclidean (finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hmap := hpoly.linear_image T.toLinearMap
  have himage : (interior (T '' ((Q + R : ConvexBody E) : Set E))).Nonempty := by
    have hi : T '' interior ((Q + R : ConvexBody E) : Set E) =
        interior (T '' ((Q + R : ConvexBody E) : Set E)) := by
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
        T.toHomeomorph.image_interior ((Q + R : ConvexBody E) : Set E)
    rw [← hi]
    exact hint.image T
  obtain ⟨m, P, hP⟩ := hmap.has_halfspaces himage
  let l : Fin m → E →L[ℝ] ℝ := fun i => (innerSL ℝ (P.normal i)).comp T.toContinuousLinearMap
  have hC (x : E) : x ∈ Q + R ↔ ∀ i, l i x ≤ P.offset i := by
    change x ∈ (Q + R : ConvexBody E) ↔ T x ∈ P.body
    rw [hP]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact T.injective hxy ▸ hy
  have heq : (Q : Set E) = finiteInequalities l
      (fun i => P.offset i - SupportGeometry.support (R : Set E) (l i)) := by
    ext x
    constructor
    · intro hx i
      obtain ⟨r, hr, hmax⟩ := SupportGeometry.exists_support R.isCompact R.nonempty (l i)
      have h := (hC (x + r)).mp (Set.mem_add.mpr ⟨x, hx, r, hr, rfl⟩) i
      rw [map_add, hmax] at h
      linarith
    · intro hx
      apply Iff.mpr (BodySupport.mem_iff_le_support Q)
      intro f
      obtain ⟨r, hr, hmax⟩ := SupportGeometry.exists_support R.isCompact R.nonempty f
      have hxr : x + r ∈ Q + R := (hC (x + r)).mpr (fun i => by
        have hi := hx i
        have hs := SupportGeometry.le_support R.isCompact (l i) hr
        rw [map_add]
        linarith)
      have hs := SupportGeometry.le_support (Q + R).isCompact f hxr
      change f (x + r) ≤ SupportGeometry.support ((Q : Set E) + (R : Set E)) f at hs
      rw [map_add, hmax, SupportGeometry.support_add Q.isCompact Q.nonempty R.isCompact
        R.nonempty] at hs
      change f x ≤ SupportGeometry.support (Q : Set E) f
      linarith
  rw [heq]
  apply compact_finiteInequalities_isFiniteHull
  rw [← heq]
  exact Q.isCompact

end VolumePolynomials.PolytopeGeometry

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarInteraction PolytopeGeometry OAI.Paper092

theorem triangleSum_finiteHull {ι : Type*} [Fintype ι] (e : ι → Plane) :
    IsFiniteHull (triangleSum e : Set Plane) := by
  rw [triangleSum, coe_sum_body]
  exact IsFiniteHull.sum Finset.univ (fun i => (triangleFromEdge (e i) : Set Plane))
    (fun i _ => rightTriangle_finiteHull _ _)

theorem finiteHull_translateBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) (v : E) (hK : IsFiniteHull (K : Set E)) :
    IsFiniteHull (translateBody v K : Set E) := (IsFiniteHull.singleton v).add hK

theorem interior_nonempty_of_area_pos (K : ConvexBody Plane)
    (ha : 0 < volume.real (K : Set Plane)) : (interior (K : Set Plane)).Nonempty := by
  by_contra hn
  have hempty := Set.not_nonempty_iff_eq_empty.mp hn
  have hzero := K.convex.addHaar_frontier (volume : Measure Plane)
  rw [frontier, K.isClosed.closure_eq, hempty, Set.sdiff_empty] at hzero
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at ha
  exact lt_irrefl 0 ha

/-- Every unit-width body with an actual finite mixed-area representation
is a finite convex hull, including degenerate cases. -/
theorem Represents.finiteHull_of_unit_widths {ι : Type*} [Fintype ι]
    {Q : ConvexBody Plane} {e : ι → Plane} (hQ : Represents Q e)
    (hw : width Q = 1) (hh : height Q = 1) : IsFiniteHull (Q : Set Plane) := by
  obtain ⟨v, hv⟩ := hQ.triangleSum_eq_translate
  have hrect : boundingRectangle Q = unitSquare := by
    simp only [boundingRectangle, hw, hh, one_smul, unitSquare]
  rw [hrect] at hv
  have hpoly := finiteHull_translateBody (triangleSum e) (-v) (triangleSum_finiteHull e)
  rw [hv, translateBody_translate, neg_add_cancel, translateBody_zero] at hpoly
  have harea : 0 < volume.real ((Q + unitSquare : ConvexBody Plane) : Set Plane) := by
    rw [area_add volume plane_finrank, unitSquare_area]
    have hQarea : 0 ≤ volume.real (Q : Set Plane) := measureReal_nonneg
    have hmix := mixedArea_nonnegative volume Q unitSquare
    linarith
  exact finiteHull_of_fullDimensional_sum Q unitSquare hpoly (interior_nonempty_of_area_pos _ harea)

end VolumePolynomials.PlanarEdges

end
end FiniteRepresentedPolygons

end Papers.HeineShephard
