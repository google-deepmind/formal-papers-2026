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

public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.FirstVariableCoefficient
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.MixedFacetIdentity
public import Papers.HeineShephard.VolumePolynomial.PolytopeFirstVariation
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates

namespace Papers.HeineShephard

@[expose] public section PlanarEdgeMeasure

/-! # The finite edge measure of an actual planar polytope

The edge vectors are extracted from the genuine facet first-variation formula.
Their defining identity concerns mixed areas of all actual test bodies. The
construction theorem proves that identity for every positive-area finite hull;
it is not an additional hypothesis on the paper's bodies.
-/

noncomputable section
open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner PolytopeGeometry OAI.Paper092

/-- Linear functional given by the clockwise normal to the directed edge. -/
def normal (e : Plane) : Plane →L[ℝ] ℝ :=
  e.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - e.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem normal_apply (e x : Plane) : normal e x = e.2 * x.1 - e.1 * x.2 := rfl

/-- Edge vector whose clockwise normal is the given linear functional. -/
def edgeOfFunctional (l : Plane →L[ℝ] ℝ) : Plane := (-l (0, 1), l (1, 0))

theorem functional_coordinates (l : Plane →L[ℝ] ℝ) (x : Plane) :
    l x = x.1 * l (1, 0) + x.2 * l (0, 1) := by
  have hx : x = x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane) := by
    ext <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]

@[simp] theorem normal_edgeOfFunctional (l : Plane →L[ℝ] ℝ) :
    normal (edgeOfFunctional l) = l := by
  apply ContinuousLinearMap.ext
  intro x
  rw [normal_apply]
  dsimp only [edgeOfFunctional]
  rw [functional_coordinates l x]
  ring

theorem support_smul_functional (A : Set Plane) (l : Plane →L[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    SupportGeometry.support A (r • l) = r * SupportGeometry.support A l := by
  unfold SupportGeometry.support
  have he : (r • l) '' A = r • (l '' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨l x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [he, Real.sSup_smul_of_nonneg hr]
  rfl

/-- Literal first-variation representation of mixed area by finitely many
oriented vectors. Zero vectors and repeated directions are allowed. -/
def Represents {ι : Type*} [Fintype ι] (P : ConvexBody Plane) (e : ι → Plane) : Prop :=
  ∀ A : ConvexBody Plane,
    2 * mixedArea volume A P = ∑ i, SupportGeometry.support (A : Set Plane) (normal (e i))

/-- Each facet contributes one edge to the first-variation representation.
Keeping the index set fixes the number of terms even for a prescribed
irredundant halfspace description. -/
theorem representation_of_fixedFacets (P : ConvexBody Plane)
    (D : FixedFacets (fun _ : Fin 1 => (P : Set Plane)))
    (hint : (0 : Plane) ∈ interior (P : Set Plane)) :
    ∃ e : Fin D.count → Plane, Represents P e := by
  let K : Fin 1 → ConvexBody Plane := fun _ => P
  have h0 : ∀ j, (0 : Plane) ∈ K j := fun _ => interior_subset hint
  have hsum : (∑ j, (K j : Set Plane)) = (P : Set Plane) := by simp [K]
  choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
  let w : Fin D.count → ℝ := fun i => facetFrameFactor (D.normal i) (v i) (hv i) *
    mixedVolume (kernelMeasure (D.normal i))
      (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))
  have hw (i) : 0 ≤ w i := mul_nonneg (facetFrameFactor_nonneg _ _ _)
    (mixedVolume_nonnegative _ _)
  refine ⟨fun i => edgeOfFunctional (w i • D.normal i), ?_⟩
  intro A
  have he : Fin.cons A K = ![A, P] := by
    funext i
    fin_cases i <;> rfl
  have h := mixedVolume_facet_identity K D h0 (by rwa [hsum]) v hv A
  norm_num only [Nat.cast_add, Nat.cast_one, he] at h
  change 2 * mixedArea volume A P = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [normal_edgeOfFunctional, support_smul_functional _ _ (hw i)]
  dsimp only [w]
  ring

theorem exists_representation_centered (P : ConvexBody Plane)
    (hP : IsFiniteHull (P : Set Plane)) (hint : (0 : Plane) ∈ interior (P : Set Plane)) :
    ∃ n : ℕ, ∃ e : Fin n → Plane, Represents P e := by
  classical
  let K : Fin 1 → ConvexBody Plane := fun _ => P
  have hsum : (∑ j, (K j : Set Plane)) = (P : Set Plane) := by simp [K]
  have hfull : (interior (∑ j, (K j : Set Plane))).Nonempty := by
    rw [hsum]
    exact ⟨0, hint⟩
  obtain ⟨D⟩ := exists_fixedFacets (fun j => (K j : Set Plane)) (fun _ => hP)
    (fun _ => P.nonempty) hfull
  exact ⟨D.count, representation_of_fixedFacets P D hint⟩

theorem Represents.translate {ι : Type*} [Fintype ι] {P : ConvexBody Plane}
    {e : ι → Plane} (h : Represents P e) (v : Plane) : Represents (translateBody v P) e := by
  intro A
  rw [mixedArea_translate_right]
  exact h A

theorem exists_representation_of_interior (P : ConvexBody Plane)
    (hP : IsFiniteHull (P : Set Plane)) (hint : (interior (P : Set Plane)).Nonempty) :
    ∃ n : ℕ, ∃ e : Fin n → Plane, Represents P e := by
  classical
  obtain ⟨p, hp⟩ := hint
  let Q := translateBody (-p) P
  have hQ : IsFiniteHull (Q : Set Plane) := isFiniteHull_translateBody hP (-p)
  have hQint : (0 : Plane) ∈ interior (Q : Set Plane) := by
    dsimp only [Q]
    rw [coe_translateBody, interior_vadd]
    exact ⟨p, hp, neg_add_cancel p⟩
  obtain ⟨n, e, he⟩ := exists_representation_centered Q hQ hQint
  refine ⟨n, e, ?_⟩
  have h := he.translate p
  simpa only [Q, translateBody_translate, add_neg_cancel, translateBody_zero] using h

/-- Every polygon needed in the positive-area coefficient slice has a proved
finite edge representation. -/
theorem exists_representation (P : ConvexBody Plane)
    (hP : IsFiniteHull (P : Set Plane)) (harea : 0 < volume.real (P : Set Plane)) :
    ∃ n : ℕ, ∃ e : Fin n → Plane, Represents P e := by
  have hpos : 0 < volume (P : Set Plane) := (ENNReal.toReal_pos_iff.mp harea).1
  have hint : (interior (P : Set Plane)).Nonempty := by
    have hne : volume (interior (P : Set Plane)) ≠ 0 := by
      rw [measure_interior_of_null_frontier (P.convex.addHaar_frontier volume)]
      exact hpos.ne'
    apply Set.ne_empty_iff_nonempty.mp
    intro hempty
    apply hne
    rw [hempty, measure_empty]
  exact exists_representation_of_interior P hP hint

theorem support_pointBody (v : Plane) (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (pointBody v : Set Plane) l = l v := by
  simp only [SupportGeometry.support, coe_pointBody, Set.image_singleton, csSup_singleton]

theorem Represents.balance {ι : Type*} [Fintype ι] {P : ConvexBody Plane}
    {e : ι → Plane} (h : Represents P e) :
    (∑ i, (e i).1) = 0 ∧ (∑ i, (e i).2) = 0 := by
  have hx := h (pointBody (0, 1))
  have hy := h (pointBody (1, 0))
  simp only [mixedArea_point_left, mul_zero, support_pointBody, normal_apply,
    mul_zero, mul_one, zero_sub, sub_zero, Finset.sum_neg_distrib] at hx hy
  constructor <;> linarith

theorem support_segmentBody (v : Plane) (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (PlanarCorner.segmentBody v : Set Plane) l = |l v| / 2 := by
  apply le_antisymm
  · apply SupportGeometry.support_le (PlanarCorner.segmentBody v).nonempty l
    rintro x ⟨t, ht, rfl⟩
    have ht' : |t| ≤ 1 / 2 := abs_le.mpr ht
    have hmul := mul_le_mul_of_nonneg_right ht' (abs_nonneg (l v))
    have hle : t * l v ≤ |t| * |l v| := by simpa only [abs_mul] using le_abs_self (t * l v)
    simp only [map_smul, smul_eq_mul]
    nlinarith
  · by_cases hv : 0 ≤ l v
    · have hp : (1 / 2 : ℝ) • v ∈ PlanarCorner.segmentBody v :=
        ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
      have h := SupportGeometry.le_support (PlanarCorner.segmentBody v).isCompact l hp
      simpa only [map_smul, smul_eq_mul, abs_of_nonneg hv, div_eq_mul_inv,
        one_mul, mul_comm] using h
    · have hp : (-(1 / 2) : ℝ) • v ∈ PlanarCorner.segmentBody v :=
        ⟨-(1 / 2), ⟨le_rfl, by norm_num⟩, rfl⟩
      have h := SupportGeometry.le_support (PlanarCorner.segmentBody v).isCompact l hp
      simp only [map_smul, smul_eq_mul] at h
      rw [abs_of_neg (lt_of_not_ge hv)]
      nlinarith

theorem support_unitX (e : Plane) :
    SupportGeometry.support (unitX : Set Plane) (normal e) = |e.2| / 2 := by
  simpa only [unitX, normal_apply, mul_one, mul_zero, sub_zero] using
    support_segmentBody (1, 0) (normal e)

theorem support_unitY (e : Plane) :
    SupportGeometry.support (unitY : Set Plane) (normal e) = |e.1| / 2 := by
  simpa only [unitY, normal_apply, mul_one, mul_zero, zero_sub, abs_neg] using
    support_segmentBody (0, 1) (normal e)

theorem Represents.total_variation {ι : Type*} [Fintype ι] {P : ConvexBody Plane}
    {e : ι → Plane} (h : Represents P e) :
    (∑ i, |(e i).1|) = 2 * width P ∧ (∑ i, |(e i).2|) = 2 * height P := by
  have hx := h unitY
  have hy := h unitX
  rw [mixedArea_symm, twice_mixedArea_unitY] at hx
  rw [mixedArea_symm, twice_mixedArea_unitX] at hy
  simp only [support_unitY, support_unitX, ← Finset.sum_div] at hx hy
  constructor <;> linarith

theorem twice_positive_part (x : ℝ) : 2 * max x 0 = |x| + x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]
    ring
  · rw [max_eq_right hx, abs_of_nonpos hx]
    ring

theorem Represents.signed_variation {ι : Type*} [Fintype ι] {P : ConvexBody Plane}
    {e : ι → Plane} (h : Represents P e) :
    (∑ i, max (e i).1 0) = width P ∧ (∑ i, max (e i).2 0) = height P ∧
    (∑ i, max (-(e i).1) 0) = width P ∧ (∑ i, max (-(e i).2) 0) = height P := by
  have hbal := h.balance
  have hvar := h.total_variation
  have hp (f : ι → ℝ) : 2 * (∑ i, max (f i) 0) = (∑ i, |f i|) + ∑ i, f i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => twice_positive_part (f i))
  have hxp := hp (fun i => (e i).1)
  have hyp := hp (fun i => (e i).2)
  have hxn := hp (fun i => -(e i).1)
  have hyn := hp (fun i => -(e i).2)
  simp only [abs_neg, Finset.sum_neg_distrib] at hxn hyn
  constructor
  · linarith [hbal.1, hvar.1]
  constructor
  · linarith [hbal.2, hvar.2]
  constructor
  · linarith [hbal.1, hvar.1]
  · linarith [hbal.2, hvar.2]

end VolumePolynomials.PlanarEdges

end
end PlanarEdgeMeasure

@[expose] public section PlanarFacetFormula

/-! # First variation as a literal planar mixed-area formula -/

noncomputable section
open Set Filter MeasureTheory Module
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials.PlanarMixedForm

open PlanarExtrusion OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem area_add_smul (hdim : finrank ℝ E = 2) (P A : ConvexBody E)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real (P + r • A : ConvexBody E) = μ.real (P : Set E) +
      r * (2 * mixedArea μ A P) + r ^ 2 * μ.real (A : Set E) := by
  rw [area_add μ hdim, mixedArea_smul_right μ _ _ hr,
    haar_real_smul_body μ A hr, hdim, mixedArea_symm μ P A]
  ring

theorem hasDerivWithinAt_area_add_smul (hdim : finrank ℝ E = 2)
    (P A : ConvexBody E) :
    HasDerivWithinAt (fun t : ℝ => μ.real (P + t • A : ConvexBody E))
      (2 * mixedArea μ A P) (Ioi 0) 0 := by
  have hp : HasDerivAt (fun t : ℝ => μ.real (P : Set E) +
      t * (2 * mixedArea μ A P) + t ^ 2 * μ.real (A : Set E))
      (2 * mixedArea μ A P) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (μ.real (P : Set E))).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * mixedArea μ A P))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (μ.real (A : Set E))) using 1 <;> norm_num
    rfl
  exact hp.hasDerivWithinAt.congr
    (fun t ht => area_add_smul μ hdim P A ht.le) (area_add_smul μ hdim P A le_rfl)

end VolumePolynomials.PlanarMixedForm

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm OAI.Paper092 PolytopeFirstVariation

theorem mixedArea_facet_formula {ι : Type*} [Fintype ι]
    (P : ConvexBody Plane) (l : ι → Plane →L[ℝ] ℝ)
    (hl : Function.Injective l) (hbody : HalfspacePyramids.body l = (P : Set Plane))
    (v : ι → Plane) (hv : ∀ i, l i (v i) = 1) (A : ConvexBody Plane) :
    2 * mixedArea volume A P =
      ∑ i, canonicalFacetWeight l i (v i) (hv i) *
        SupportGeometry.support (A : Set Plane) (l i) := by
  have hcompact : IsCompact (HalfspacePyramids.body l) := by rw [hbody]; exact P.isCompact
  have hd := first_variation l hl hcompact v hv A.isCompact A.convex A.nonempty
  rw [hbody] at hd
  have hp := hasDerivWithinAt_area_add_smul volume PlanarCorner.plane_finrank P A
  have h₁ := (hasDerivWithinAt_iff_tendsto_slope'
    (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hp
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope'
    (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hd
  exact tendsto_nhds_unique h₁ h₂

end VolumePolynomials.PlanarEdges

end
end PlanarFacetFormula

@[expose] public section PlanarCornerOptimizer

/-! # The optimizer for the slice estimate

The body is a Minkowski sum of the specified planar body and two coordinate
segments. Its projection widths, Lebesgue area and mixed area are computed
exactly. No corner-measure representation is assumed.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.PlanarCorner

open PlanarExtrusion PlanarMixedForm

theorem unit_width_lower_bound (A Q : ConvexBody Plane) {s a q : ℝ}
    (hAw : width A = 1) (hAh : height A = s) (hAa : volume.real (A : Set Plane) = a)
    (hQw : width Q = 1) (hQh : height Q = 1) (hQa : volume.real (Q : Set Plane) = q) :
    2 * mixedArea volume A Q ≥ 1 + s - 2 * Real.sqrt ((s - a) * (1 - q)) := by
  simpa only [hAw, hAh, hAa, hQw, hQh, hQa, one_mul, mul_one] using
    mixedArea_corner_inequality A Q

theorem width_add (A B : ConvexBody Plane) : width (A + B) = width A + width B := by
  have h := twice_mixedArea_unitY (A + B)
  rw [mixedArea_add_left] at h
  linarith [twice_mixedArea_unitY A, twice_mixedArea_unitY B]

theorem height_add (A B : ConvexBody Plane) : height (A + B) = height A + height B := by
  have h := twice_mixedArea_unitX (A + B)
  rw [mixedArea_add_left] at h
  linarith [twice_mixedArea_unitX A, twice_mixedArea_unitX B]

theorem width_smul (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    width (r • A) = r * width A := by
  have h := twice_mixedArea_unitY (r • A)
  rw [mixedArea_smul_left volume _ _ hr] at h
  nlinarith [twice_mixedArea_unitY A]

theorem height_smul (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    height (r • A) = r * height A := by
  have h := twice_mixedArea_unitX (r • A)
  rw [mixedArea_smul_left volume _ _ hr] at h
  nlinarith [twice_mixedArea_unitX A]

theorem width_translate (P : ConvexBody Plane) (v : Plane) :
    width (translateBody v P) = width P := by
  have h := mixedArea_translate_right volume unitY P v
  rw [mixedArea_symm volume unitY, mixedArea_symm volume unitY] at h
  linarith [twice_mixedArea_unitY (translateBody v P), twice_mixedArea_unitY P]

theorem height_translate (P : ConvexBody Plane) (v : Plane) :
    height (translateBody v P) = height P := by
  have h := mixedArea_translate_right volume unitX P v
  rw [mixedArea_symm volume unitX, mixedArea_symm volume unitX] at h
  linarith [twice_mixedArea_unitX (translateBody v P), twice_mixedArea_unitX P]

@[simp] theorem width_unitX : width unitX = 1 := by
  rw [← twice_mixedArea_unitY, twice_mixedArea_axes]

@[simp] theorem height_unitY : height unitY = 1 := by
  rw [← twice_mixedArea_unitX, mixedArea_symm, twice_mixedArea_axes]

@[simp] theorem width_unitY : width unitY = 0 := by
  rw [← twice_mixedArea_unitY, mixedArea_diagonal volume plane_finrank,
    unitY, area_segmentBody, mul_zero]

@[simp] theorem height_unitX : height unitX = 0 := by
  rw [← twice_mixedArea_unitX, mixedArea_diagonal volume plane_finrank,
    unitX, area_segmentBody, mul_zero]

theorem area_smul (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((r • A : ConvexBody Plane) : Set Plane) = r ^ 2 * volume.real (A : Set Plane) := by
  simpa only [plane_finrank] using haar_real_smul_body volume A hr

theorem area_add_scaled_unitX (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((A + r • unitX : ConvexBody Plane) : Set Plane) =
      volume.real (A : Set Plane) + r * height A := by
  rw [area_add volume plane_finrank, mixedArea_smul_right volume _ _ hr,
    area_smul _ hr, unitX, area_segmentBody, mul_zero, add_zero]
  have h := twice_mixedArea_unitX A
  change 2 * mixedArea volume A (segmentBody (1, 0)) = height A at h
  nlinarith

theorem area_add_scaled_unitY (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((A + r • unitY : ConvexBody Plane) : Set Plane) =
      volume.real (A : Set Plane) + r * width A := by
  rw [area_add volume plane_finrank, mixedArea_smul_right volume _ _ hr,
    area_smul _ hr, unitY, area_segmentBody, mul_zero, add_zero]
  have h := twice_mixedArea_unitY A
  change 2 * mixedArea volume A (segmentBody (0, 1)) = width A at h
  nlinarith

/-- Scaled interaction body completed by horizontal and vertical unit segments. -/
def optimizerBody (Q : ConvexBody Plane) (s lam : ℝ) : ConvexBody Plane :=
  lam • Q + (1 - lam) • unitX + (s - lam) • unitY

theorem segmentBody_finiteHull (v : Plane) :
    PolytopeGeometry.IsFiniteHull (segmentBody v : Set Plane) := by
  have hI : PolytopeGeometry.IsFiniteHull (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine ⟨{-(1 / 2 : ℝ), 1 / 2}, (Set.finite_singleton _).insert _, ?_⟩
    rw [convexHull_pair, segment_eq_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  exact hI.linear_image (LinearMap.toSpanSingleton ℝ Plane v)

theorem optimizerBody_finiteHull (Q : ConvexBody Plane) (s lam : ℝ)
    (hQ : PolytopeGeometry.IsFiniteHull (Q : Set Plane)) :
    PolytopeGeometry.IsFiniteHull (optimizerBody Q s lam : Set Plane) :=
  ((hQ.smul lam).add ((segmentBody_finiteHull (1, 0)).smul (1 - lam))).add
    ((segmentBody_finiteHull (0, 1)).smul (s - lam))

theorem optimizerBody_widths (Q : ConvexBody Plane) {s lam : ℝ}
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlams : lam ≤ s) :
    width (optimizerBody Q s lam) = 1 ∧ height (optimizerBody Q s lam) = s := by
  have ha : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hb : 0 ≤ s - lam := sub_nonneg.mpr hlams
  simp only [optimizerBody, width_add, height_add, width_smul _ hlam,
    width_smul _ ha, width_smul _ hb, height_smul _ hlam, height_smul _ ha,
    height_smul _ hb, width_unitX, width_unitY, height_unitX, height_unitY, hQw, hQh]
  constructor <;> ring

theorem optimizerBody_area (Q : ConvexBody Plane) {s lam : ℝ}
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlams : lam ≤ s) :
    volume.real (optimizerBody Q s lam : Set Plane) =
      s - lam ^ 2 * (1 - volume.real (Q : Set Plane)) := by
  have ha : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hb : 0 ≤ s - lam := sub_nonneg.mpr hlams
  rw [optimizerBody, area_add_scaled_unitY _ hb, area_add_scaled_unitX _ ha,
    area_smul _ hlam, height_smul _ hlam, width_add,
    width_smul _ hlam, width_smul _ ha, width_unitX, hQw, hQh]
  ring

theorem optimizerBody_mixedArea (Q : ConvexBody Plane) {s lam : ℝ}
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlams : lam ≤ s) :
    2 * mixedArea volume (optimizerBody Q s lam) Q =
      1 + s - 2 * lam * (1 - volume.real (Q : Set Plane)) := by
  have ha : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hb : 0 ≤ s - lam := sub_nonneg.mpr hlams
  have hx : 2 * mixedArea volume unitX Q = 1 := by
    rw [mixedArea_symm, twice_mixedArea_unitX, hQh]
  have hy : 2 * mixedArea volume unitY Q = 1 := by
    rw [mixedArea_symm, twice_mixedArea_unitY, hQw]
  rw [optimizerBody, mixedArea_add_left, mixedArea_add_left,
    mixedArea_smul_left volume _ _ hlam, mixedArea_smul_left volume _ _ ha,
    mixedArea_smul_left volume _ _ hb, mixedArea_diagonal volume plane_finrank]
  nlinarith

/-- The geometric content of Lemma4.4 after the interaction body is known:
its lower bound holds for every actual A, and the stated body attains it whenever
the square-root scale fits both requested widths. -/
theorem optimizer_attains (Q : ConvexBody Plane) {s a : ℝ}
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hq : volume.real (Q : Set Plane) < 1) (ha : a ≤ s)
    (hfit : Real.sqrt ((s - a) / (1 - volume.real (Q : Set Plane))) ≤ min 1 s) :
    ∃ A : ConvexBody Plane, width A = 1 ∧ height A = s ∧
      volume.real (A : Set Plane) = a ∧
      2 * mixedArea volume A Q =
        1 + s - 2 * Real.sqrt ((s - a) * (1 - volume.real (Q : Set Plane))) := by
  let lam := Real.sqrt ((s - a) / (1 - volume.real (Q : Set Plane)))
  have hlam : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam1 : lam ≤ 1 := hfit.trans (min_le_left _ _)
  have hlams : lam ≤ s := hfit.trans (min_le_right _ _)
  have hden : 0 < 1 - volume.real (Q : Set Plane) := sub_pos.mpr hq
  have hsq : lam ^ 2 = (s - a) / (1 - volume.real (Q : Set Plane)) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ha) hden.le)
  have hprod : lam ^ 2 * (1 - volume.real (Q : Set Plane)) = s - a := by
    rw [hsq, div_mul_cancel₀ _ hden.ne']
  have hroot : lam * (1 - volume.real (Q : Set Plane)) =
      Real.sqrt ((s - a) * (1 - volume.real (Q : Set Plane))) := by
    have hnonneg : 0 ≤ lam * (1 - volume.real (Q : Set Plane)) := mul_nonneg hlam hden.le
    have hpower : (lam * (1 - volume.real (Q : Set Plane))) ^ 2 =
        (s - a) * (1 - volume.real (Q : Set Plane)) := by
      nlinarith [congrArg (fun z : ℝ => z * (1 - volume.real (Q : Set Plane))) hprod]
    rw [← hpower, Real.sqrt_sq hnonneg]
  obtain ⟨hw, hh⟩ := optimizerBody_widths Q hQw hQh hlam hlam1 hlams
  refine ⟨optimizerBody Q s lam, hw, hh, ?_, ?_⟩
  · rw [optimizerBody_area Q hQw hQh hlam hlam1 hlams, hprod]
    ring
  · rw [optimizerBody_mixedArea Q hQw hQh hlam hlam1 hlams]
    nlinarith [hroot]

theorem optimizer_attains_finiteHull (Q : ConvexBody Plane) {s a : ℝ}
    (hQpoly : PolytopeGeometry.IsFiniteHull (Q : Set Plane))
    (hQw : width Q = 1) (hQh : height Q = 1)
    (hq : volume.real (Q : Set Plane) < 1) (ha : a ≤ s)
    (hfit : Real.sqrt ((s - a) / (1 - volume.real (Q : Set Plane))) ≤ min 1 s) :
    ∃ A : ConvexBody Plane, width A = 1 ∧ height A = s ∧
      volume.real (A : Set Plane) = a ∧
      2 * mixedArea volume A Q =
        1 + s - 2 * Real.sqrt ((s - a) * (1 - volume.real (Q : Set Plane))) ∧
      PolytopeGeometry.IsFiniteHull (A : Set Plane) := by
  let lam := Real.sqrt ((s - a) / (1 - volume.real (Q : Set Plane)))
  have hlam : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam1 : lam ≤ 1 := hfit.trans (min_le_left _ _)
  have hlams : lam ≤ s := hfit.trans (min_le_right _ _)
  have hden : 0 < 1 - volume.real (Q : Set Plane) := sub_pos.mpr hq
  have hsq : lam ^ 2 = (s - a) / (1 - volume.real (Q : Set Plane)) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ha) hden.le)
  have hprod : lam ^ 2 * (1 - volume.real (Q : Set Plane)) = s - a := by
    rw [hsq, div_mul_cancel₀ _ hden.ne']
  have hroot : lam * (1 - volume.real (Q : Set Plane)) =
      Real.sqrt ((s - a) * (1 - volume.real (Q : Set Plane))) := by
    have hn : 0 ≤ lam * (1 - volume.real (Q : Set Plane)) := mul_nonneg hlam hden.le
    have hp : (lam * (1 - volume.real (Q : Set Plane))) ^ 2 =
        (s - a) * (1 - volume.real (Q : Set Plane)) := by
      nlinarith [congrArg (fun z : ℝ => z * (1 - volume.real (Q : Set Plane))) hprod]
    rw [← hp, Real.sqrt_sq hn]
  obtain ⟨hw, hh⟩ := optimizerBody_widths Q hQw hQh hlam hlam1 hlams
  refine ⟨optimizerBody Q s lam, hw, hh, ?_, ?_, optimizerBody_finiteHull Q s lam hQpoly⟩
  · rw [optimizerBody_area Q hQw hQh hlam hlam1 hlams, hprod]
    ring
  · rw [optimizerBody_mixedArea Q hQw hQh hlam hlam1 hlams]
    nlinarith [hroot]

end VolumePolynomials.PlanarCorner

end
end PlanarCornerOptimizer

@[expose] public section RightTriangleFormula

/-! # The exact three-term mixed-area formula for a right triangle

The three facet weights are determined from actual first variation, translation
balance and coordinate extrusion. No unproved triangle-area or surface-area
formula is used.
-/

noncomputable section
open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner PolytopeGeometry OAI.Paper092
open PolytopeFirstVariation

/-- Right triangle in the first quadrant bounded by the line x+y=1. -/
def unitTriangle : ConvexBody Plane where
  carrier := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}
  convex' := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,
      mul_le_mul_of_nonneg_left hy.2.2 hb]
  isCompact' := by
    have hc : IsClosed {x : Plane | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    refine (isCompact_Icc : IsCompact (Icc ((0, 0) : Plane) (1, 1))).of_isClosed_subset hc ?_
    intro x hx
    exact ⟨⟨hx.1, hx.2.1⟩, ⟨by linarith [hx.2.2, hx.2.1], by linarith [hx.2.2, hx.1]⟩⟩
  nonempty' := ⟨(0, 0), by norm_num⟩

@[simp] theorem mem_unitTriangle (x : Plane) :
    x ∈ unitTriangle ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := Iff.rfl

theorem unitTriangle_projections :
    Prod.fst '' (unitTriangle : Set Plane) = Icc (0 : ℝ) 1 ∧
      Prod.snd '' (unitTriangle : Set Plane) = Icc (0 : ℝ) 1 := by
  constructor
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩
    · intro ht
      exact ⟨(t, 0), ⟨ht.1, le_rfl, by simpa using ht.2⟩, rfl⟩
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩
    · intro ht
      exact ⟨(0, t), ⟨le_rfl, ht.1, by simpa using ht.2⟩, rfl⟩

@[simp] theorem width_unitTriangle : width unitTriangle = 1 := by
  rw [width, unitTriangle_projections.1]
  norm_num

@[simp] theorem height_unitTriangle : height unitTriangle = 1 := by
  rw [height, unitTriangle_projections.2]
  norm_num

/-- Origin and the two coordinate vertices of the unit right triangle. -/
def triangleVertices : Fin 3 → Plane := ![(0, 0), (1, 0), (0, 1)]

theorem unitTriangle_eq_convexHull :
    (unitTriangle : Set Plane) = convexHull ℝ (Set.range triangleVertices) := by
  apply subset_antisymm
  · intro x hx
    apply mem_convexHull_of_exists_fintype
      (![1 - x.1 - x.2, x.1, x.2] : Fin 3 → ℝ) triangleVertices
    · intro i
      fin_cases i
      · change 0 ≤ 1 - x.1 - x.2
        linarith [hx.2.2]
      · change 0 ≤ x.1
        exact hx.1
      · change 0 ≤ x.2
        exact hx.2.1
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero]
      ring
    · exact fun i => Set.mem_range_self i
    · ext <;> simp [triangleVertices, Fin.sum_univ_succ]
  · apply convexHull_min
    · rintro x ⟨i, rfl⟩
      fin_cases i <;> norm_num [triangleVertices, mem_unitTriangle]
    · exact unitTriangle.convex

theorem unitTriangle_finiteHull : IsFiniteHull (unitTriangle : Set Plane) :=
  ⟨Set.range triangleVertices, Set.finite_range _, unitTriangle_eq_convexHull⟩

/-- Unit right triangle translated so that its centroid is the origin. -/
def centeredTriangle : ConvexBody Plane := translateBody (-(1 / 3), -(1 / 3)) unitTriangle

/-- Three supporting functionals of the centred right triangle at unit offset. -/
def triangleNormals : Fin 3 → Plane →L[ℝ] ℝ :=
  ![normal (0, -3), normal (3, 0), normal (-3, 3)]

/-- Chosen vectors on which the three triangle normals respectively take value one. -/
def triangleRightInverse : Fin 3 → Plane :=
  ![(-(1 / 3), 0), (0, -(1 / 3)), (1 / 3, 0)]

theorem triangle_normal_unit (i : Fin 3) : triangleNormals i (triangleRightInverse i) = 1 := by
  fin_cases i <;> norm_num [triangleNormals, triangleRightInverse, normal_apply]

theorem triangleNormals_injective : Function.Injective triangleNormals := by
  intro i j hij
  have hx := congrArg (fun l : Plane →L[ℝ] ℝ => l (1, 0)) hij
  fin_cases i
  all_goals fin_cases j
  all_goals first | rfl | norm_num [triangleNormals, normal_apply] at hx

theorem triangle_halfspace_body :
    HalfspacePyramids.body triangleNormals = (centeredTriangle : Set Plane) := by
  ext x
  change (∀ i, triangleNormals i x ≤ 1) ↔ x ∈ centeredTriangle
  rw [centeredTriangle, mem_translateBody]
  change (∀ i, triangleNormals i x ≤ 1) ↔
    0 ≤ x.1 - (-(1 / 3)) ∧ 0 ≤ x.2 - (-(1 / 3)) ∧
      (x.1 - (-(1 / 3))) + (x.2 - (-(1 / 3))) ≤ 1
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    norm_num [triangleNormals, normal_apply] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hx i
    fin_cases i <;> norm_num [triangleNormals, normal_apply] <;>
      linarith [hx.1, hx.2.1, hx.2.2]

/-- Canonical facet weight of the indicated triangle edge. -/
def triangleWeight (i : Fin 3) : ℝ :=
  canonicalFacetWeight triangleNormals i (triangleRightInverse i) (triangle_normal_unit i)

theorem triangle_facet_formula (A : ConvexBody Plane) :
    2 * mixedArea volume A centeredTriangle =
      ∑ i, triangleWeight i * SupportGeometry.support (A : Set Plane) (triangleNormals i) :=
  mixedArea_facet_formula centeredTriangle triangleNormals triangleNormals_injective
    triangle_halfspace_body triangleRightInverse triangle_normal_unit A

theorem triangleWeight_value (i : Fin 3) : triangleWeight i = 1 / 3 := by
  have hx := triangle_facet_formula (pointBody (1, 0))
  have hy := triangle_facet_formula (pointBody (0, 1))
  simp only [mixedArea_point_left, mul_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    support_pointBody, triangleNormals, Matrix.cons_val_zero, Matrix.cons_val_succ,
    normal_apply, mul_one, mul_zero, zero_sub, sub_zero, add_zero] at hx hy
  have hs := triangle_facet_formula unitX
  rw [mixedArea_symm, twice_mixedArea_unitX, centeredTriangle,
    height_translate, height_unitTriangle] at hs
  norm_num [Fin.sum_univ_succ, triangleNormals, support_unitX] at hs
  norm_num at hx hy
  fin_cases i <;> norm_num <;> linarith

theorem support_third_normal (A : ConvexBody Plane) (e : Plane) :
    (1 / 3 : ℝ) * SupportGeometry.support (A : Set Plane) (normal ((3 : ℝ) • e)) =
      SupportGeometry.support (A : Set Plane) (normal e) := by
  rw [← support_smul_functional _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [smul_apply, normal_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- Exact mixed-area functional of the actual unit right triangle. -/
theorem unitTriangle_mixedArea (A : ConvexBody Plane) :
    2 * mixedArea volume A unitTriangle =
      SupportGeometry.support (A : Set Plane) (normal (0, -1)) +
      SupportGeometry.support (A : Set Plane) (normal (1, 0)) +
      SupportGeometry.support (A : Set Plane) (normal (-1, 1)) := by
  have h := triangle_facet_formula A
  rw [centeredTriangle, mixedArea_translate_right] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, triangleWeight_value,
    triangleNormals, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at h
  have h0 := support_third_normal A (0, -1)
  have h1 := support_third_normal A (1, 0)
  have h2 := support_third_normal A (-1, 1)
  have he0 : (3 : ℝ) • ((0, -1) : Plane) = (0, -3) := by ext <;> norm_num
  have he1 : (3 : ℝ) • ((1, 0) : Plane) = (3, 0) := by ext <;> norm_num
  have he2 : (3 : ℝ) • ((-1, 1) : Plane) = (-3, 3) := by ext <;> norm_num
  rw [he0] at h0
  rw [he1] at h1
  rw [he2] at h2
  linarith

end VolumePolynomials.PlanarEdges

end
end RightTriangleFormula

end Papers.HeineShephard
