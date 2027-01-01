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

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Papers.HeineShephard.VolumePolynomial.FirstVariableCoefficient
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolytopeFirstVariation
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section PolyhedralSupport

/-!
# Finite halfspace systems and generic support heights

The exceptional support vectors form a finite union of proper linear
subspaces. Outside this union every feasible active system is independent,
and at an extreme point it is an actual coordinate system. This is the
linear-algebraic content of the simple-polytope perturbation argument in
Schneider, *Convex Bodies*, Lemmas 2.4.13--2.4.14.

No assertion about mixed volumes is assumed or encoded in these definitions.
-/

noncomputable section
open Set Filter Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Intersection of the supporting halfspaces at the indicated heights. -/
def body (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Set E :=
  {x | ∀ i, l i x ≤ h i}

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem body_convex (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    Convex ℝ (body l h) := by
  have he (i : ι) : (l i).toLinearMap ⁻¹' Iic (h i) = {x : E | l i x ≤ h i} := by
    ext x
    simp only [mem_preimage, mem_Iic, ContinuousLinearMap.coe_coe, mem_ofPred_eq]
  simpa only [body, Set.ofPred_forall, he] using
    (convex_iInter fun i => (convex_Iic (h i)).linear_preimage (l i).toLinearMap)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem body_isClosed (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    IsClosed (body l h) := by
  simpa only [body, Set.ofPred_forall] using
    (isClosed_iInter fun i => isClosed_le (l i).continuous (continuous_const (y := h i)))

/-- Restrict a height vector to the chosen finite set of normal labels. -/
def restriction (s : Finset ι) : (ι → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun h i := h i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear map evaluating the selected supporting functionals simultaneously. -/
def evaluation (l : ι → E →L[ℝ] ℝ) (s : Finset ι) : E →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi (fun i : s => (l i).toLinearMap)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem restriction_apply (s : Finset ι) (h : ι → ℝ) (i : s) :
    restriction s h i = h i := rfl

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
@[simp] theorem evaluation_apply (l : ι → E →L[ℝ] ℝ)
    (s : Finset ι) (x : E) (i : s) : evaluation l s x i = l i x := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem restriction_surjective (s : Finset ι) : Function.Surjective (restriction s) := by
  classical
  intro r
  refine ⟨fun i => if hi : i ∈ s then r ⟨i, hi⟩ else 0, ?_⟩
  funext i
  simp only [restriction_apply, dite_eq_left i.property]

/-- Heights on `s` that are jointly attained by some point of the ambient
space. If the active equations are dependent, this is a proper subspace. -/
def compatibleHeights (l : ι → E →L[ℝ] ℝ) (s : Finset ι) :
    Submodule ℝ (ι → ℝ) := (evaluation l s).range.comap (restriction s)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem mem_compatibleHeights (l : ι → E →L[ℝ] ℝ) (s : Finset ι) (h : ι → ℝ) :
    h ∈ compatibleHeights l s ↔ ∃ x : E, ∀ i ∈ s, l i x = h i := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i hi => congrFun hx ⟨i, hi⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, funext fun i => hx i i.property⟩

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem compatibleHeights_ne_top (l : ι → E →L[ℝ] ℝ) (s : Finset ι)
    (hs : ¬ Function.Surjective (evaluation l s)) : compatibleHeights l s ≠ ⊤ := by
  classical
  intro heq
  apply hs
  intro r
  obtain ⟨h, hh⟩ := restriction_surjective s r
  have hm : h ∈ compatibleHeights l s := by rw [heq]; trivial
  obtain ⟨x, hx⟩ := hm
  exact ⟨x, hx.trans hh⟩

/-- Every compatible set of supporting equalities has a surjective evaluation map. -/
def Generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Prop :=
  ∀ s : Finset ι, h ∈ compatibleHeights l s →
    Function.Surjective (evaluation l s)

open scoped Classical in
omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem generic_eq_iInter (l : ι → E →L[ℝ] ℝ) :
    {h | Generic l h} = ⋂ s : Finset ι,
      if Function.Surjective (evaluation l s) then Set.univ
      else (compatibleHeights l s : Set (ι → ℝ))ᶜ := by
  classical
  ext h
  simp only [Generic, mem_ofPred_eq, mem_iInter]
  apply forall_congr'
  intro s
  by_cases hs : Function.Surjective (evaluation l s) <;> simp [hs]

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem isOpen_generic [Finite ι] (l : ι → E →L[ℝ] ℝ) : IsOpen {h | Generic l h} := by
  let := Fintype.ofFinite ι
  classical
  rw [generic_eq_iInter]
  apply isOpen_iInter_of_finite
  intro s
  split_ifs
  · exact isOpen_univ
  · exact (compatibleHeights l s).isClosed_of_finiteDimensional.isOpen_compl

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
/-- Generic support vectors occur in every nonempty open subset of the full
space of heights; no restriction of the number of facets is imposed. -/
theorem dense_generic [Finite ι] (l : ι → E →L[ℝ] ℝ) : Dense {h | Generic l h} := by
  let := Fintype.ofFinite ι
  classical
  rw [generic_eq_iInter]
  apply dense_iInter_of_isOpen
  · intro s
    split_ifs
    · exact isOpen_univ
    · exact (compatibleHeights l s).isClosed_of_finiteDimensional.isOpen_compl
  · intro s
    split_ifs with hs
    · exact dense_univ
    · apply interior_eq_empty_iff_dense_compl.mp
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hi
      exact compatibleHeights_ne_top l s hs
        ((compatibleHeights l s).eq_top_of_nonempty_interior' hi)

/-- Indices of the constraints attained with equality at x. -/
def active (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun i => l i x = h i

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
@[simp] theorem mem_active (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (x : E) (i : ι) :
    i ∈ active l h x ↔ l i x = h i := by simp [active]

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
/-- A point with the same active equalities as an extreme point must equal
that extreme point. The proof uses a two-sided sufficiently small segment. -/
theorem extreme_active_unique [Finite ι] (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {x y : E} (hx : x ∈ (body l h).extremePoints ℝ)
    (hy : ∀ i, l i x = h i → l i y = h i) : y = x := by
  let := Fintype.ofFinite ι
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      l i x < h i → l i (x + t • (y - x)) < h i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : l i x < h i
    · have ht : ∀ᶠ t : ℝ in 𝓝 0, l i (x + t • (y - x)) < h i :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hi)
      filter_upwards [ht] with t ht
      exact fun _ => ht
    · exact Filter.Eventually.of_forall fun _ hi' => (hi hi').elim
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  have hpert (t : ℝ) (ht : dist t 0 < ε) : x + t • (y - x) ∈ body l h := by
    intro i
    rcases (hx.1 i).lt_or_eq with hi | hi
    · exact (hsmall ht i hi).le
    · simp only [map_add, map_smul, map_sub, smul_eq_mul, hi, hy i hi,
        sub_self, mul_zero, add_zero, le_refl]
  have hp : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hm : dist (-(ε / 2)) 0 < ε := by simpa using hp
  have he := hx.2 (hpert (ε / 2) hp)
    (show x - (ε / 2) • (y - x) ∈ body l h by
      simpa only [neg_smul, ← sub_eq_add_neg] using hpert (-(ε / 2)) hm)
    (mem_openSegment_add_sub (𝕜 := ℝ) x ((ε / 2) • (y - x)))
  have hz : (ε / 2) • (y - x) = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (half_pos hε)))

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem active_evaluation_injective (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    Function.Injective (evaluation l (active l h v)) := by
  intro x y hxy
  have hz : v + (x - y) = v := by
    apply extreme_active_unique l h hv
    intro i hi
    have he : l i x = l i y := congrFun hxy ⟨i, (mem_active l h v i).mpr hi⟩
    simp [map_add, map_sub, hi, he]
  have hzero : x - y = 0 := add_left_cancel (hz.trans (add_zero v).symm)
  exact sub_eq_zero.mp hzero

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem active_evaluation_bijective (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    Function.Bijective (evaluation l (active l h v)) := by
  refine ⟨active_evaluation_injective l h hv, hg (active l h v) ?_⟩
  exact (mem_compatibleHeights l _ h).mpr ⟨v, fun i hi => (mem_active l h v i).mp hi⟩

/-- The finite type of sets of normals that give an ambient coordinate system. -/
def BasisIndex (l : ι → E →L[ℝ] ℝ) :=
  {s : Finset ι // Function.Bijective (evaluation l s)}

instance basisIndexFintype (l : ι → E →L[ℝ] ℝ) : Fintype (BasisIndex l) := by
  classical
  change Fintype {s : Finset ι // Function.Bijective (evaluation l s)}
  exact Fintype.ofFinite _

/-- Continuous coordinate isomorphism furnished by a basis of normal functionals. -/
def coordinates (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) : E ≃L[ℝ] (b.val → ℝ) :=
  (LinearEquiv.ofBijective (evaluation l b.val) b.property).toContinuousLinearEquiv

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem coordinates_apply (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (x : E) (i : b.val) : coordinates l b x i = l i x := rfl

/-- Vertex candidate obtained by solving the selected supporting equalities. -/
def vertexMap (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) : (ι → ℝ) →L[ℝ] E :=
  ((coordinates l b).symm.toLinearMap.comp (restriction b.val)).toContinuousLinearMap

omit [DecidableEq ι] in
@[simp] theorem vertexMap_active (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) (i : b.val) : l i (vertexMap l b h) = h i := by
  change (coordinates l b ((coordinates l b).symm (restriction b.val h))) i = h i
  simp only [ContinuousLinearEquiv.apply_symm_apply, restriction_apply]

omit [DecidableEq ι] in
theorem vertexMap_unique (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) {x : E} (hx : ∀ i ∈ b.val, l i x = h i) :
    vertexMap l b h = x := by
  apply (coordinates l b).injective
  funext i
  exact (vertexMap_active l b h i).trans (hx i i.property).symm

omit [DecidableEq ι] in
theorem extreme_eq_vertexMap (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    ∃ b : BasisIndex l, vertexMap l b h = v := by
  refine ⟨⟨active l h v, active_evaluation_bijective l h hg hv⟩, ?_⟩
  exact vertexMap_unique l _ h (fun i hi => (mem_active l h v i).mp hi)

omit [DecidableEq ι] in
theorem vertexMap_mem_extremePoints (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (h : ι → ℝ) (hv : vertexMap l b h ∈ body l h) :
    vertexMap l b h ∈ (body l h).extremePoints ℝ := by
  refine ⟨hv, ?_⟩
  intro x hx y hy hseg
  apply (coordinates l b).injective
  funext i
  have he : IsExposed ℝ (body l h) ((l i).toExposed (body l h)) :=
    ContinuousLinearMap.toExposed.isExposed
  have hve : vertexMap l b h ∈ (l i).toExposed (body l h) := by
    refine ⟨hv, fun z hz => ?_⟩
    rw [vertexMap_active]
    exact hz i
  have hxe := he.isExtreme.left_mem_of_mem_openSegment hx hy hve hseg
  have hmax := hxe.2 (vertexMap l b h) hv
  rw [vertexMap_active] at hmax
  exact (le_antisymm (hx i) hmax).trans (vertexMap_active l b h i).symm

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem finite_extremePoints [Finite ι] (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    ((body l h).extremePoints ℝ).Finite := by
  let := Fintype.ofFinite ι
  have hinj : Set.InjOn (active l h) ((body l h).extremePoints ℝ) := by
    intro x hx y _ hxy
    apply (extreme_active_unique l h hx ?_).symm
    intro i hi
    have hm := (mem_active l h x i).mpr hi
    rw [hxy] at hm
    exact (mem_active l h y i).mp hm
  exact (Set.toFinite (Set.univ : Set (Finset ι))).of_injOn
    (fun _ _ => Set.mem_univ _) hinj

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem body_eq_convexHull_extremePoints [Finite ι] (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact (body l h)) :
    body l h = convexHull ℝ ((body l h).extremePoints ℝ) := by
  let := Fintype.ofFinite ι
  have he := closure_convexHull_extremePoints hc (body_convex l h)
  rw [(finite_extremePoints l h).isClosed_convexHull ℝ |>.closure_eq] at he
  exact he.symm

omit [DecidableEq ι] in
theorem generic_active_card (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) {v : E} (hv : v ∈ (body l h).extremePoints ℝ) :
    (active l h v).card = finrank ℝ E := by
  let b : BasisIndex l := ⟨active l h v, active_evaluation_bijective l h hg hv⟩
  have he := (coordinates l b).toLinearEquiv.finrank_eq
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using he.symm

end VolumePolynomials.PolyhedralSupport

end
end PolyhedralSupport

@[expose] public section FacetWeightPyramid

/-!
# First variation in fixed, unnormalized facet coordinates

The normalization is justified through actual pyramid volumes. For a facet
at normalized height one, its first-variation weight is the ambient dimension
times its radial pyramid volume. Computing that same pyramid in a fixed
unnormalized frame multiplies the fixed facet weight by its height. The
inverse height in the support function cancels it. Thus no identification of
different kernel measures is assumed or hidden in a change of coordinates.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

-- Let the explicitly supplied kernel measure choose its Borel measurable
-- structure before the generic measurable-space instance for a subtype.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace VolumePolynomials.FacetWeightPyramid

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeFirstVariation
open OAI.Paper092

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [Nontrivial E] [Fintype ι] in
theorem facetWeight_eq_dimension_mul_pyramid
    (l : ι → E →L[ℝ] ℝ)
    [∀ i, MeasureSpace (LinearMap.ker (l i).toLinearMap)]
    [∀ i, BorelSpace (LinearMap.ker (l i).toLinearMap)]
    [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))]
    (hS : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1) :
    facetWeight l i v hv = (finrank ℝ E : ℝ) *
      volume.real (PyramidVolume.radialHull (face l i)) := by
  have he := PyramidVolume.realVolume_radialHull_of_equiv
    (continuousEquiv (l i) v hv) (face_compact l hS i)
    (fun x hx => (show l i x = 1 from hx.2))
  rw [← facetBase_eq_image l i v hv, abs_one, mul_one,
    finrank_kernel_add_one (l i) v hv] at he
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by
    have hn : finrank ℝ E ≠ 0 := by
      rw [← finrank_kernel_add_one (l i) v hv]
      omega
    exact_mod_cast hn
  rw [he, facetWeight]
  field_simp [hd]

omit [Nontrivial E] [Fintype ι] in
theorem canonicalFacetWeight_eq_dimension_mul_pyramid
    (l : ι → E →L[ℝ] ℝ) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1) :
    canonicalFacetWeight l i v hv = (finrank ℝ E : ℝ) *
      volume.real (PyramidVolume.radialHull (face l i)) := by
  let : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
  let : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
    fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
  exact facetWeight_eq_dimension_mul_pyramid l hS i v hv

/-- Supporting functional scaled by the reciprocal of its height. -/
def normalized (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : E →L[ℝ] ℝ :=
  (h i)⁻¹ • u i

/-- Face on which the ith support inequality is attained. -/
def fixedFace (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : Set E :=
  {x | x ∈ PolyhedralSupport.body u h ∧ u i x = h i}

omit [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem normalized_body (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) : body (normalized u h) = PolyhedralSupport.body u h := by
  ext x
  apply forall_congr'
  intro i
  change (h i)⁻¹ * u i x ≤ 1 ↔ u i x ≤ h i
  rw [← div_eq_inv_mul, div_le_one (hp i)]

omit [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem normalized_face (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (i : ι) : face (normalized u h) i = fixedFace u h i := by
  ext x
  change (x ∈ body (normalized u h) ∧ (h i)⁻¹ * u i x = 1) ↔ _
  rw [normalized_body u h hp, ← div_eq_inv_mul, div_eq_one_iff_eq (hp i).ne']
  rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem normalized_injective (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i)
    (hrel : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j) :
    Function.Injective (normalized u h) := by
  intro i j hij
  apply hrel i j (div_pos (hp i) (hp j))
  have he := congrArg (fun f : E →L[ℝ] ℝ => h i • f) hij
  simpa only [normalized, smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul,
    div_eq_mul_inv] using he

omit [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem normalized_unit (u : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hp : ∀ i, 0 < h i) (i : ι) (v : E) (hv : u i v = 1) :
    normalized u h i (h i • v) = 1 := by
  simp only [normalized, smul_apply, map_smul, smul_eq_mul,
    hv, mul_one, mul_inv_cancel₀ (hp i).ne']

section FixedMeasures

variable (u : ι → E →L[ℝ] ℝ)
  [∀ i, MeasureSpace (LinearMap.ker (u i).toLinearMap)]
  [∀ i, BorelSpace (LinearMap.ker (u i).toLinearMap)]
  [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (u i).toLinearMap))]

/-- Facet expressed in the kernel coordinates of the chosen transverse frame. -/
def fixedFacetBase (h : ι → ℝ) (i : ι) (v : E) (hv : u i v = 1) :
    Set (LinearMap.ker (u i).toLinearMap) :=
  Prod.snd '' (continuousEquiv (u i) v hv '' fixedFace u h i)

/-- Facet base volume multiplied by the change-of-frame factor. -/
def fixedFacetWeight (h : ι → ℝ) (i : ι) (v : E) (hv : u i v = 1) : ℝ :=
  (volumeFactor (continuousEquiv (u i) v hv) : ℝ) * volume.real (fixedFacetBase u h i v hv)

omit [Nontrivial E] [Fintype ι] in
theorem dimension_mul_pyramid_eq_height_mul_weight
    (h : ι → ℝ) (hp : ∀ i, 0 < h i) (hS : IsCompact (PolyhedralSupport.body u h))
    (i : ι) (v : E) (hv : u i v = 1) :
    (finrank ℝ E : ℝ) * volume.real (PyramidVolume.radialHull (fixedFace u h i)) =
      h i * fixedFacetWeight u h i v hv := by
  have hface : IsCompact (fixedFace u h i) :=
    hS.inter_right (isClosed_eq (u i).continuous continuous_const)
  have he := PyramidVolume.realVolume_radialHull_of_equiv
    (continuousEquiv (u i) v hv) hface (fun x hx => hx.2)
  rw [abs_of_pos (hp i), finrank_kernel_add_one (u i) v hv] at he
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by
    have hn : finrank ℝ E ≠ 0 := by
      rw [← finrank_kernel_add_one (u i) v hv]
      omega
    exact_mod_cast hn
  rw [he, fixedFacetWeight, fixedFacetBase]
  field_simp [hd]

omit [Nontrivial E] [Fintype ι] in
theorem normalized_weight_mul_support (h : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hS : IsCompact (PolyhedralSupport.body u h)) (i : ι) (v : E) (hv : u i v = 1)
    (A : Set E) :
    canonicalFacetWeight (normalized u h) i (h i • v) (normalized_unit u h hp i v hv) *
      SupportGeometry.support A (normalized u h i) =
        fixedFacetWeight u h i v hv * SupportGeometry.support A (u i) := by
  have hSn : IsCompact (body (normalized u h)) := by rwa [normalized_body u h hp]
  rw [canonicalFacetWeight_eq_dimension_mul_pyramid (normalized u h) hSn,
    normalized_face u h hp,
    dimension_mul_pyramid_eq_height_mul_weight u h hp hS i v hv]
  have hs : SupportGeometry.support A (normalized u h i) =
      (h i)⁻¹ * SupportGeometry.support A (u i) := by
    unfold SupportGeometry.support normalized
    rw [show ((h i)⁻¹ • u i) '' A = (h i)⁻¹ • (u i '' A) by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_apply];
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨u i x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩]
    simpa only [smul_eq_mul] using
      Real.sSup_smul_of_nonneg (inv_nonneg.mpr (hp i).le) (u i '' A)
  rw [hs]
  field_simp [(hp i).ne']

/-- First variation with arbitrary positive heights and fixed lower-dimensional
kernel spaces. Every weight is a literal frame factor times a literal facet
measure, so it is suitable for exact coefficient comparison. -/
theorem first_variation_fixed_heights
    (h : ι → ℝ) (hp : ∀ i, 0 < h i)
    (hrel : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j)
    (hS : IsCompact (PolyhedralSupport.body u h))
    (v : ι → E) (hv : ∀ i, u i (v i) = 1)
    {A : Set E} (hAc : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (PolyhedralSupport.body u h + t • A))
      (∑ i, fixedFacetWeight u h i (v i) (hv i) * SupportGeometry.support A (u i))
      (Ioi 0) 0 := by
  have hSn : IsCompact (body (normalized u h)) := by rwa [normalized_body u h hp]
  have hd := PolytopeFirstVariation.first_variation (normalized u h)
    (normalized_injective u h hp hrel) hSn (fun i => h i • v i)
    (fun i => normalized_unit u h hp i (v i) (hv i)) hAc hA hAne
  rw [normalized_body u h hp] at hd
  have he : (∑ i, canonicalFacetWeight (normalized u h) i (h i • v i)
      (normalized_unit u h hp i (v i) (hv i)) * SupportGeometry.support A (normalized u h i)) =
      ∑ i, fixedFacetWeight u h i (v i) (hv i) * SupportGeometry.support A (u i) :=
    Finset.sum_congr rfl (fun i _ => normalized_weight_mul_support u h hp hS i (v i) (hv i) A)
  rw [he] at hd
  exact hd

end FixedMeasures
end VolumePolynomials.FacetWeightPyramid

end
end FacetWeightPyramid

@[expose] public section MixedFacetIdentity

/-! # The mixed-facet identity from genuine first variation

The first-variable coefficient is identified on the entire positive orthant,
then its squarefree coefficient is extracted. Lower-dimensional coefficient
nonnegativity comes from the proved volume-polynomial theorem, not from
pointwise comparison of unrelated polynomials.
-/

noncomputable section
open Set Filter MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092
open LinearFrame FacetWeightPyramid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Volume conversion factor for the splitting into height and kernel coordinates. -/
def facetFrameFactor (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) : ℝ :=
  letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  letI : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  volumeFactor (continuousEquiv l v hv)

omit [Nontrivial E] in
theorem facetFrameFactor_nonneg (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 ≤ facetFrameFactor l v hv := by
  let : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  let : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  exact NNReal.coe_nonneg _

/-- Support-weighted sum of the facet volume polynomials in the first variation. -/
def facetDerivativePolynomial {n : ℕ} (K : Fin n → ConvexBody E)
    (D : FixedFacets (fun j => (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, C (facetFrameFactor (D.normal i) (v i) (hv i) *
      SupportGeometry.support (A : Set E) (D.normal i)) *
    volumePolynomial (kernelMeasure (D.normal i))
      (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))

theorem firstVariableCoefficient_eq_facetPolynomial {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    firstVariableCoefficient (volumePolynomial volume (Fin.cons A K)) =
      facetDerivativePolynomial K D v hv A := by
  classical
  let : ∀ i, MeasureSpace (LinearMap.ker (D.normal i).toLinearMap) :=
    fun i => ⟨kernelMeasure (D.normal i)⟩
  let : ∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (D.normal i).toLinearMap)) :=
    fun i => kernelMeasure_isAddHaarMeasure (D.normal i)
  apply MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ)) (fun _ => Ioi_infinite 0)
  intro t ht'
  have ht : ∀ j, 0 < t j := fun j => ht' j (mem_univ j)
  have hp : ∀ i, 0 < D.height t i :=
    D.height_pos (fun j => (K j).isCompact) h0 hint t ht
  have hbody : PolyhedralSupport.body D.normal (D.height t) =
      (↑(∑ j, t j • K j) : Set E) := by
    rw [coe_sum_body]
    exact (D.body_eq t ht).symm
  have hS : IsCompact (PolyhedralSupport.body D.normal (D.height t)) := by
    rw [hbody]
    exact (∑ j, t j • K j).isCompact
  have hface (i : Fin D.count) : fixedFace D.normal (D.height t) i =
      (D.normal i).toExposed (∑ j, t j • (K j : Set E)) := by
    have hc : IsCompact (∑ j, t j • (K j : Set E)) := by
      simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
    have hn : (∑ j, t j • (K j : Set E)).Nonempty := by
      simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).nonempty
    rw [exposed_eq_support_level hc hn,
      ← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]
    unfold fixedFace
    rw [hbody, coe_sum_body]
    rfl
  have hbase (i : Fin D.count) : fixedFacetBase D.normal (D.height t) i (v i) (hv i) =
      (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
        Set (LinearMap.ker (D.normal i).toLinearMap)) := by
    rw [fixedFacetBase, hface, image_exposed_positive_sum K _ _ _ t ht]
  have hd := first_variation_fixed_heights D.normal (D.height t) hp
    D.positive_ray_injective hS v hv A.isCompact A.convex A.nonempty
  rw [hbody] at hd
  have he := eval_firstVariableCoefficient_eq_of_volume_derivative volume A K t
    (fun j => (ht j).le) hd
  rw [he]
  simp only [facetDerivativePolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i hi
  rw [volumePolynomial_eval (kernelMeasure (D.normal i)) _ t (fun j => (ht j).le)]
  rw [fixedFacetWeight, hbase]
  let q : ℝ := (kernelMeasure (D.normal i)).real
    (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
      Set (LinearMap.ker (D.normal i).toLinearMap))
  change (facetFrameFactor (D.normal i) (v i) (hv i) * q) *
      SupportGeometry.support (A : Set E) (D.normal i) =
    (facetFrameFactor (D.normal i) (v i) (hv i) *
      SupportGeometry.support (A : Set E) (D.normal i)) * q
  ring

/-- The genuine mixed-facet identity. The `(n+1)` factor is the exact factorial
normalization in the definition of mixed volume. -/
theorem mixedVolume_facet_identity {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1) (A : ConvexBody E) :
    ((n + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
      ∑ i, facetFrameFactor (D.normal i) (v i) (hv i) *
        SupportGeometry.support (A : Set E) (D.normal i) *
        mixedVolume (kernelMeasure (D.normal i))
          (fun j => kernelBody (K j) (D.normal i) (v i) (hv i)) := by
  classical
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (squarefreeExponent n))
    (firstVariableCoefficient_eq_facetPolynomial K D h0 hint v hv A)
  simp only [firstVariableCoefficient_squarefree, facetDerivativePolynomial,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hc
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  calc
    ((n + 1 : ℕ) : ℝ) * mixedVolume volume (Fin.cons A K) =
        (volumePolynomial volume (Fin.cons A K)).coeff (squarefreeExponent (n + 1)) /
          (n.factorial : ℝ) := by
      rw [mixedVolume, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hn, hn1]
    _ = (∑ i, facetFrameFactor (D.normal i) (v i) (hv i) *
        SupportGeometry.support (A : Set E) (D.normal i) *
        (volumePolynomial (kernelMeasure (D.normal i))
          (fun j => kernelBody (K j) (D.normal i) (v i) (hv i))).coeff
            (squarefreeExponent n)) / (n.factorial : ℝ) := congrArg (fun x => x / _) hc
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      unfold mixedVolume
      ring

/-- Monotonicity in the first argument, for a finite background facet family.
Nonnegativity is coefficientwise on the lower-dimensional volume polynomials. -/
theorem mixedVolume_mono_first_of_fixedFacets {n : ℕ}
    (K : Fin n → ConvexBody E) (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1)
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume volume (Fin.cons A K) ≤ mixedVolume volume (Fin.cons B K) := by
  apply Iff.mp (mul_le_mul_iff_right₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ)))
  rw [mixedVolume_facet_identity K D h0 hint v hv A,
    mixedVolume_facet_identity K D h0 hint v hv B]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_left _ (facetFrameFactor_nonneg _ _ _)
    exact SupportGeometry.support_le A.nonempty (D.normal i)
      (fun x hx => SupportGeometry.le_support B.isCompact (D.normal i) (hAB hx))
  · exact mixedVolume_nonnegative (kernelMeasure (D.normal i)) _

theorem mixedVolume_mono_first_of_finite_polytopes {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ j, IsFiniteHull (K j : Set E))
    (h0 : ∀ j, (0 : E) ∈ K j) (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume volume (Fin.cons A K) ≤ mixedVolume volume (Fin.cons B K) := by
  classical
  obtain ⟨D⟩ := exists_fixedFacets (fun j => (K j : Set E)) hK
    (fun j => (K j).nonempty) ⟨0, hint⟩
  choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
  exact mixedVolume_mono_first_of_fixedFacets K D h0 hint v hv A B hAB

end VolumePolynomials.PolytopeGeometry

end
end MixedFacetIdentity

end Papers.HeineShephard
