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
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section PolytopeRadialGeometry

/-! # Radial fibers of an actual Minkowski perturbation

The old polytope is the literal bounded intersection `lᵢ x ≤ 1`. At a point
lying on exactly one old facet, a maximizer of that facet functional on the
added body gives the exact moving radial endpoint for all sufficiently small
nonnegative parameters. This is the geometric input to first variation;
no mixed-volume or first-variation formula is assumed.
-/

noncomputable section
open Set Filter
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials.PolytopeRadialGeometry

open HalfspacePyramids

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

omit [Fintype ι] in
theorem convex_body (l : ι → E →L[ℝ] ℝ) : Convex ℝ (body l) := by
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)
  simpa only [mul_one, hab] using h

omit [Fintype ι] in
theorem mem_smul_body_iff (l : ι → E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (x : E) :
    x ∈ r • body l ↔ ∀ i, l i x ≤ r := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa only [map_smul, smul_eq_mul, mul_one] using
      mul_le_mul_of_nonneg_left (hy i) hr.le
  · intro hx
    refine ⟨r⁻¹ • x, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    intro i
    rw [map_smul, smul_eq_mul]
    simpa only [inv_mul_cancel₀ hr.ne'] using
      mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hr.le)

omit [Fintype ι] in
theorem body_subset_add_smul (l : ι → E →L[ℝ] ℝ) {A : Set E}
    (hA0 : (0 : E) ∈ A) (t : ℝ) : body l ⊆ body l + t • A := by
  intro x hx
  exact ⟨x, hx, 0, ⟨0, hA0, by simp⟩, add_zero x⟩

omit [Fintype ι] in
theorem add_smul_subset_smul_body (l : ι → E →L[ℝ] ℝ) {A : Set E}
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hbound : ∀ i a, a ∈ A → l i a ≤ C) :
    body l + t • A ⊆ (1 + t * C) • body l := by
  rintro x ⟨s, hs, z, ⟨a, ha, rfl⟩, rfl⟩
  apply Iff.mpr (mem_smul_body_iff l (by positivity) _)
  intro i
  change l i (s + t • a) ≤ 1 + t * C
  rw [map_add, map_smul, smul_eq_mul]
  exact add_le_add (hs i) (mul_le_mul_of_nonneg_left (hbound i a ha) ht)

omit [Fintype ι] in
/-- The candidate endpoint is obtained by translating an old facet point back
by an actual support maximizer. All inactive inequalities remain strict locally. -/
theorem eventually_radial_endpoint_mem [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (i : ι) {q a : E}
    (hq : q ∈ face l i) (hstrict : ∀ j, j ≠ i → l j q < 1)
    {A : Set E} (ha : a ∈ A) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t * l i a) • q ∈ body l + t • A := by
  let := Fintype.ofFinite ι
  have hall : ∀ j, ∀ᶠ t : ℝ in 𝓝 0,
      l j ((1 + t * l i a) • q - t • a) ≤ 1 := by
    intro j
    by_cases hji : j = i
    · subst j
      exact Eventually.of_forall fun t => by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hq.2]
        linarith
    · have hc : Continuous (fun t : ℝ => l j ((1 + t * l i a) • q - t • a)) := by
        fun_prop
      have hh : l j ((1 + (0 : ℝ) * l i a) • q - (0 : ℝ) • a) < 1 := by
        simpa using hstrict j hji
      exact (hc.continuousAt.eventually (Iio_mem_nhds hh)).mono fun _ h => h.le
  filter_upwards [Filter.eventually_all.mpr hall] with t ht
  refine ⟨(1 + t * l i a) • q - t • a, ht, t • a, ⟨a, ha, rfl⟩, ?_⟩
  exact sub_add_cancel _ _

omit [Fintype ι] in
/-- At almost every old facet point, every nonnegative radial coordinate has
the exact interval-membership description for a small positive perturbation. -/
theorem eventually_radial_mem_iff [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (i : ι) {q a : E}
    (hq : q ∈ face l i) (hstrict : ∀ j, j ≠ i → l j q < 1)
    {A : Set E} (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a) :
    ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ r : ℝ, 0 ≤ r →
      (r • q ∈ body l + t • A ↔ r ≤ 1 + t * l i a) := by
  let := Fintype.ofFinite ι
  have hc : 0 ≤ l i a := by simpa using hmax 0 hA0
  have hend : ∀ᶠ t : ℝ in 𝓝[≥] 0,
      (1 + t * l i a) • q ∈ body l + t • A :=
    (eventually_radial_endpoint_mem l i hq hstrict ha).filter_mono nhdsWithin_le_nhds
  filter_upwards [hend, self_mem_nhdsWithin] with t ht htn
  have ht0 : 0 ≤ t := htn
  have hlam : 0 < 1 + t * l i a := by positivity
  have hzero : (0 : E) ∈ body l + t • A :=
    body_subset_add_smul l hA0 t (zero_mem_body l)
  have hconv : Convex ℝ (body l + t • A) := (convex_body l).add (hA.smul t)
  intro r hr
  constructor
  · rintro ⟨s, hs, z, ⟨b, hb, rfl⟩, heq⟩
    have hli := congrArg (l i) heq
    simp only [map_add, map_smul, smul_eq_mul, hq.2, mul_one] at hli
    have hb' := mul_le_mul_of_nonneg_left (hmax b hb) ht0
    linarith [hs i]
  · intro hrlam
    have hratio : r / (1 + t * l i a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr hlam.le, (div_le_one hlam).mpr hrlam⟩
    have hm := hconv.smul_mem_of_zero_mem hzero ht hratio
    simpa only [smul_smul, div_mul_cancel₀ _ hlam.ne'] using hm

omit [Fintype ι] in
/-- Compactness supplies a genuine uniform bound on every normal, independent
of the boundary point and of the perturbation parameter. -/
theorem exists_uniform_normal_bound [Finite ι]
    (l : ι → E →L[ℝ] ℝ) {A : Set E} (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, a ∈ A → |l i a| ≤ C := by
  let := Fintype.ofFinite ι
  classical
  obtain ⟨R, hR, hbound⟩ := hA.isBounded.exists_pos_norm_le
  refine ⟨R * ∑ j, ‖l j‖, mul_nonneg hR.le (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro i a ha
  have hnorm : ‖l i‖ ≤ ∑ j, ‖l j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (l j)) (Finset.mem_univ i)
  calc
    |l i a| = ‖l i a‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖l i‖ * ‖a‖ := (l i).le_opNorm a
    _ ≤ ‖l i‖ * R := mul_le_mul_of_nonneg_left (hbound a ha) (norm_nonneg _)
    _ ≤ (∑ j, ‖l j‖) * R := mul_le_mul_of_nonneg_right hnorm hR.le
    _ = _ := mul_comm _ _

end VolumePolynomials.PolytopeRadialGeometry

end
end PolytopeRadialGeometry

@[expose] public section FacetAlmostEverywhere

/-! # Null exceptional sets in the actual facet Haar measure

Distinct normalized facet functionals cut a proper affine subspace of the
chosen facet coordinates. Thus almost every point of each old facet satisfies
all the other defining inequalities strictly. This is a statement in the
lower-dimensional Haar measure, not merely an ambient null-set assertion.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.FacetAlmostEverywhere

open HalfspacePyramids LinearFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine section in the kernel of l cut out by the translated equation m(v+y)=1. -/
def facetCut (l m : E →L[ℝ] ℝ) (v : E) :
    AffineSubspace ℝ (LinearMap.ker l.toLinearMap) where
  carrier := {y | m (v + y.val) = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    change m (v + (c • (p₁.val - p₂.val) + p₃.val)) = 1
    change m (v + p₁.val) = 1 at h₁
    change m (v + p₂.val) = 1 at h₂
    change m (v + p₃.val) = 1 at h₃
    simp only [map_add] at h₁ h₂ h₃
    have he : m p₁.val = m p₂.val := by linarith
    simpa only [map_add, map_smul, map_sub, smul_eq_mul, he, sub_self,
      mul_zero, zero_add] using h₃

theorem facetCut_ne_top (l m : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (hlm : l ≠ m) : facetCut l m v ≠ ⊤ := by
  intro htop
  have hall : ∀ y : LinearMap.ker l.toLinearMap, m (v + y.val) = 1 := by
    intro y
    have hy : y ∈ facetCut l m v := by rw [htop]; trivial
    exact hy
  have hmv : m v = 1 := by simpa using hall 0
  have hker : ∀ y : LinearMap.ker l.toLinearMap, m y.val = 0 := by
    intro y
    have h := hall y
    rw [map_add, hmv] at h
    linarith
  apply hlm
  ext x
  have h := hker (kernelPart l v hv x)
  rw [kernelPart_coe, map_sub, map_smul, smul_eq_mul, hmv, mul_one] at h
  exact (sub_eq_zero.mp h).symm

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem measure_facetCut_eq_zero (l m : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (hlm : l ≠ m)
    [MeasurableSpace (LinearMap.ker l.toLinearMap)]
    [BorelSpace (LinearMap.ker l.toLinearMap)]
    (μ : Measure (LinearMap.ker l.toLinearMap))
    [Measure.IsAddHaarMeasure μ] :
    μ {y : LinearMap.ker l.toLinearMap | m (v + y.val) = 1} = 0 :=
  Measure.addHaar_affineSubspace μ (facetCut l m v) (facetCut_ne_top l m v hv hlm)

variable {ι : Type*} [Fintype ι]

/-- Points of the body in the chosen facet frame translated into the kernel. -/
def facetBase (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) :
    Set (LinearMap.ker (l i).toLinearMap) :=
  {y | v + y.val ∈ body l}

omit [Fintype ι] in
theorem facetBase_eq_image (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) :
    facetBase l i v = Prod.snd '' (continuousEquiv (l i) v hv '' face l i) := by
  ext y
  constructor
  · intro hy
    refine ⟨continuousEquiv (l i) v hv (v + y.val), ?_, ?_⟩
    · exact ⟨v + y.val, ⟨hy, by simp [map_add, hv]⟩, rfl⟩
    · apply Subtype.ext
      change v + y.val - l i (v + y.val) • v = y.val
      have hy0 : l i y.val = 0 := y.property
      simp only [map_add, hv, hy0, add_zero, one_smul]
      abel
  · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
    change v + (x - l i x • v) ∈ body l
    have he : v + (x - v) = x := by abel
    simpa only [hx.2, one_smul, he] using hx.1

omit [Fintype ι] in
theorem facetBase_compact (l : ι → E →L[ℝ] ℝ)
    (hC : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1) :
    IsCompact (facetBase l i v) := by
  rw [facetBase_eq_image l i v hv]
  exact ((face_compact l hC i).image (continuousEquiv (l i) v hv).continuous).image
    continuous_snd

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem facetBase_point_mem_face (l : ι → E →L[ℝ] ℝ)
    (i : ι) (v : E) (hv : l i v = 1)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v) :
    v + y.val ∈ face l i :=
  ⟨hy, by simp [map_add, hv]⟩

omit [Fintype ι] in
/-- Exceptional intersections with other facets have zero measure in the
actual kernel coordinates, including redundant and lower-dimensional facets. -/
theorem ae_strict_other_facets [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l)
    (hC : IsCompact (body l)) (i : ι) (v : E) (hv : l i v = 1)
    [MeasurableSpace (LinearMap.ker (l i).toLinearMap)]
    [BorelSpace (LinearMap.ker (l i).toLinearMap)]
    (μ : Measure (LinearMap.ker (l i).toLinearMap)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ y ∂μ.restrict (facetBase l i v), ∀ j, j ≠ i → l j (v + y.val) < 1 := by
  let := Fintype.ofFinite ι
  have hall : ∀ j, ∀ᵐ y ∂μ, j ≠ i → l j (v + y.val) ≠ 1 := by
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h => (h hji).elim
    · have hnull := measure_facetCut_eq_zero (l i) (l j) v hv
        (fun h => hji (hl h).symm) μ
      have hne : ∀ᵐ y ∂μ, l j (v + y.val) ≠ 1 := by
        rw [ae_iff]
        simpa only [not_not] using hnull
      exact hne.mono fun _ h _ => h
  have hne : ∀ᵐ y ∂μ, ∀ j, j ≠ i → l j (v + y.val) ≠ 1 :=
    Filter.eventually_all.mpr hall
  filter_upwards [ae_restrict_mem (facetBase_compact l hC i v hv).measurableSet,
    ae_restrict_of_ae hne] with y hy hyne
  intro j hji
  exact lt_of_le_of_ne (hy j) (hyne j hji)

end FiniteDimensional
end VolumePolynomials.FacetAlmostEverywhere

end
end FacetAlmostEverywhere

@[expose] public section ClippedConeVolume

/-! # Fubini formula for a fixed cone clipped by a moving compact set

The radial integration coordinates are over a fixed old facet. Consequently
no continuity of a moving radial function is needed for first variation.
-/

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal Pointwise

namespace VolumePolynomials.ClippedConeVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Map sending a radial parameter and a base point to the corresponding scaled slice. -/
def radialMap (p : ℝ × E) : ℝ × E := (p.1, p.1 • p.2)

theorem continuous_radialMap : Continuous (radialMap (E := E)) := by
  unfold radialMap
  fun_prop

/-- Radial cone over A up to height R intersected with the clipping set K. -/
def clippedCone (R : ℝ) (A : Set E) (K : Set (ℝ × E)) : Set (ℝ × E) :=
  (radialMap '' (Icc (0 : ℝ) R ×ˢ A)) ∩ K

theorem clippedCone_compact {R : ℝ} {A : Set E} (hA : IsCompact A)
    {K : Set (ℝ × E)} (hK : IsClosed K) : IsCompact (clippedCone R A K) :=
  ((isCompact_Icc.prod hA).image continuous_radialMap).inter_right hK

theorem clippedCone_fiber (R : ℝ) (A : Set E) (K : Set (ℝ × E)) (r : ℝ) :
    Prod.mk r ⁻¹' clippedCone R A K =
      if r ∈ Icc (0 : ℝ) R then
        r • {x : E | x ∈ A ∧ radialMap (r, x) ∈ K} else ∅ := by
  classical
  by_cases hr : r ∈ Icc (0 : ℝ) R
  · rw [ite_eq_left hr]
    ext y
    constructor
    · rintro ⟨⟨⟨s, x⟩, ⟨hs, hx⟩, heq⟩, hyK⟩
      have hsr : s = r := congrArg Prod.fst heq
      subst s
      have hxy : r • x = y := congrArg Prod.snd heq
      refine ⟨x, ⟨hx, ?_⟩, hxy⟩
      simpa only [radialMap, hxy] using hyK
    · rintro ⟨x, ⟨hxA, hxK⟩, rfl⟩
      exact ⟨⟨(r, x), ⟨hr, hxA⟩, rfl⟩, hxK⟩
  · rw [ite_eq_right hr]
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨⟨s, x⟩, ⟨hs, hx⟩, heq⟩, hyK⟩
    have hsr : s = r := congrArg Prod.fst heq
    exact hr (hsr ▸ hs)

/-- Power of the radial parameter restricted to points mapping into K. -/
def radialWeight (k : ℕ) (K : Set (ℝ × E)) : ℝ × E → ℝ≥0∞ :=
  (radialMap ⁻¹' K).indicator (fun p => ENNReal.ofReal (p.1 ^ k))

section Measure

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem measurable_radialWeight (k : ℕ) {K : Set (ℝ × E)}
    (hK : MeasurableSet K) : Measurable (radialWeight k K) := by
  apply Measurable.indicator (by fun_prop)
  exact hK.preimage continuous_radialMap.measurable

theorem clippedCone_fiber_measure (R : ℝ) (A : Set E) (K : Set (ℝ × E)) (r : ℝ) :
    volume (Prod.mk r ⁻¹' clippedCone R A K) =
      (Icc (0 : ℝ) R).indicator
        (fun s => ENNReal.ofReal (s ^ finrank ℝ E) *
          volume {x : E | x ∈ A ∧ radialMap (s, x) ∈ K}) r := by
  classical
  rw [clippedCone_fiber]
  by_cases hr : r ∈ Icc (0 : ℝ) R
  · rw [ite_eq_left hr, Set.indicator_of_mem hr,
      Measure.addHaar_smul_of_nonneg volume hr.1]
  · simp only [ite_eq_right hr, measure_empty, Set.indicator_of_notMem hr]

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem lintegral_radialWeight (k : ℕ) (A : Set E) {K : Set (ℝ × E)}
    (hK : MeasurableSet K) (r : ℝ) :
    (∫⁻ x in A, radialWeight k K (r, x)) =
      ENNReal.ofReal (r ^ k) * volume {x : E | x ∈ A ∧ radialMap (r, x) ∈ K} := by
  have hm : MeasurableSet {x : E | radialMap (r, x) ∈ K} :=
    hK.preimage (continuous_radialMap.comp (continuous_const.prodMk continuous_id)).measurable
  have heq : (fun x : E => radialWeight k K (r, x)) =
      {x : E | radialMap (r, x) ∈ K}.indicator (fun _ => ENNReal.ofReal (r ^ k)) := rfl
  rw [heq, lintegral_indicator_const hm, Measure.restrict_apply hm]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, and_comm]

/-- The genuine volume of the clipped cone as an integral over the fixed base
and a fixed interval. The moving set occurs only in a measurable indicator. -/
theorem volume_clippedCone {R : ℝ} {A : Set E} (hA : IsCompact A)
    {K : Set (ℝ × E)} (hK : IsClosed K) :
    volume (clippedCone R A K) =
      ∫⁻ x in A, ∫⁻ r in Icc (0 : ℝ) R, radialWeight (finrank ℝ E) K (r, x) := by
  calc
    volume (clippedCone R A K) =
        ∫⁻ r : ℝ, volume (Prod.mk r ⁻¹' clippedCone R A K) :=
      Measure.prod_apply (clippedCone_compact hA hK).measurableSet
    _ = ∫⁻ r : ℝ, (Icc (0 : ℝ) R).indicator
        (fun s => ENNReal.ofReal (s ^ finrank ℝ E) *
          volume {x : E | x ∈ A ∧ radialMap (s, x) ∈ K}) r :=
      lintegral_congr (clippedCone_fiber_measure R A K)
    _ = ∫⁻ r in Icc (0 : ℝ) R, ENNReal.ofReal (r ^ finrank ℝ E) *
        volume {x : E | x ∈ A ∧ radialMap (r, x) ∈ K} :=
      lintegral_indicator measurableSet_Icc _
    _ = ∫⁻ r in Icc (0 : ℝ) R, ∫⁻ x in A, radialWeight (finrank ℝ E) K (r, x) := by
      apply lintegral_congr
      intro r
      exact (lintegral_radialWeight _ A hK.measurableSet r).symm
    _ = _ := lintegral_lintegral_swap (measurable_radialWeight _ hK.measurableSet).aemeasurable

end Measure
end VolumePolynomials.ClippedConeVolume

end
end ClippedConeVolume

@[expose] public section ConeDerivative

/-! # Dominated right differentiation of radial cone integrals

These are ordinary calculus and integration lemmas. Their hypotheses concern
pointwise radial fibers and an explicit integrable difference-quotient bound;
the geometric input is proved separately for literal Minkowski sums.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace VolumePolynomials.ConeDerivative

theorem radialPower_hasDerivAt (k : ℕ) (c : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t * c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) c 0 := by
  have hn : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  convert ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1).pow (k + 1)).div_const
    (((k + 1 : ℕ) : ℝ)) using 1 <;> simp; field_simp

theorem tendsto_radialPower_quotient (k : ℕ) (c : ℝ) :
    Tendsto (fun t : ℝ =>
      ((1 + t * c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
        1 / ((k + 1 : ℕ) : ℝ)) / t) (𝓝[>] 0) (𝓝 c) := by
  have h := (radialPower_hasDerivAt k c).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  change Tendsto
    (fun t : ℝ => slope
      (fun u : ℝ => (1 + u * c) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) 0 t)
    (𝓝[>] 0) (𝓝 c) at h
  simpa only [slope_def_field, zero_mul, add_zero, one_pow, sub_zero] using h

theorem radialPower_quotient_bound (k : ℕ) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1) :
    (((1 + t * C) ^ (k + 1) - 1) / (((k + 1 : ℕ) : ℝ) * t)) ≤
      C * (1 + C) ^ k := by
  have hbase : 1 ≤ 1 + t * C := by linarith [mul_nonneg ht.le hC]
  have hpow : 1 ≤ (1 + t * C) ^ (k + 1) := one_le_pow₀ hbase
  have hdiff := abs_pow_sub_pow_le (a := 1 + t * C) (b := (1 : ℝ)) (n := k + 1)
  rw [one_pow, abs_of_nonneg (sub_nonneg.mpr hpow),
    show 1 + t * C - 1 = t * C by ring,
    abs_of_nonneg (mul_nonneg ht.le hC),
    abs_of_nonneg (zero_le_one.trans hbase), abs_one,
    max_eq_left hbase, Nat.add_sub_cancel] at hdiff
  have hmono : (1 + t * C) ^ k ≤ (1 + C) ^ k := by
    apply pow_le_pow_left₀ (zero_le_one.trans hbase)
    nlinarith
  have hbound := hdiff.trans (mul_le_mul_of_nonneg_left hmono
    (mul_nonneg (mul_nonneg ht.le hC) (Nat.cast_nonneg _)))
  apply (div_le_iff₀ (mul_pos (by positivity) ht)).mpr
  nlinarith

/-- Differentiation of an actual integral along the positive parameter filter.
The finite-measure constant bound is particularly convenient on compact facets. -/
theorem tendsto_integral_difference_quotient
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : ℝ → α → ℝ) (g : α → ℝ) (C : ℝ)
    (hF0 : Integrable (F 0) μ)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (F t) μ)
    (hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ, |(F t x - F 0 x) / t| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => (F t x - F 0 x) / t)
      (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun t : ℝ => ((∫ x, F t x ∂μ) - ∫ x, F 0 x ∂μ) / t)
      (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) := by
  have hmeas : ∀ᶠ t : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun x => (F t x - F 0 x) / t) μ :=
    hF.mono fun t ht => ((ht.sub hF0).div_const t).aestronglyMeasurable
  have hnorm : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᵐ x ∂μ, ‖(F t x - F 0 x) / t‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using hbound
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ : α => C)
    hmeas hnorm (integrable_const C) hlim
  apply h.congr'
  filter_upwards [hF] with t ht
  rw [integral_div, integral_sub ht hF0]

end VolumePolynomials.ConeDerivative

end
end ConeDerivative

@[expose] public section RadialSliceIntegral

/-! # Finite radial slice integrals

Actual nonnegative cone fibers are converted to finite real integrals. Uniform
bounds come from a containing radial interval, while exact interval fibers
give the elementary power primitive used in first variation.
-/

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal Topology

namespace VolumePolynomials.ClippedConeVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral of the radial weight along the ray through the chosen base point. -/
def radialSlice (k : ℕ) (R : ℝ) (K : Set (ℝ × E)) (x : E) : ℝ :=
  (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)).toReal

theorem lintegral_radial_pow (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ r in Icc (0 : ℝ) R, ENNReal.ofReal (r ^ k)) =
      ENNReal.ofReal (R ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ k) (Icc (0 : ℝ) R) :=
    (continuous_id.pow k).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) R)] (fun r : ℝ => r ^ k) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact pow_nonneg hr.1 _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR, integral_pow]
  simp

theorem lintegral_radialWeight_le (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : Set (ℝ × E)) (x : E) :
    (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)) ≤
      ENNReal.ofReal (R ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  rw [← lintegral_radial_pow k hR]
  apply lintegral_mono
  intro r
  by_cases h : radialMap (r, x) ∈ K
  · simp [radialWeight, h]
  · simp [radialWeight, h]

theorem lintegral_radialWeight_lt_top (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : Set (ℝ × E)) (x : E) :
    (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)) < ∞ :=
  (lintegral_radialWeight_le k hR K x).trans_lt ENNReal.ofReal_lt_top

theorem radialSlice_nonneg (k : ℕ) (R : ℝ) (K : Set (ℝ × E)) (x : E) :
    0 ≤ radialSlice k R K x := ENNReal.toReal_nonneg

theorem radialSlice_le (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K : Set (ℝ × E)) (x : E) :
    radialSlice k R K x ≤ R ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_radialWeight_le k hR K x)
  simpa only [radialSlice, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg hR _) (Nat.cast_nonneg _))] using h

theorem radialSlice_mono (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {K L : Set (ℝ × E)} (hKL : K ⊆ L) (x : E) :
    radialSlice k R K x ≤ radialSlice k R L x := by
  apply ENNReal.toReal_mono (lintegral_radialWeight_lt_top k hR L x).ne
  apply lintegral_mono
  intro r
  by_cases h : radialMap (r, x) ∈ K
  · simp [radialWeight, h, hKL h]
  · simp [radialWeight, h]

theorem radialSlice_mono_on_ray (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (K L : Set (ℝ × E)) (x : E)
    (hKL : ∀ r : ℝ, 0 ≤ r → radialMap (r, x) ∈ K → radialMap (r, x) ∈ L) :
    radialSlice k R K x ≤ radialSlice k R L x := by
  apply ENNReal.toReal_mono (lintegral_radialWeight_lt_top k hR L x).ne
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  by_cases h : radialMap (r, x) ∈ K
  · simp [radialWeight, h, hKL r hr.1 h]
  · simp [radialWeight, h]

theorem radialSlice_eq_power_of_interval (k : ℕ) {R L : ℝ}
    (hL : 0 ≤ L) (hLR : L ≤ R) (K : Set (ℝ × E)) (x : E)
    (hfiber : ∀ r : ℝ, 0 ≤ r → (radialMap (r, x) ∈ K ↔ r ≤ L)) :
    radialSlice k R K x = L ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have heq : (∫⁻ r in Icc (0 : ℝ) R, radialWeight k K (r, x)) =
      ∫⁻ r in Icc (0 : ℝ) R,
        (Icc (0 : ℝ) L).indicator (fun s => ENNReal.ofReal (s ^ k)) r := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    by_cases hrL : r ≤ L
    · have hrI : r ∈ Icc (0 : ℝ) L := ⟨hr.1, hrL⟩
      simp [radialWeight, (hfiber r hr.1).mpr hrL, Set.indicator_of_mem hrI]
    · simp [radialWeight, (hfiber r hr.1).not.mpr hrL, Set.indicator_of_notMem
        (show r ∉ Icc (0 : ℝ) L from fun h => hrL h.2)]
  have hsub : Icc (0 : ℝ) L ⊆ Icc (0 : ℝ) R := fun r hr => ⟨hr.1, hr.2.trans hLR⟩
  rw [radialSlice, heq, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.mpr hsub, lintegral_radial_pow k hL,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _))]

theorem radialSlice_le_power_of_upper_bound (k : ℕ) {R L : ℝ}
    (hL : 0 ≤ L) (hLR : L ≤ R) (K : Set (ℝ × E)) (x : E)
    (hupper : ∀ r : ℝ, 0 ≤ r → radialMap (r, x) ∈ K → r ≤ L) :
    radialSlice k R K x ≤ L ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  let S : Set (ℝ × E) := {p | p.1 ≤ L}
  have hm := radialSlice_mono_on_ray k (hL.trans hLR) K S x hupper
  rw [radialSlice_eq_power_of_interval k hL hLR S x (fun _ _ => Iff.rfl)] at hm
  exact hm

theorem power_le_radialSlice_of_lower_bound (k : ℕ) {R L : ℝ}
    (hL : 0 ≤ L) (hLR : L ≤ R) (K : Set (ℝ × E)) (x : E)
    (hlower : ∀ r : ℝ, 0 ≤ r → r ≤ L → radialMap (r, x) ∈ K) :
    L ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ radialSlice k R K x := by
  let S : Set (ℝ × E) := {p | p.1 ≤ L}
  have hm := radialSlice_mono_on_ray k (hL.trans hLR) S K x hlower
  rw [radialSlice_eq_power_of_interval k hL hLR S x (fun _ _ => Iff.rfl)] at hm
  exact hm

section Measurable

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem measurable_radialSlice (k : ℕ) (R : ℝ) {K : Set (ℝ × E)}
    (hK : MeasurableSet K) : Measurable (radialSlice k R K) :=
  ((measurable_radialWeight k hK).lintegral_prod_left'
    (μ := volume.restrict (Icc (0 : ℝ) R))).ennreal_toReal

theorem integrableOn_radialSlice (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {A : Set E} (hA : IsCompact A) {K : Set (ℝ × E)} (hK : MeasurableSet K) :
    IntegrableOn (radialSlice k R K) A := by
  let : IsFiniteMeasure (volume.restrict A) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hA.measure_lt_top⟩
  apply (integrable_const (R ^ (k + 1) / ((k + 1 : ℕ) : ℝ))).mono'
    (measurable_radialSlice k R hK).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (radialSlice_nonneg k R K x)]
    exact radialSlice_le k hR K x

theorem realVolume_clippedCone {R : ℝ} (hR : 0 ≤ R) {A : Set E} (hA : IsCompact A)
    {K : Set (ℝ × E)} (hK : IsClosed K) :
    volume.real (clippedCone R A K) = ∫ x in A, radialSlice (finrank ℝ E) R K x := by
  rw [measureReal_def, volume_clippedCone hA hK]
  exact (integral_toReal
    ((measurable_radialWeight (finrank ℝ E) hK.measurableSet).lintegral_prod_left'
      (μ := volume.restrict (Icc (0 : ℝ) R))).aemeasurable
    (Filter.Eventually.of_forall fun x => lintegral_radialWeight_lt_top _ hR K x)).symm

end Measurable
end VolumePolynomials.ClippedConeVolume

end
end RadialSliceIntegral

end Papers.HeineShephard
