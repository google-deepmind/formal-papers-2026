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
public import Papers.HeineShephard.VolumePolynomial.PolynomialCoordinates
public import Papers.HeineShephard.VolumePolynomial.SimpleMinkowskiRefinement

namespace Papers.HeineShephard

@[expose] public section CommonSimplePolytopes

/-!
# Constructing a common simple refinement

The data below are constructed from the finite convex hulls in the tuple.
Their generic reference body is a small perturbation of the support heights
of the total sum. Adding a positive multiple of this body to every summand
gives actual simple polytopes with identical feasible normal bases.
-/

noncomputable section
open Set Filter Module Metric
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {κ : Type*} [Fintype κ]

/-- Fixed facet normals with a finite reference body at generic positive heights. -/
structure CommonRefinement (K : κ → ConvexBody E) where
  /-- Common supporting normal data for the indexed Minkowski sums. -/
  facets : PolytopeGeometry.FixedFacets (fun k => (K k : Set E))
  /-- Finite convex hull whose strict facet inequalities determine the reference type. -/
  reference : ConvexBody E
  reference_finite : PolytopeGeometry.IsFiniteHull (reference : Set E)
  /-- Positive support heights of the reference body in the chosen normal directions. -/
  height : Fin facets.count → ℝ
  height_pos : ∀ i, 0 < height i
  generic : Generic facets.normal height
  strict_facets : StrictFacets facets.normal height
  reference_eq : (reference : Set E) = body facets.normal height
  refines : feasibleBases facets.normal height ⊆
    feasibleBases facets.normal (fun i => ∑ k, BodySupport.support (K k) (facets.normal i))

namespace CommonRefinement

variable {K : κ → ConvexBody E} (D : CommonRefinement K)

theorem reference_strict_inactive : ∀ b ∈ feasibleBases D.facets.normal D.height,
    ∀ i ∉ b.val, D.facets.normal i (vertexMap D.facets.normal b D.height) < D.height i :=
  strict_inactive_of_generic D.facets.normal D.height D.generic

/-- Support value of summand k in the ith common facet direction. -/
def summandHeight (k : κ) (i : Fin D.facets.count) : ℝ :=
  BodySupport.support (K k) (D.facets.normal i)

theorem total_body_eq : (↑(∑ k, K k) : Set E) =
    body D.facets.normal (fun i => ∑ k, D.summandHeight k i) := by
  have he := D.facets.body_eq (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  simpa only [one_smul, one_mul, ← coe_sum_body,
    summandHeight, BodySupport.support, OAI.Paper092.SupportGeometry.support, body] using he

theorem summand_vertex (k : κ) (b : BasisIndex D.facets.normal)
    (hb : b ∈ feasibleBases D.facets.normal D.height) :
    vertexMap D.facets.normal b (D.summandHeight k) ∈ K k :=
  summand_vertex_mem K D.facets.normal D.total_body_eq b (D.refines hb) k

/-- Minkowski sum of a summand with r times the reference body. -/
def approximant (r : ℝ) (k : κ) : ConvexBody E := K k + r • D.reference

/-- Support heights of the summand incremented by r times the reference heights. -/
def approximantHeight (r : ℝ) (k : κ) : Fin D.facets.count → ℝ :=
  D.summandHeight k + r • D.height

theorem approximant_eq_halfspaces {r : ℝ} (hr : 0 < r) (k : κ) :
    (D.approximant r k : Set E) = body D.facets.normal (D.approximantHeight r k) :=
  minkowski_eq_halfspaces_of_refinement D.facets.normal D.height D.reference_strict_inactive
    D.reference (K k) D.reference_eq (D.summandHeight k)
    (fun _x hx i => BodySupport.le_support (K k) (D.facets.normal i) hx)
    (D.summand_vertex k) hr

theorem approximant_feasibleBases {r : ℝ} (hr : 0 < r) (k : κ) :
    feasibleBases D.facets.normal (D.approximantHeight r k) =
      feasibleBases D.facets.normal D.height :=
  feasibleBases_minkowski_refinement D.facets.normal D.height D.reference_strict_inactive
    D.reference (K k) D.reference_eq (D.summandHeight k)
    (fun _x hx i => BodySupport.le_support (K k) (D.facets.normal i) hx)
    (D.summand_vertex k) hr

theorem approximant_strict_inactive {r : ℝ} (hr : 0 < r) (k : κ)
    (b : BasisIndex D.facets.normal) (hb : b ∈ feasibleBases D.facets.normal D.height)
    (i : Fin D.facets.count) (hi : i ∉ b.val) :
    D.facets.normal i (vertexMap D.facets.normal b (D.approximantHeight r k)) <
      D.approximantHeight r k i :=
  refinement_vertex_strict_inactive D.facets.normal D.height D.reference_strict_inactive (K k)
    (D.summandHeight k)
    (fun _x hx i => BodySupport.le_support (K k) (D.facets.normal i) hx)
    (D.summand_vertex k) hr b hb i hi

theorem approximant_is_simple {r : ℝ} (hr : 0 < r) (k : κ)
    {x : E} (hx : x ∈ (D.approximant r k : Set E).extremePoints ℝ) :
    Function.Bijective
      (evaluation D.facets.normal (active D.facets.normal (D.approximantHeight r k) x)) := by
  rw [D.approximant_eq_halfspaces hr k] at hx
  obtain ⟨b, rfl⟩ := extreme_eq_vertexMap_without_generic D.facets.normal _ hx
  have hb : b ∈ feasibleBases D.facets.normal D.height := by
    rw [← D.approximant_feasibleBases hr k]
    exact hx.1
  rw [active_eq_basis_of_strict D.facets.normal _ b (D.approximant_strict_inactive hr k b hb)]
  exact b.property

theorem approximant_strictFacets {r : ℝ} (hr : 0 < r) (k : κ) :
    StrictFacets D.facets.normal (D.approximantHeight r k) := by
  intro i
  obtain ⟨p, hpi, hpj⟩ := D.strict_facets i
  obtain ⟨q, hq, hqi⟩ := BodySupport.exists_support (K k) (D.facets.normal i)
  refine ⟨q + r • p, ?_, fun j hji => ?_⟩
  · simp only [approximantHeight, summandHeight, Pi.add_apply, Pi.smul_apply,
      map_add, map_smul, smul_eq_mul, hqi, hpi]
  · have hqj := BodySupport.le_support (K k) (D.facets.normal j) hq
    have hp := mul_lt_mul_of_pos_left (hpj j hji) hr
    simpa only [approximantHeight, summandHeight, Pi.add_apply, Pi.smul_apply,
      map_add, map_smul, smul_eq_mul] using add_lt_add_of_le_of_lt hqj hp

theorem approximantHeight_pos (h0 : ∀ k, (0 : E) ∈ K k)
    {r : ℝ} (hr : 0 < r) (k : κ) (i : Fin D.facets.count) :
    0 < D.approximantHeight r k i := by
  have hg : 0 ≤ D.summandHeight k i := by
    simpa only [summandHeight, map_zero] using
      BodySupport.le_support (K k) (D.facets.normal i) (h0 k)
  exact add_pos_of_nonneg_of_pos hg (mul_pos hr (D.height_pos i))

theorem approximant_zero_mem_interior (h0 : ∀ k, (0 : E) ∈ K k)
    {r : ℝ} (hr : 0 < r) (k : κ) :
    (0 : E) ∈ interior (D.approximant r k : Set E) := by
  rw [D.approximant_eq_halfspaces hr k]
  exact zero_mem_interior_body D.facets.normal _ (D.approximantHeight_pos h0 hr k)

theorem approximant_isFiniteHull
    (hK : ∀ k, PolytopeGeometry.IsFiniteHull (K k : Set E)) (r : ℝ) (k : κ) :
    PolytopeGeometry.IsFiniteHull (D.approximant r k : Set E) :=
  (hK k).add (D.reference_finite.smul r)

theorem continuous_approximant : Continuous (fun r : ℝ => D.approximant r) := by
  unfold approximant
  fun_prop

theorem tendsto_approximant_zero : Tendsto (fun r : ℝ => D.approximant r) (𝓝 0) (𝓝 K) := by
  have hzero : D.approximant 0 = K := by
    funext k
    change K k + (0 : ℝ) • D.reference = K k
    rw [body_zero_smul, add_zero]
  have h := D.continuous_approximant.tendsto 0
  rw [hzero] at h
  exact h

end CommonRefinement

/-- The common simple refinement is constructed for every finite-hull tuple
whose centered sum has interior. Individual summands may be lower dimensional. -/
theorem exists_commonRefinement (K : κ → ConvexBody E)
    (hK : ∀ k, PolytopeGeometry.IsFiniteHull (K k : Set E))
    (h0 : ∀ k, (0 : E) ∈ K k)
    (hint : (0 : E) ∈ interior (↑(∑ k, K k) : Set E)) :
    Nonempty (CommonRefinement K) := by
  have hintSet : (0 : E) ∈ interior (∑ k, (K k : Set E)) := by
    simpa only [coe_sum_body] using hint
  obtain ⟨D⟩ := PolytopeGeometry.exists_fixedFacets (fun k => (K k : Set E))
    hK (fun k => (K k).nonempty) ⟨0, hintSet⟩
  let hbase : Fin D.count → ℝ := fun i => ∑ k, BodySupport.support (K k) (D.normal i)
  have hbody : (↑(∑ k, K k) : Set E) = body D.normal hbase := by
    have he := D.body_eq (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    simpa only [one_smul, one_mul, ← coe_sum_body, hbase,
      BodySupport.support, OAI.Paper092.SupportGeometry.support, body] using he
  have hbasepos : ∀ i, 0 < hbase i := by
    intro i
    have hp := D.height_one_pos (fun k => (K k).isCompact) h0
      (by simpa only [coe_sum_body] using hint) i
    simpa only [hbase, PolytopeGeometry.FixedFacets.heightCoefficient,
      BodySupport.support, OAI.Paper092.SupportGeometry.support] using hp
  have hbasecompact : IsCompact (body D.normal hbase) := hbody ▸ (∑ k, K k).isCompact
  have hstrict : StrictFacets D.normal hbase := by
    simpa only [StrictFacets, hbase, BodySupport.support,
      OAI.Paper092.SupportGeometry.support] using D.strict_face_point
  obtain ⟨h, hg, hpos, href, hsf⟩ := exists_generic_refinement_strictFacets
    D.normal hbase D.normal_ne_zero hbasepos hstrict
  exact ⟨{
    facets := D
    reference := toBody D.normal hbase hbasepos hbasecompact h hpos
    reference_finite := toBody_isFiniteHull D.normal hbase hbasepos hbasecompact h hpos
    height := h
    height_pos := hpos
    generic := hg
    strict_facets := hsf
    reference_eq := rfl
    refines := href
  }⟩

end VolumePolynomials.PolyhedralSupport

end
end CommonSimplePolytopes

@[expose] public section OpenConeExtension

/-!
# Extending additive functionals from a nonempty open convex cone

Every vector is an actual difference of two cone elements. Additivity makes
the difference of functional values independent of the representation. The
construction extends linear and bilinear mixed-support functionals to all
real support vectors, including directions that are not support functions.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace VolumePolynomials.OpenConeExtension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (C : ConvexCone ℝ V) (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty)

include hopen in
theorem exists_pos_sub_mem {h : V} (hh : h ∈ C) (x : V) :
    ∃ ε : ℝ, 0 < ε ∧ h - ε • x ∈ C := by
  have ht : Tendsto (fun t : ℝ => h - t • x) (𝓝 0) (𝓝 h) := by
    have hc : Continuous (fun t : ℝ => h - t • x) := by fun_prop
    simpa only [zero_smul, sub_zero] using
      hc.tendsto (0 : ℝ)
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (hopen.mem_nhds hh))
  refine ⟨r / 2, half_pos hr, hs ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  linarith

include hopen in
theorem exists_pos_sub_all {κ : Type*} [Finite κ]
    (h : κ → V) (hh : ∀ i, h i ∈ C) (x : V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, h i - ε • x ∈ C := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, h i - t • x ∈ C := by
    apply Filter.eventually_all.mpr
    intro i
    have ht : Tendsto (fun t : ℝ => h i - t • x) (𝓝 0) (𝓝 (h i)) := by
      have hc : Continuous (fun t : ℝ => h i - t • x) := by fun_prop
      simpa only [zero_smul, sub_zero] using
        hc.tendsto (0 : ℝ)
    exact ht.eventually (hopen.mem_nhds (hh i))
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, half_pos hr, hs ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  linarith

include hopen hne in
theorem exists_difference (x : V) : ∃ a ∈ C, ∃ b ∈ C, a - b = x := by
  obtain ⟨p, hp⟩ := hne
  have ht : Tendsto (fun t : ℝ => p + t • x) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => p + t • x) := by fun_prop
    simpa only [zero_smul, add_zero] using
      hc.tendsto (0 : ℝ)
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hopen.mem_nhds hp))
  have heps : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  refine ⟨(ε / 2)⁻¹ • (p + (ε / 2) • x),
    C.smul_mem (inv_pos.mpr (half_pos hε)) (hsmall heps),
    (ε / 2)⁻¹ • p, C.smul_mem (inv_pos.mpr (half_pos hε)) hp, ?_⟩
  rw [smul_add, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (half_pos hε).ne', one_smul]

/-- First point in a chosen representation of x as a difference of two cone elements. -/
def positivePart (x : V) : V := Classical.choose (exists_difference C hopen hne x)

/-- Second point in the chosen representation of x as a difference of two cone elements. -/
def negativePart (x : V) : V :=
  Classical.choose (Classical.choose_spec (exists_difference C hopen hne x)).2

theorem positivePart_mem (x : V) : positivePart C hopen hne x ∈ C :=
  (Classical.choose_spec (exists_difference C hopen hne x)).1

theorem negativePart_mem (x : V) : negativePart C hopen hne x ∈ C :=
  (Classical.choose_spec (Classical.choose_spec (exists_difference C hopen hne x)).2).1

theorem positivePart_sub_negativePart (x : V) :
    positivePart C hopen hne x - negativePart C hopen hne x = x :=
  (Classical.choose_spec (Classical.choose_spec (exists_difference C hopen hne x)).2).2

/-- This operation is defined for every function. Its linearity in the
function is unconditional; linearity in the vector will use cone additivity. -/
def extension (f : V → ℝ) (x : V) : ℝ :=
  f (positivePart C hopen hne x) - f (negativePart C hopen hne x)

theorem extension_add_function (f g : V → ℝ) (x : V) :
    extension C hopen hne (fun y => f y + g y) x =
      extension C hopen hne f x + extension C hopen hne g x := by
  unfold extension
  ring

theorem extension_smul_function (r : ℝ) (f : V → ℝ) (x : V) :
    extension C hopen hne (fun y => r * f y) x = r * extension C hopen hne f x := by
  unfold extension
  ring

theorem extension_congr {f g : V → ℝ} (hfg : ∀ x ∈ C, f x = g x) (x : V) :
    extension C hopen hne f x = extension C hopen hne g x := by
  rw [extension, extension, hfg _ (positivePart_mem C hopen hne x),
    hfg _ (negativePart_mem C hopen hne x)]

/-- Additivity of a real function when both summands lie in the cone. -/
def AdditiveOn (f : V → ℝ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, f (a + b) = f a + f b

/-- Homogeneity of a real function under strictly positive scaling in the cone. -/
def PositiveHomogeneousOn (f : V → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x ∈ C, f (r • x) = r * f x

theorem extension_sub (f : V → ℝ) (hf : AdditiveOn C f)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    extension C hopen hne f (a - b) = f a - f b := by
  let p := positivePart C hopen hne (a - b)
  let q := negativePart C hopen hne (a - b)
  have hp : p ∈ C := positivePart_mem C hopen hne _
  have hq : q ∈ C := negativePart_mem C hopen hne _
  have he : p - q = a - b := positivePart_sub_negativePart C hopen hne _
  have hadd : p + b = a + q := by
    have := sub_eq_sub_iff_add_eq_add.mp he
    simpa only [add_comm, add_left_comm, add_assoc] using this
  have hval := congrArg f hadd
  rw [hf p hp b hb, hf a ha q hq] at hval
  change f p - f q = f a - f b
  linarith

theorem extension_eq (f : V → ℝ) (hf : AdditiveOn C f) {x : V} (hx : x ∈ C) :
    extension C hopen hne f x = f x := by
  let p : V := Classical.choose hne
  have hp : p ∈ C := Classical.choose_spec hne
  have he := extension_sub C hopen hne f hf (C.add_mem hx hp) hp
  rw [add_sub_cancel_right, hf x hx p hp] at he
  simpa only [add_sub_cancel_right] using he

theorem extension_zero (f : V → ℝ) (hf : AdditiveOn C f) :
    extension C hopen hne f 0 = 0 := by
  let p : V := Classical.choose hne
  have hp : p ∈ C := Classical.choose_spec hne
  simpa only [sub_self] using extension_sub C hopen hne f hf hp hp

theorem extension_add (f : V → ℝ) (hf : AdditiveOn C f) (x y : V) :
    extension C hopen hne f (x + y) =
      extension C hopen hne f x + extension C hopen hne f y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
  obtain ⟨c, hc, d, hd, rfl⟩ := exists_difference C hopen hne y
  rw [extension_sub C hopen hne f hf ha hb, extension_sub C hopen hne f hf hc hd,
    show (a - b) + (c - d) = (a + c) - (b + d) by abel,
    extension_sub C hopen hne f hf (C.add_mem ha hc) (C.add_mem hb hd),
    hf a ha c hc, hf b hb d hd]
  ring

theorem extension_neg (f : V → ℝ) (hf : AdditiveOn C f) (x : V) :
    extension C hopen hne f (-x) = -extension C hopen hne f x := by
  have he := extension_add C hopen hne f hf x (-x)
  rw [add_neg_cancel, extension_zero C hopen hne f hf] at he
  linarith

theorem extension_smul (f : V → ℝ) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) (r : ℝ) (x : V) :
    extension C hopen hne f (r • x) = r * extension C hopen hne f x := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpos : 0 < -r := neg_pos.mpr hr
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    rw [show r • (a - b) = (-r) • b - (-r) • a by
      rw [neg_smul, neg_smul, neg_sub_neg, smul_sub],
      extension_sub C hopen hne f hf (C.smul_mem hpos hb) (C.smul_mem hpos ha),
      hh (-r) hpos b hb, hh (-r) hpos a ha,
      extension_sub C hopen hne f hf ha hb]
    ring
  · rw [zero_smul, extension_zero C hopen hne f hf, zero_mul]
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
    rw [smul_sub, extension_sub C hopen hne f hf (C.smul_mem hr ha) (C.smul_mem hr hb),
      hh r hr a ha, hh r hr b hb, extension_sub C hopen hne f hf ha hb]
    ring

/-- Real linear extension of the additive positively homogeneous function from the cone. -/
def linearExtension (f : V → ℝ) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) : V →ₗ[ℝ] ℝ where
  toFun := extension C hopen hne f
  map_add' := extension_add C hopen hne f hf
  map_smul' := extension_smul C hopen hne f hf hh

theorem linearExtension_eq (f : V → ℝ) (hf : AdditiveOn C f)
    (hh : PositiveHomogeneousOn C f) {x : V} (hx : x ∈ C) :
    linearExtension C hopen hne f hf hh x = f x := extension_eq C hopen hne f hf hx

include hopen hne in
theorem linearMap_ext_of_eq_on_cone {F G : V →ₗ[ℝ] ℝ}
    (hFG : ∀ x ∈ C, F x = G x) : F = G := by
  ext x
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_difference C hopen hne x
  rw [map_sub, map_sub, hFG a ha, hFG b hb]

/-- The two-variable extension is the actual four-term polarization of pairs
of cone elements. -/
def bilinearExtensionValue (f : V → V → ℝ) (x y : V) : ℝ :=
  extension C hopen hne (fun a => extension C hopen hne (f a) y) x

theorem bilinearExtensionValue_add_function (f g : V → V → ℝ) (x y : V) :
    bilinearExtensionValue C hopen hne (fun a b => f a b + g a b) x y =
      bilinearExtensionValue C hopen hne f x y + bilinearExtensionValue C hopen hne g x y := by
  simp only [bilinearExtensionValue, extension_add_function]

theorem bilinearExtensionValue_smul_function (r : ℝ) (f : V → V → ℝ) (x y : V) :
    bilinearExtensionValue C hopen hne (fun a b => r * f a b) x y =
      r * bilinearExtensionValue C hopen hne f x y := by
  simp only [bilinearExtensionValue, extension_smul_function]

include hopen in
theorem bilinear_reference_inequality_of_cone
    (B : LinearMap.BilinForm ℝ V) (hsym : ∀ x y, B x y = B y x)
    {h : V} (hh : h ∈ C)
    (hineq : ∀ y ∈ C, B y y * B h h ≤ B y h ^ 2) (x : V) :
    B x x * B h h ≤ B x h ^ 2 := by
  obtain ⟨ε, hε, hy⟩ := exists_pos_sub_mem C hopen hh (-x)
  rw [smul_neg, sub_neg_eq_add] at hy
  have hi := hineq _ hy
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hsym h x] at hi
  have he : ε ^ 2 * (B x x * B h h - B x h ^ 2) ≤ 0 := by nlinarith
  have he' : ε ^ 2 * (B x x * B h h - B x h ^ 2) ≤ ε ^ 2 * 0 := by
    simpa only [mul_zero] using he
  exact sub_nonpos.mp (Iff.mp (mul_le_mul_iff_right₀ (sq_pos_of_pos hε)) he')

theorem bilinearExtensionValue_symmetric (f : V → V → ℝ)
    (hs : ∀ x ∈ C, ∀ y ∈ C, f x y = f y x) (x y : V) :
    bilinearExtensionValue C hopen hne f x y = bilinearExtensionValue C hopen hne f y x := by
  unfold bilinearExtensionValue extension
  dsimp only
  rw [hs _ (positivePart_mem C hopen hne x) _ (positivePart_mem C hopen hne y),
    hs _ (positivePart_mem C hopen hne x) _ (negativePart_mem C hopen hne y),
    hs _ (negativePart_mem C hopen hne x) _ (positivePart_mem C hopen hne y),
    hs _ (negativePart_mem C hopen hne x) _ (negativePart_mem C hopen hne y)]
  ring

theorem bilinearExtensionValue_eq (f : V → V → ℝ)
    (ha : ∀ y ∈ C, AdditiveOn C (fun x => f x y))
    (hb : ∀ x ∈ C, AdditiveOn C (f x))
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    bilinearExtensionValue C hopen hne f x y = f x y := by
  unfold bilinearExtensionValue
  have he : extension C hopen hne (fun a => extension C hopen hne (f a) y) x =
      extension C hopen hne (fun a => f a y) x :=
    extension_congr C hopen hne (fun a ha => extension_eq C hopen hne (f a) (hb a ha) hy) x
  rw [he, extension_eq C hopen hne _ (ha y hy) hx]

/-- Bilinear extension from pairs of arguments in the given open cone. -/
def bilinearExtension (f : V → V → ℝ)
    (ha : ∀ y ∈ C, AdditiveOn C (fun x => f x y))
    (hha : ∀ y ∈ C, PositiveHomogeneousOn C (fun x => f x y))
    (hb : ∀ x ∈ C, AdditiveOn C (f x))
    (hhb : ∀ x ∈ C, PositiveHomogeneousOn C (f x)) : LinearMap.BilinForm ℝ V := by
  let F := bilinearExtensionValue C hopen hne f
  have hleftadd (x z y : V) : F (x + z) y = F x y + F z y := by
    apply extension_add C hopen hne
    intro a ha' b hb'
    apply Eq.trans (extension_congr C hopen hne
      (fun u hu => ha u hu a ha' b hb') y)
    exact extension_add_function C hopen hne (f a) (f b) y
  have hleftsmul (r : ℝ) (x y : V) : F (r • x) y = r * F x y := by
    apply extension_smul C hopen hne
    · intro a ha' b hb'
      exact Eq.trans (extension_congr C hopen hne (fun u hu => ha u hu a ha' b hb') y)
        (extension_add_function C hopen hne (f a) (f b) y)
    · intro t ht a ha'
      exact Eq.trans (extension_congr C hopen hne (fun u hu => hha u hu t ht a ha') y)
        (extension_smul_function C hopen hne t (f a) y)
  have hrightadd (x y z : V) : F x (y + z) = F x y + F x z := by
    exact Eq.trans (extension_congr C hopen hne
      (fun a ha' => extension_add C hopen hne (f a) (hb a ha') y z) x)
        (extension_add_function C hopen hne _ _ x)
  have hrightsmul (r : ℝ) (x y : V) : F x (r • y) = r * F x y := by
    exact Eq.trans (extension_congr C hopen hne
      (fun a ha' => extension_smul C hopen hne (f a) (hb a ha') (hhb a ha') r y) x)
        (extension_smul_function C hopen hne r _ x)
  exact {
    toFun := fun x => {
      toFun := F x
      map_add' := hrightadd x
      map_smul' := fun r y => hrightsmul r x y
    }
    map_add' := fun x y => LinearMap.ext (hleftadd x y)
    map_smul' := fun r x => LinearMap.ext (hleftsmul r x)
  }

end VolumePolynomials.OpenConeExtension

end
end OpenConeExtension

@[expose] public section SupportTypeCone

/-!
# The full open cone of a simple support type

The cone remembers exactly the feasible active bases. Its definition imposes
strict inequalities only at feasible vertices, so it does not subdivide the
type by irrelevant intersections of exterior hyperplanes. It contains all
positive common-refinement approximants and is closed under addition and
positive scaling.
-/

noncomputable section
open Set Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- Positive heights with the specified feasible bases and strict nonbasic inequalities. -/
def typeRegion (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l)) : Set (ι → ℝ) :=
  {h | (∀ i, 0 < h i) ∧
    (∀ b ∈ F, ∀ i ∉ b.val, l i (vertexMap l b h) < h i) ∧
    feasibleBases l h ⊆ F}

theorem typeRegion_feasibleBases (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    {h : ι → ℝ} (hh : h ∈ typeRegion l F) : feasibleBases l h = F := by
  classical
  apply Subset.antisymm hh.2.2
  intro b hb i
  by_cases hi : i ∈ b.val
  · exact (vertexMap_active l b h ⟨i, hi⟩).le
  · exact (hh.2.1 b hb i hi).le

theorem typeRegion_strict (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    {h : ι → ℝ} (hh : h ∈ typeRegion l F) :
    ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i := by
  classical
  rw [typeRegion_feasibleBases l F hh]
  exact hh.2.1

theorem isOpen_typeRegion (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l)) :
    IsOpen (typeRegion l F) := by
  classical
  have he : typeRegion l F = {h | ∀ i, 0 < h i} ∩
      (⋂ b : BasisIndex l, if b ∈ F then
        ⋂ i : ι, if i ∈ b.val then Set.univ
        else {h | l i (vertexMap l b h) < h i}
      else {h | b ∈ feasibleBases l h}ᶜ) := by
    ext h
    simp only [typeRegion, mem_ofPred_eq, mem_inter_iff, mem_iInter, Set.subset_def]
    constructor
    · rintro ⟨hp, hs, hf⟩
      refine ⟨hp, fun b => ?_⟩
      by_cases hb : b ∈ F
      · simp only [hb, ite_true, mem_iInter]
        intro i
        by_cases hi : i ∈ b.val
        · simp only [hi, ite_true, mem_univ]
        · simpa only [hi, ite_false, mem_ofPred_eq] using hs b hb i hi
      · simpa only [hb, ite_false, mem_compl_iff, mem_ofPred_eq] using mt (hf b) hb
    · rintro ⟨hp, hs⟩
      refine ⟨hp, ?_, ?_⟩
      · intro b hb i hi
        have hb' := hs b
        simp only [hb, ite_true, mem_iInter] at hb'
        simpa only [hi, ite_false, mem_ofPred_eq] using hb' i
      · intro b hb
        by_contra hnot
        have hn := hs b
        simp only [hnot, ite_false, mem_compl_iff, mem_ofPred_eq, hb, not_true_eq_false] at hn
  rw [he]
  apply isOpen_positiveHeights.inter
  apply isOpen_iInter_of_finite
  intro b
  split_ifs
  · apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt ((l i).continuous.comp (vertexMap l b).continuous) (continuous_apply i)
  · exact (isClosed_feasibleBasis l b).isOpen_compl

theorem mem_typeRegion_self (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) (hp : ∀ i, 0 < h i) :
    h ∈ typeRegion l (feasibleBases l h) := by
  classical
  exact
  ⟨hp, strict_inactive_of_generic l h hg, Set.Subset.rfl⟩

theorem feasibleBases_smul (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {r : ℝ} (hr : 0 < r) : feasibleBases l (r • h) = feasibleBases l h := by
  ext b
  change (∀ i, l i (vertexMap l b (r • h)) ≤ (r • h) i) ↔
    (∀ i, l i (vertexMap l b h) ≤ h i)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_le_mul_iff_of_pos_left hr]

theorem typeRegion_smul (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    {h : ι → ℝ} (hh : h ∈ typeRegion l F) {r : ℝ} (hr : 0 < r) :
    r • h ∈ typeRegion l F := by
  refine ⟨fun i => mul_pos hr (hh.1 i), ?_, ?_⟩
  · intro b hb i hi
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using
      mul_lt_mul_of_pos_left (hh.2.1 b hb i hi) hr
  · rw [feasibleBases_smul l h hr]
    exact hh.2.2

theorem typeRegion_add (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    (h₀ : ι → ℝ) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h k : ι → ℝ} (hh : h ∈ typeRegion l F) (hk : k ∈ typeRegion l F) :
    h + k ∈ typeRegion l F := by
  classical
  let Q := toBody l h₀ hp hc h hh.1
  let R := toBody l h₀ hp hc k hk.1
  have hvertex : ∀ b ∈ feasibleBases l k, vertexMap l b h ∈ Q := by
    intro b hb
    have hbh : b ∈ feasibleBases l h := by
      rw [typeRegion_feasibleBases l F hh, ← typeRegion_feasibleBases l F hk]
      exact hb
    exact hbh
  have hsimple := typeRegion_strict l F hk
  refine ⟨fun i => add_pos (hh.1 i) (hk.1 i), ?_, ?_⟩
  · intro b hb i hi
    have hbk : b ∈ feasibleBases l k := by rw [typeRegion_feasibleBases l F hk]; exact hb
    simpa only [one_smul] using refinement_vertex_strict_inactive l k hsimple Q h
      (fun x hx i => hx i) hvertex zero_lt_one b hbk i hi
  · have he := feasibleBases_minkowski_refinement l k hsimple R Q rfl h
      (fun x hx i => hx i) hvertex zero_lt_one
    simpa only [one_smul, typeRegion_feasibleBases l F hk] using he.subset

theorem body_add_of_typeRegion (l : ι → E →L[ℝ] ℝ) (F : Set (BasisIndex l))
    (h₀ : ι → ℝ) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h k : ι → ℝ} (hh : h ∈ typeRegion l F) (hk : k ∈ typeRegion l F) :
    body l (h + k) = body l h + body l k := by
  classical
  let Q := toBody l h₀ hp hc h hh.1
  let R := toBody l h₀ hp hc k hk.1
  have hvertex : ∀ b ∈ feasibleBases l k, vertexMap l b h ∈ Q := by
    intro b hb
    rw [typeRegion_feasibleBases l F hk] at hb
    have hbh : b ∈ feasibleBases l h := by rw [typeRegion_feasibleBases l F hh]; exact hb
    exact hbh
  have he := minkowski_eq_halfspaces_of_refinement l k (typeRegion_strict l F hk)
    R Q rfl h (fun x hx i => hx i) hvertex zero_lt_one
  have hQ : (Q : Set E) = body l h := rfl
  have hR : (R : Set E) = body l k := rfl
  simpa only [one_smul, ConvexBody.coe_add, hQ, hR] using he.symm

/-- Cone of heights preserving the feasible bases of the reference polytope. -/
def typeCone (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) : ConvexCone ℝ (ι → ℝ) where
  carrier := typeRegion l (feasibleBases l h₀)
  smul_mem' := by
    intro r hr h hh
    exact typeRegion_smul l _ hh hr
  add_mem' := by
    intro h hh k hk
    exact typeRegion_add l _ h₀ hp hc hh hk

theorem typeCone_isOpen (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) :
    IsOpen (typeCone l h₀ hp hc : Set (ι → ℝ)) := isOpen_typeRegion l _

theorem typeCone_nonempty (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀)) :
    (typeCone l h₀ hp hc : Set (ι → ℝ)).Nonempty :=
  ⟨h₀, mem_typeRegion_self l h₀ hg hp⟩

/-- Convex body associated to a height vector in the type cone. -/
def coneBody (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : typeCone l h₀ hp hc) : ConvexBody E := toBody l h₀ hp hc h.val h.property.1

theorem coneBody_add (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h k : typeCone l h₀ hp hc) :
    coneBody l h₀ hp hc ⟨h.val + k.val, (typeCone l h₀ hp hc).add_mem h.property k.property⟩ =
      coneBody l h₀ hp hc h + coneBody l h₀ hp hc k := by
  apply ConvexBody.ext
  exact body_add_of_typeRegion l _ h₀ hp hc h.property k.property

theorem coneBody_smul (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : typeCone l h₀ hp hc) {r : ℝ} (hr : 0 < r) :
    coneBody l h₀ hp hc ⟨r • h.val, (typeCone l h₀ hp hc).smul_mem hr h.property⟩ =
      r • coneBody l h₀ hp hc h := by
  apply ConvexBody.ext
  exact body_smul l h.val hr

namespace CommonRefinement

variable {κ : Type*} [Fintype κ] {K : κ → ConvexBody E} (D : CommonRefinement K)

/-- Type cone of the reference body for the common refinement. -/
def supportCone : ConvexCone ℝ (Fin D.facets.count → ℝ) :=
  typeCone D.facets.normal D.height D.height_pos (D.reference_eq ▸ D.reference.isCompact)

theorem supportCone_isOpen : IsOpen (D.supportCone : Set (Fin D.facets.count → ℝ)) :=
  typeCone_isOpen _ _ _ _

theorem supportCone_nonempty : (D.supportCone : Set (Fin D.facets.count → ℝ)).Nonempty :=
  typeCone_nonempty _ _ D.generic _ _

theorem approximantHeight_mem_supportCone (h0 : ∀ k, (0 : E) ∈ K k)
    {r : ℝ} (hr : 0 < r) (k : κ) : D.approximantHeight r k ∈ D.supportCone :=
  ⟨D.approximantHeight_pos h0 hr k, D.approximant_strict_inactive hr k,
    (D.approximant_feasibleBases hr k).subset⟩

end CommonRefinement
end VolumePolynomials.PolyhedralSupport

end
end SupportTypeCone

end Papers.HeineShephard
