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

public import Papers.HeineShephard.VolumePolynomial.AxisSimplexVolume
public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.PolyhedralBasis
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section SimpleSupportChamber

/-!
# Open cones of simple support vectors

A chamber fixes the strict sign of every inactive constraint at every
coordinate vertex. Consequently its feasible vertices have the same active
bases. The resulting bodies add exactly by adding their height vectors, and
every vector of real heights is a positive multiple of a difference of two
support vectors in the chamber.
-/

noncomputable section
open Set Filter Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Height of inequality i minus its value at the candidate vertex for basis b. -/
def slack (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ((LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) -
    (l i).toLinearMap.comp (vertexMap l b).toLinearMap).toContinuousLinearMap

omit [DecidableEq ι] in
@[simp] theorem slack_apply (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (i : ι) (h : ι → ℝ) : slack l b i h = h i - l i (vertexMap l b h) := rfl

omit [DecidableEq ι] in
theorem slack_eq_zero_of_mem (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    {i : ι} (hi : i ∈ b.val) (h : ι → ℝ) : slack l b i h = 0 := by
  rw [slack_apply, vertexMap_active l b h ⟨i, hi⟩, sub_self]

omit [DecidableEq ι] in
theorem slack_ne_zero_of_generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) (b : BasisIndex l) {i : ι} (hi : i ∉ b.val) :
    slack l b i h ≠ 0 := by
  classical
  intro hz
  rw [slack_apply] at hz
  have hvi : l i (vertexMap l b h) = h i := (sub_eq_zero.mp hz).symm
  have hs : Function.Surjective (evaluation l (insert i b.val)) := by
    apply hg
    apply Iff.mpr (mem_compatibleHeights l _ h)
    refine ⟨vertexMap l b h, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hvi
    · exact vertexMap_active l b h ⟨j, hj⟩
  obtain ⟨x, hx⟩ := hs (fun j => if j.val = i then 1 else 0)
  have hbx : coordinates l b x = 0 := by
    funext j
    have hj : j.val ≠ i := by rintro rfl; exact hi j.property
    have he := congrFun hx ⟨j, Finset.mem_insert_of_mem j.property⟩
    simpa only [evaluation_apply, coordinates_apply, ite_eq_right hj, Pi.zero_apply] using he
  have hx0 : x = 0 := (coordinates l b).injective (by simpa using hbx)
  have he := congrFun hx ⟨i, Finset.mem_insert_self _ _⟩
  simp only [evaluation_apply, hx0, map_zero, ite_true, zero_ne_one] at he

/-- Positive height vectors preserving all nonbasic slack signs of the reference vector. -/
def chamber (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) : Set (ι → ℝ) :=
  {h | (∀ i, 0 < h i) ∧
    ∀ b : BasisIndex l, ∀ i ∉ b.val, 0 < slack l b i h₀ * slack l b i h}

omit [DecidableEq ι] in
theorem isOpen_chamber (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) :
    IsOpen (chamber l h₀) := by
  change IsOpen ({h | ∀ i, 0 < h i} ∩
    {h | ∀ b : BasisIndex l, ∀ i, i ∉ b.val →
      0 < slack l b i h₀ * slack l b i h})
  apply IsOpen.inter
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro b
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro hi
    have hc : Continuous (fun h : ι → ℝ => slack l b i h₀ * slack l b i h) := by
      fun_prop
    exact isOpen_lt continuous_const hc

omit [DecidableEq ι] in
theorem mem_chamber_self (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hg : Generic l h) (hpos : ∀ i, 0 < h i) : h ∈ chamber l h := by
  classical
  refine ⟨hpos, fun b i hi => ?_⟩
  exact mul_self_pos.mpr (slack_ne_zero_of_generic l h hg b hi)

omit [DecidableEq ι] in
theorem chamber_add (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    {h k : ι → ℝ} (hh : h ∈ chamber l h₀) (hk : k ∈ chamber l h₀) :
    h + k ∈ chamber l h₀ := by
  refine ⟨fun i => add_pos (hh.1 i) (hk.1 i), fun b i hi => ?_⟩
  rw [map_add, mul_add]
  exact add_pos (hh.2 b i hi) (hk.2 b i hi)

omit [DecidableEq ι] in
theorem chamber_smul (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    {h : ι → ℝ} (hh : h ∈ chamber l h₀) {r : ℝ} (hr : 0 < r) :
    r • h ∈ chamber l h₀ := by
  refine ⟨fun i => mul_pos hr (hh.1 i), fun b i hi => ?_⟩
  rw [map_smul, smul_eq_mul, mul_left_comm]
  exact mul_pos hr (hh.2 b i hi)

omit [DecidableEq ι] in
theorem feasibleBases_eq_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (_hg : Generic l h₀) {h : ι → ℝ} (hh : h ∈ chamber l h₀) :
    feasibleBases l h = feasibleBases l h₀ := by
  classical
  ext b
  constructor
  · intro hb i
    by_cases hi : i ∈ b.val
    · exact (vertexMap_active l b h₀ ⟨i, hi⟩).le
    · have hp := hh.2 b i hi
      have hb' : 0 ≤ slack l b i h := by
        simpa only [slack_apply] using sub_nonneg.mpr (hb i)
      have hs : 0 ≤ slack l b i h₀ := (pos_of_mul_pos_left hp hb').le
      exact sub_nonneg.mp (by simpa only [slack_apply] using hs)
  · intro hb i
    by_cases hi : i ∈ b.val
    · exact (vertexMap_active l b h ⟨i, hi⟩).le
    · have hp := hh.2 b i hi
      have hb' : 0 ≤ slack l b i h₀ := by
        simpa only [slack_apply] using sub_nonneg.mpr (hb i)
      have hs : 0 ≤ slack l b i h := (pos_of_mul_pos_right hp hb').le
      exact sub_nonneg.mp (by simpa only [slack_apply] using hs)

omit [DecidableEq ι] in
theorem active_eq_basis_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) {h : ι → ℝ} (hh : h ∈ chamber l h₀)
    (b : BasisIndex l) : active l h (vertexMap l b h) = b.val := by
  classical
  ext i
  rw [mem_active]
  constructor
  · intro he
    by_contra hi
    have hp := hh.2 b i hi
    simp only [slack_apply, he, sub_self, mul_zero, lt_self_iff_false] at hp
  · intro hi
    exact vertexMap_active l b h ⟨i, hi⟩

omit [DecidableEq ι] in
theorem simple_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) {h : ι → ℝ} (hh : h ∈ chamber l h₀)
    {x : E} (hx : x ∈ (body l h).extremePoints ℝ) :
    Function.Bijective (evaluation l (active l h x)) := by
  classical
  obtain ⟨b, rfl⟩ := extreme_eq_vertexMap_without_generic l h hx
  rw [active_eq_basis_of_mem_chamber l h₀ hh b]
  exact b.property

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem isCompact_body_of_positive_reference [Finite ι] (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hpos : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) : IsCompact (body l h) := by
  let := Fintype.ofFinite ι
  let r : ℝ := 1 + ∑ i, |h i / h₀ i|
  have hr : 0 < r := by
    have hs : 0 ≤ ∑ i, |h i / h₀ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [r]
    linarith
  have hbound : ∀ i, h i ≤ r * h₀ i := by
    intro i
    have hi : |h i / h₀ i| ≤ ∑ j, |h j / h₀ j| :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j : ι => |h j / h₀ j|)
        (fun j _ => abs_nonneg (h j / h₀ j)) (Finset.mem_univ i)
    have hd : h i / h₀ i ≤ r := by
      have ha := le_abs_self (h i / h₀ i)
      dsimp [r]
      linarith
    exact (div_le_iff₀ (hpos i)).mp hd
  have hsub : body l h ⊆ (fun x : E => r • x) '' body l h₀ := by
    intro x hx
    refine ⟨r⁻¹ • x, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    intro i
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr ((hx i).trans (hbound i) |>.trans_eq (mul_comm r (h₀ i)))
  exact (hc.image (continuous_const.smul continuous_id)).of_isClosed_subset
    (body_isClosed l h) hsub

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem zero_mem_interior_body [Finite ι] (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hpos : ∀ i, 0 < h i) : (0 : E) ∈ interior (body l h) := by
  let := Fintype.ofFinite ι
  let U : Set E := {x | ∀ i, l i x < h i}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (l i).continuous continuous_const
  have h0 : (0 : E) ∈ U := by intro i; simpa only [map_zero] using hpos i
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hU.mem_nhds h0) (fun x hx i => (hx i).le))

omit [DecidableEq ι] in
theorem body_add_of_mem_chamber (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hg : Generic l h₀) (hpos : ∀ i, 0 < h₀ i)
    (hc : IsCompact (body l h₀)) {h k : ι → ℝ}
    (hh : h ∈ chamber l h₀) (hk : k ∈ chamber l h₀) :
    body l (h + k) = body l h + body l k := by
  classical
  apply Subset.antisymm
  · rw [body_eq_convexHull_vertices l (h + k)
      (isCompact_body_of_positive_reference l h₀ hpos hc _)]
    apply convexHull_min _ ((body_convex l h).add (body_convex l k))
    rintro x ⟨b, hb, rfl⟩
    have hb₀ : b ∈ feasibleBases l h₀ := by
      rwa [feasibleBases_eq_of_mem_chamber l h₀ hg (chamber_add l h₀ hh hk)] at hb
    have hbh : b ∈ feasibleBases l h := by
      rwa [feasibleBases_eq_of_mem_chamber l h₀ hg hh]
    have hbk : b ∈ feasibleBases l k := by
      rwa [feasibleBases_eq_of_mem_chamber l h₀ hg hk]
    change vertexMap l b (h + k) ∈ body l h + body l k
    rw [map_add]
    exact Set.add_mem_add hbh hbk
  · rintro x ⟨y, hy, z, hz, rfl⟩ i
    simpa only [map_add, Pi.add_apply] using add_le_add (hy i) (hz i)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem body_smul (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    body l (r • h) = r • body l h := by
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, by simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    intro i
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hx i)
  · rintro ⟨y, hy, rfl⟩ i
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (hy i) hr.le

omit [DecidableEq ι] in
/-- Every real support direction is represented by two actual bodies in one
simple chamber. This is the precise unrestricted extension used in the
finite-dimensional Alexandrov--Fenchel operator. -/
theorem exists_chamber_difference (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    {h : ι → ℝ} (hh : h ∈ chamber l h₀) (x : ι → ℝ) :
    ∃ (a : ℝ) (k : ι → ℝ), 0 < a ∧ k ∈ chamber l h₀ ∧ x = a • (k - h) := by
  have ht : Tendsto (fun t : ℝ => h + t • x) (𝓝 0) (𝓝 h) := by
    have hc : Continuous (fun t : ℝ => h + t • x) := by fun_prop
    simpa only [zero_smul, add_zero] using
      hc.tendsto (0 : ℝ)
  have he := ht.eventually ((isOpen_chamber l h₀).mem_nhds hh)
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp he
  have heps : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  refine ⟨(ε / 2)⁻¹, h + (ε / 2) • x, inv_pos.mpr (half_pos hε), hsmall heps, ?_⟩
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul]

end VolumePolynomials.PolyhedralSupport

end
end SimpleSupportChamber

@[expose] public section PolyhedralRefinement

/-!
# Simple refinements of a fixed bounded halfspace system

The neighborhood used to choose a generic perturbation excludes every basis
that was infeasible in the original system. At a simple vertex, maximizing
linear functionals have nonnegative coefficients in the active normal basis.
This is proved by actual short feasible segments, without invoking an
unformalized normal-cone or linear-programming theorem.
-/

noncomputable section
open Set Filter Module Metric
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convex body cut out by the supporting halfspaces at positive heights. -/
def toBody (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hpos : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) : ConvexBody E where
  carrier := body l h
  convex' := body_convex l h
  isCompact' := isCompact_body_of_positive_reference l h₀ hpos hc h
  nonempty' := ⟨0, fun i => by simpa only [map_zero] using (hh i).le⟩

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem toBody_isFiniteHull (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hpos : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) :
    PolytopeGeometry.IsFiniteHull (toBody l h₀ hpos hc h hh : Set E) := by
  exact ⟨(body l h).extremePoints ℝ, finite_extremePoints l h,
    body_eq_convexHull_extremePoints l h
      (isCompact_body_of_positive_reference l h₀ hpos hc h)⟩

/-- Height vectors with no feasible basis outside the reference set. -/
def refinementRegion (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) : Set (ι → ℝ) :=
  {h | feasibleBases l h ⊆ feasibleBases l h₀}

omit [DecidableEq ι] in
theorem isClosed_feasibleBasis (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) :
    IsClosed {h | b ∈ feasibleBases l h} := by
  change IsClosed {h | ∀ i, l i (vertexMap l b h) ≤ h i}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le ((l i).continuous.comp (vertexMap l b).continuous) (continuous_apply i)

omit [DecidableEq ι] in
theorem isOpen_refinementRegion (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ) :
    IsOpen (refinementRegion l h₀) := by
  classical
  have he : refinementRegion l h₀ = ⋂ b : BasisIndex l,
      if b ∈ feasibleBases l h₀ then Set.univ else {h | b ∈ feasibleBases l h}ᶜ := by
    ext h
    simp only [refinementRegion, mem_ofPred_eq, Set.subset_def, mem_iInter]
    apply forall_congr'
    intro b
    by_cases hb : b ∈ feasibleBases l h₀ <;> simp [hb]
  rw [he]
  apply isOpen_iInter_of_finite
  intro b
  split_ifs
  · exact isOpen_univ
  · exact (isClosed_feasibleBasis l b).isOpen_compl

omit [DecidableEq ι] [Fintype ι] in
theorem isOpen_positiveHeights [Finite ι] : IsOpen {h : ι → ℝ | ∀ i, 0 < h i} := by
  let := Fintype.ofFinite ι
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

omit [DecidableEq ι] in
/-- A bounded system with positive heights has a generic positive refinement
whose every feasible normal basis was already feasible in the original body. -/
theorem exists_generic_refinement (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hpos : ∀ i, 0 < h₀ i) :
    ∃ h : ι → ℝ, Generic l h ∧ (∀ i, 0 < h i) ∧
      feasibleBases l h ⊆ feasibleBases l h₀ := by
  classical
  have ho : IsOpen ({h : ι → ℝ | ∀ i, 0 < h i} ∩ refinementRegion l h₀) :=
    isOpen_positiveHeights.inter (isOpen_refinementRegion l h₀)
  obtain ⟨h, hg, hh⟩ := (dense_generic l).exists_mem_open ho ⟨h₀, hpos, Set.Subset.rfl⟩
  exact ⟨h, hg, hh.1, hh.2⟩

/-- Each support equality has a witness strictly satisfying every other inequality. -/
def StrictFacets (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Prop :=
  ∀ i, ∃ x : E, l i x = h i ∧ ∀ j, j ≠ i → l j x < h j

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem eventually_strictFacets [Finite ι] (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hn : ∀ i, l i ≠ 0) (hs : StrictFacets l h₀) :
    ∀ᶠ h : ι → ℝ in 𝓝 h₀, StrictFacets l h := by
  let := Fintype.ofFinite ι
  classical
  choose v hv using fun i => LinearFrame.exists_unit_value (l i) (hn i)
  choose x hxi hxj using hs
  have he : ∀ᶠ h : ι → ℝ in 𝓝 h₀, ∀ i j, j ≠ i →
      l j (x i + (h i - h₀ i) • v i) < h j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ hn => (hn hji).elim
    · have ht : ∀ᶠ h : ι → ℝ in 𝓝 h₀,
          l j (x i + (h i - h₀ i) • v i) < h j :=
        (isOpen_lt (by fun_prop) (continuous_apply j)).mem_nhds (by
          change l j (x i + (h₀ i - h₀ i) • v i) < h₀ j
          simpa only [sub_self, zero_smul, add_zero] using hxj i j hji)
      filter_upwards [ht] with h hh
      exact fun _ => hh
  filter_upwards [he] with h hh
  intro i
  refine ⟨x i + (h i - h₀ i) • v i, ?_, hh i⟩
  rw [map_add, map_smul, smul_eq_mul, hxi i, hv i, mul_one]
  ring

omit [DecidableEq ι] in
/-- Generic perturbation preserving every genuine facet, not merely the
bounded body. This supplies strictly positive facet measures in the operator. -/
theorem exists_generic_refinement_strictFacets (l : ι → E →L[ℝ] ℝ)
    (h₀ : ι → ℝ) (hn : ∀ i, l i ≠ 0) (hpos : ∀ i, 0 < h₀ i)
    (hs : StrictFacets l h₀) :
    ∃ h : ι → ℝ, Generic l h ∧ (∀ i, 0 < h i) ∧
      feasibleBases l h ⊆ feasibleBases l h₀ ∧ StrictFacets l h := by
  classical
  have he : ∀ᶠ h : ι → ℝ in 𝓝 h₀,
      (∀ i, 0 < h i) ∧ feasibleBases l h ⊆ feasibleBases l h₀ ∧ StrictFacets l h := by
    filter_upwards [isOpen_positiveHeights.mem_nhds hpos,
      (isOpen_refinementRegion l h₀).mem_nhds (show h₀ ∈ refinementRegion l h₀ from Set.Subset.rfl),
      eventually_strictFacets l h₀ hn hs] with h hp hr hf
    exact ⟨hp, hr, hf⟩
  obtain ⟨U, hUsub, hUopen, hUmem⟩ := _root_.mem_nhds_iff.mp he
  obtain ⟨h, hg, hh⟩ := (dense_generic l).exists_mem_open hUopen ⟨h₀, hUmem⟩
  exact ⟨h, hg, hUsub hh⟩

/-- Direction dual to the selected normal in the given basis. -/
def basisDirection (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) (j : b.val) : E :=
  (coordinates l b).symm (Pi.single j 1)

omit [Fintype ι] in
@[simp] theorem normal_basisDirection (l : ι → E →L[ℝ] ℝ)
    (b : BasisIndex l) (i j : b.val) :
    l i (basisDirection l b j) = if i = j then 1 else 0 := by
  change (coordinates l b ((coordinates l b).symm (Pi.single j 1))) i = _
  simp only [ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply]

omit [Fintype ι] in
theorem sum_basisDirection (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) (x : E) :
    (∑ j : b.val, l j x • basisDirection l b j) = x := by
  apply (coordinates l b).injective
  ext i
  simp only [map_sum, map_smul, coordinates_apply,
    normal_basisDirection, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

omit [Fintype ι] in
theorem functional_expansion (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l)
    (f : E →L[ℝ] ℝ) (x : E) :
    f x = ∑ j : b.val, f (basisDirection l b j) * l j x := by
  conv_lhs => rw [← sum_basisDirection l b x]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem strict_inactive_of_generic (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (hg : Generic l h) (b : BasisIndex l)
    (hb : b ∈ feasibleBases l h) (i : ι) (hi : i ∉ b.val) :
    l i (vertexMap l b h) < h i := by
  classical
  have hz := slack_ne_zero_of_generic l h hg b hi
  rw [slack_apply] at hz
  have hs : 0 ≤ h i - l i (vertexMap l b h) := sub_nonneg.mpr (hb i)
  exact sub_pos.mp (lt_of_le_of_ne hs (Ne.symm hz))

theorem exists_negative_basis_step (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (b : BasisIndex l) (_hb : b ∈ feasibleBases l h)
    (hstrict : ∀ i ∉ b.val, l i (vertexMap l b h) < h i) (j : b.val) :
    ∃ t : ℝ, 0 < t ∧ vertexMap l b h - t • basisDirection l b j ∈ body l h := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∉ b.val,
      l i (vertexMap l b h - t • basisDirection l b j) < h i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ b.val
    · exact Filter.Eventually.of_forall fun _ hn => (hn hi).elim
    · have he : ∀ᶠ t : ℝ in 𝓝 0,
          l i (vertexMap l b h - t • basisDirection l b j) < h i :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
          change l i (vertexMap l b h - (0 : ℝ) • basisDirection l b j) < h i
          simpa only [zero_smul, sub_zero] using hstrict i hi)
      filter_upwards [he] with t ht
      exact fun _ => ht
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp hnear
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  refine ⟨ε / 2, half_pos hε, fun i => ?_⟩
  by_cases hi : i ∈ b.val
  · rw [map_sub, map_smul, smul_eq_mul, vertexMap_active l b h ⟨i, hi⟩,
      normal_basisDirection l b ⟨i, hi⟩ j]
    split_ifs <;> nlinarith
  · exact (hs ht i hi).le

/-- The usual normal-cone statement at a simple vertex, with explicit
coefficients in the actual active normal basis. -/
theorem maximizing_coefficients_nonnegative (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (b : BasisIndex l) (hb : b ∈ feasibleBases l h)
    (hstrict : ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (f : E →L[ℝ] ℝ) (hf : ∀ x ∈ body l h, f x ≤ f (vertexMap l b h)) :
    ∀ j : b.val, 0 ≤ f (basisDirection l b j) := by
  intro j
  obtain ⟨t, ht, hstep⟩ := exists_negative_basis_step l h b hb hstrict j
  have he := hf _ hstep
  rw [map_sub, map_smul, smul_eq_mul] at he
  nlinarith

theorem functional_le_vertex_of_normal_bounds (l : ι → E →L[ℝ] ℝ)
    (b : BasisIndex l) (f : E →L[ℝ] ℝ)
    (hf : ∀ j : b.val, 0 ≤ f (basisDirection l b j))
    (h : ι → ℝ) {x : E} (hx : ∀ j : b.val, l j x ≤ h j) :
    f x ≤ f (vertexMap l b h) := by
  rw [functional_expansion l b f x, functional_expansion l b f (vertexMap l b h)]
  apply Finset.sum_le_sum
  intro j _
  rw [vertexMap_active]
  exact mul_le_mul_of_nonneg_left (hx j) (hf j)

omit [DecidableEq ι] in
theorem exists_maximizing_basis (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (hc : IsCompact (body l h)) (hne : (body l h).Nonempty)
    (f : E →L[ℝ] ℝ) :
    ∃ b : BasisIndex l, b ∈ feasibleBases l h ∧
      ∀ x ∈ body l h, f x ≤ f (vertexMap l b h) := by
  classical
  have he : IsExposed ℝ (body l h) (f.toExposed (body l h)) :=
    ContinuousLinearMap.toExposed.isExposed
  have hface : (f.toExposed (body l h)).Nonempty :=
    PolytopeFaces.exposed_nonempty f hc hne
  obtain ⟨x, hx⟩ := (he.isCompact hc).extremePoints_nonempty hface
  have hxbody := he.isExtreme.extremePoints_subset_extremePoints hx
  obtain ⟨b, hb⟩ := extreme_eq_vertexMap_without_generic l h hxbody
  refine ⟨b, ?_, ?_⟩
  · change vertexMap l b h ∈ body l h
    rw [hb]
    exact hxbody.1
  · intro y hy
    rw [hb]
    exact hx.1.2 y hy

end VolumePolynomials.PolyhedralSupport

end
end PolyhedralRefinement

@[expose] public section SimpleMinkowskiRefinement

/-!
# Minkowski sums with a common simple refinement

Every vertex of the perturbed total sum determines compatible supporting
vertices in each summand. Adding any positive multiple of the refinement to
each summand therefore produces exactly the same finite vertex/facet
incidence structure. This proves the common-refinement step directly from
support inequalities and finite convex hulls.
-/

noncomputable section
open Set Module
open scoped Topology Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem minkowski_eq_halfspaces_of_refinement
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (R Q : ConvexBody E) (hR : (R : Set E) = body l h) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) :
    (↑(Q + r • R) : Set E) = body l (g + r • h) := by
  classical
  ext x
  constructor
  · change x ∈ (Q : Set E) + r • (R : Set E) → _
    rintro ⟨q, hq, y, ⟨p, hp, rfl⟩, rfl⟩ i
    rw [hR] at hp
    simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_le_add (hbound q hq i) (mul_le_mul_of_nonneg_left (hp i) hr.le)
  · intro hx
    apply (BodySupport.mem_iff_le_support (Q + r • R)).mpr
    intro f
    obtain ⟨b, hb, hbmax⟩ := exists_maximizing_basis l h
      (hR ▸ R.isCompact) (hR ▸ R.nonempty) f
    have hcoeff := maximizing_coefficients_nonnegative l h b hb
      (hsimple b hb) f hbmax
    have hle := functional_le_vertex_of_normal_bounds l b f hcoeff
      (g + r • h) (fun j => hx j)
    have hp : vertexMap l b g + r • vertexMap l b h ∈ Q + r • R := by
      exact Set.add_mem_add (hvertex b hb)
        (Set.smul_mem_smul_set (by rwa [hR]))
    have hmap : vertexMap l b (g + r • h) =
        vertexMap l b g + r • vertexMap l b h := by rw [map_add, map_smul]
    rw [hmap] at hle
    exact hle.trans (BodySupport.le_support (Q + r • R) f hp)

omit [DecidableEq ι] in
theorem minkowski_eq_convexHull_refinement_vertices
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (R Q : ConvexBody E) (hR : (R : Set E) = body l h) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) :
    (↑(Q + r • R) : Set E) = convexHull ℝ
      ((fun b : BasisIndex l => vertexMap l b (g + r • h)) '' feasibleBases l h) := by
  classical
  let V : Set E :=
    (fun b : BasisIndex l => vertexMap l b (g + r • h)) '' feasibleBases l h
  have hVfin : V.Finite := (Set.toFinite _).image _
  have hVsub : V ⊆ (↑(Q + r • R) : Set E) := by
    rintro x ⟨b, hb, rfl⟩
    dsimp only
    rw [map_add, map_smul]
    exact Set.add_mem_add (hvertex b hb)
      (Set.smul_mem_smul_set (by rwa [hR]))
  apply Subset.antisymm
  · intro x hx
    by_contra hnot
    obtain ⟨f, a, hf, hfx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ V) (hVfin.isClosed_convexHull ℝ) hnot
    obtain ⟨b, hb, hbmax⟩ := exists_maximizing_basis l h
      (hR ▸ R.isCompact) (hR ▸ R.nonempty) f
    have hcoeff := maximizing_coefficients_nonnegative l h b hb
      (hsimple b hb) f hbmax
    have hxb : x ∈ body l (g + r • h) := by
      rwa [← minkowski_eq_halfspaces_of_refinement l h hsimple R Q hR g hbound hvertex hr]
    have hle := functional_le_vertex_of_normal_bounds l b f hcoeff
      (g + r • h) (fun j => hxb j)
    have hv : vertexMap l b (g + r • h) ∈ convexHull ℝ V :=
      subset_convexHull ℝ V ⟨b, hb, rfl⟩
    exact (hfx.trans_le (hle.trans (hf _ hv).le)).false
  · exact convexHull_min hVsub (Q + r • R).convex

omit [DecidableEq ι] in
theorem refinement_vertex_strict_inactive
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (Q : ConvexBody E) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) (b : BasisIndex l) (hb : b ∈ feasibleBases l h)
    (i : ι) (hi : i ∉ b.val) :
    l i (vertexMap l b (g + r • h)) < (g + r • h) i := by
  have hq := hbound _ (hvertex b hb) i
  have hp := hsimple b hb i hi
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_lt_add_of_le_of_lt hq (mul_lt_mul_of_pos_left hp hr)

omit [DecidableEq ι] in
theorem active_eq_basis_of_strict (l : ι → E →L[ℝ] ℝ)
    (h : ι → ℝ) (b : BasisIndex l)
    (hs : ∀ i ∉ b.val, l i (vertexMap l b h) < h i) :
    active l h (vertexMap l b h) = b.val := by
  classical
  ext i
  rw [mem_active]
  constructor
  · intro hi
    by_contra hni
    exact (hs i hni).ne hi
  · intro hi
    exact vertexMap_active l b h ⟨i, hi⟩

omit [DecidableEq ι] in
theorem feasibleBases_minkowski_refinement
    (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hsimple : ∀ b ∈ feasibleBases l h, ∀ i ∉ b.val, l i (vertexMap l b h) < h i)
    (R Q : ConvexBody E) (hR : (R : Set E) = body l h) (g : ι → ℝ)
    (hbound : ∀ x ∈ Q, ∀ i, l i x ≤ g i)
    (hvertex : ∀ b ∈ feasibleBases l h, vertexMap l b g ∈ Q)
    {r : ℝ} (hr : 0 < r) :
    feasibleBases l (g + r • h) = feasibleBases l h := by
  classical
  ext b
  constructor
  · intro hb
    have he := vertexMap_mem_extremePoints l b (g + r • h) hb
    rw [← minkowski_eq_halfspaces_of_refinement l h hsimple R Q hR g hbound hvertex hr,
      minkowski_eq_convexHull_refinement_vertices l h hsimple R Q hR g hbound hvertex hr] at he
    obtain ⟨a, ha, hab⟩ := extremePoints_convexHull_subset he
    dsimp only at hab
    have hactive : active l (g + r • h) (vertexMap l a (g + r • h)) = a.val :=
      active_eq_basis_of_strict l _ a
        (refinement_vertex_strict_inactive l h hsimple Q g hbound hvertex hr a ha)
    have hsub : b.val ⊆ a.val := by
      intro i hi
      rw [← hactive, mem_active, hab]
      exact vertexMap_active l b _ ⟨i, hi⟩
    have hba : b.val = a.val := Finset.eq_of_subset_of_card_le hsub (by
      rw [basisIndex_card l b, basisIndex_card l a])
    simpa only [show b = a from Subtype.ext hba] using ha
  · intro hb i
    by_cases hi : i ∈ b.val
    · exact (vertexMap_active l b _ ⟨i, hi⟩).le
    · exact (refinement_vertex_strict_inactive l h hsimple Q g hbound hvertex hr b hb i hi).le

omit [DecidableEq ι] in
/-- A feasible coordinate vertex of the total sum determines a feasible
supporting vertex of each summand. No simplicity of the summands is assumed. -/
theorem summand_vertex_mem {κ : Type*} [Fintype κ]
    (K : κ → ConvexBody E) (l : ι → E →L[ℝ] ℝ)
    (hbody : (↑(∑ k, K k) : Set E) =
      body l (fun i => ∑ k, BodySupport.support (K k) (l i)))
    (b : BasisIndex l)
    (hb : b ∈ feasibleBases l (fun i => ∑ k, BodySupport.support (K k) (l i)))
    (k : κ) : vertexMap l b (fun i => BodySupport.support (K k) (l i)) ∈ K k := by
  have hx : vertexMap l b (fun i => ∑ k, BodySupport.support (K k) (l i)) ∈ ∑ k, K k := by
    change vertexMap l b (fun i => ∑ k, BodySupport.support (K k) (l i)) ∈
      (↑(∑ k, K k) : Set E)
    rwa [hbody]
  obtain ⟨p, hp, hsum⟩ := (mem_sum_body K _).mp hx
  have heq : ∀ i ∈ b.val, l i (p k) = BodySupport.support (K k) (l i) := by
    intro i hi
    have hs : (∑ j, l i (p j)) = ∑ j, BodySupport.support (K j) (l i) := by
      rw [← map_sum, hsum, vertexMap_active l b _ ⟨i, hi⟩]
    exact (Finset.sum_eq_sum_iff_of_le
      (fun j (_ : j ∈ Finset.univ) => BodySupport.le_support (K j) (l i) (hp j))).mp hs
        k (Finset.mem_univ k)
  rw [vertexMap_unique l b _ heq]
  exact hp k

end VolumePolynomials.PolyhedralSupport

end
end SimpleMinkowskiRefinement

end Papers.HeineShephard
