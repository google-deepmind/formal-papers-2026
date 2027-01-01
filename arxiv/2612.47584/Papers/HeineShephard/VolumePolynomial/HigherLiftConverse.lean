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

public import Papers.HeineShephard.VolumePolynomial.BerwaldLevelSets
public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates

namespace Papers.HeineShephard

@[expose] public section SimplexMoments

noncomputable section

/-!
# The two moments of the cone height

The equalities are integrals over the actual coordinate simplex. They
follow from its homothetic superlevel sets and layer-cake integration.
The construction is valid in every dimension, including dimension zero;
no moment identity is supplied as an assumption.
-/

open Set MeasureTheory Filter

namespace VolumePolynomials.SimplexCoordinates

theorem height_moment (n p : ℕ) :
    (∫ x in simplex n, height x ^ (p + 1)) =
      (p + 1 : ℝ) * volume.real (simplex n) *
        ∫ t in Icc (0 : ℝ) 1, t ^ p * (1 - t) ^ n := by
  let : IsFiniteMeasure (volume.restrict (simplex n)) :=
    isFiniteMeasure_restrict.mpr (simplex_compact n).measure_ne_top
  have hnonneg : 0 ≤ᵐ[volume.restrict (simplex n)] (height : Space n → ℝ) := by
    filter_upwards [ae_restrict_mem (simplex_compact n).measurableSet] with x hx
    exact height_nonnegative hx
  have htail (t : ℝ) :
      (volume.restrict (simplex n)).real {x : Space n | t ≤ height x} =
        volume.real {x : Space n | x ∈ simplex n ∧ t ≤ height x} := by
    rw [measureReal_restrict_apply' (simplex_compact n).measurableSet]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, and_comm]
  rw [BerwaldMoments.power_layer_cake
    (continuous_height n).measurable.aemeasurable hnonneg p]
  simp only [htail]
  have hrestrict :
      (∫ t in Ioi (0 : ℝ), t ^ p *
        volume.real {x : Space n | x ∈ simplex n ∧ t ≤ height x}) =
      ∫ t in Ioc (0 : ℝ) 1, t ^ p *
        volume.real {x : Space n | x ∈ simplex n ∧ t ≤ height x} := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      nullMeasurableSet_Ioi Ioc_subset_Ioi_self
    exact Eventually.of_forall fun t ht => by
      have ht1 : 1 < t := by
        have ht0 : 0 < t := ht.1
        by_contra h
        exact ht.2 ⟨ht0, le_of_not_gt h⟩
      rw [superlevel_empty ht1, measureReal_empty, mul_zero]
  rw [hrestrict, ← integral_Icc_eq_integral_Ioc]
  have heq : (∫ t in Icc (0 : ℝ) 1, t ^ p *
        volume.real {x : Space n | x ∈ simplex n ∧ t ≤ height x}) =
      (∫ t in Icc (0 : ℝ) 1, t ^ p * (1 - t) ^ n) *
        volume.real (simplex n) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t ht ht1
    rw [superlevel_volume ht.1 (lt_of_le_of_ne ht.2 ht1)]
    ring
  rw [heq]
  ring

theorem integral_height (n : ℕ) :
    (∫ x in simplex n, height x) = volume.real (simplex n) / (n + 1 : ℝ) := by
  have h := height_moment n 0
  have href : (∫ t in Icc (0 : ℝ) 1, (1 - t) ^ n) = 1 / (n + 1 : ℝ) := by
    simpa only [div_one] using BerwaldComparison.reference_integral n zero_lt_one
  simpa only [zero_add, pow_one, Nat.cast_zero, zero_add, one_mul, pow_zero,
    href, mul_one_div] using h

theorem integral_height_sq (n : ℕ) :
    (∫ x in simplex n, height x ^ 2) =
      2 * volume.real (simplex n) / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
  have h := height_moment n 1
  have href : (∫ t in Icc (0 : ℝ) 1, t * (1 - t) ^ n) =
      1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
    simpa only [div_one, one_pow] using
      BerwaldComparison.reference_first_moment n zero_lt_one
  simpa only [one_add_one_eq_two, Nat.cast_one, pow_one, href, mul_one_div] using h

/-- Height over the n-simplex scaled by its dimension plus one. -/
def coneHeight {n : ℕ} (x : Space n) : ℝ := (n + 1 : ℝ) * height x

theorem coneHeight_nonnegative {n : ℕ} {x : Space n} (hx : x ∈ simplex n) :
    0 ≤ coneHeight x := mul_nonneg (by positivity) (height_nonnegative hx)

theorem continuous_coneHeight (n : ℕ) : Continuous (coneHeight : Space n → ℝ) :=
  continuous_const.mul (continuous_height n)

theorem coneHeight_affine {n : ℕ} (x y : Space n) {a b : ℝ} (hab : a + b = 1) :
    coneHeight (a • x + b • y) = a * coneHeight x + b * coneHeight y := by
  simp only [coneHeight, height, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith

theorem integral_coneHeight (n : ℕ) :
    (∫ x in simplex n, coneHeight x) = volume.real (simplex n) := by
  change (∫ x in simplex n, (n + 1 : ℝ) * height x) = _
  rw [integral_const_mul, integral_height]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

theorem integral_coneHeight_sq (n : ℕ) :
    (∫ x in simplex n, coneHeight x ^ 2) =
      (2 * (n + 1 : ℝ) / (n + 2 : ℝ)) * volume.real (simplex n) := by
  simp_rw [coneHeight, mul_pow]
  rw [integral_const_mul, integral_height_sq]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The two normalized moments of the height function. -/
theorem coneHeight_normalized_moments (n : ℕ) :
    (∫ x in simplex n, coneHeight x) / volume.real (simplex n) = 1 ∧
      (∫ x in simplex n, coneHeight x ^ 2) / volume.real (simplex n) =
        2 * (n + 1 : ℝ) / (n + 2 : ℝ) := by
  have hm := (simplex_volume_pos n).ne'
  rw [integral_coneHeight, integral_coneHeight_sq]
  exact ⟨div_self hm, mul_div_cancel_right₀ _ hm⟩

end VolumePolynomials.SimplexCoordinates

end
end SimplexMoments

@[expose] public section SimplexCone

noncomputable section

/-!
# The actual cone realizing the lifted slice

The cone is the image of a compact planar body times a coordinate simplex
under the explicit map `(a,y) ↦ (ρ(y) • a,y)`. Its convexity, exact fibers,
and finite convex-hull description are proved, including the zero-height
faces. These are geometric assertions about subsets, not assumed data in
a realization structure.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.SimplexCone

open SimplexCoordinates ConvexFibers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Union of fibres homothetic to A with dilation given by the scaled simplex height. -/
def coneSet (A : ConvexBody E) (k : ℕ) : Set (E × Space k) :=
  (fun p : E × Space k => (coneHeight p.2 • p.1, p.2)) ''
    ((A : Set E) ×ˢ simplex k)

theorem coneSet_compact (A : ConvexBody E) (k : ℕ) : IsCompact (coneSet A k) :=
  (A.isCompact.prod (simplex_compact k)).image
    (((continuous_coneHeight k).comp continuous_snd).smul continuous_fst |>.prodMk continuous_snd)

theorem coneSet_nonempty (A : ConvexBody E) (k : ℕ) : (coneSet A k).Nonempty :=
  (A.nonempty.prod ⟨0, zero_mem_simplex k⟩).image _

theorem coneSet_convex (A : ConvexBody E) (k : ℕ) : Convex ℝ (coneSet A k) := by
  rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩ a b ha hb hab
  let z : Space k := a • u + b • v
  let r : ℝ := coneHeight z
  have hz : z ∈ simplex k := simplex_convex k hu hv ha hb hab
  have hru : 0 ≤ coneHeight u := coneHeight_nonnegative hu
  have hrv : 0 ≤ coneHeight v := coneHeight_nonnegative hv
  have hr : 0 ≤ r := coneHeight_nonnegative hz
  have hre : r = a * coneHeight u + b * coneHeight v := coneHeight_affine u v hab
  by_cases hr0 : r = 0
  · have hu0 : a * coneHeight u = 0 := by nlinarith
    have hv0 : b * coneHeight v = 0 := by nlinarith
    obtain ⟨q, hq⟩ := A.nonempty
    refine ⟨(q, z), ⟨hq, hz⟩, Prod.ext ?_ rfl⟩
    change r • q = a • (coneHeight u • x) + b • (coneHeight v • y)
    simp only [hr0, zero_smul, smul_smul, hu0, hv0, add_zero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let c : ℝ := a * coneHeight u / r
    let d : ℝ := b * coneHeight v / r
    have hc : 0 ≤ c := div_nonneg (mul_nonneg ha hru) hr
    have hd : 0 ≤ d := div_nonneg (mul_nonneg hb hrv) hr
    have hcd : c + d = 1 := by
      dsimp only [c, d]
      rw [← add_div, ← hre, div_self hr0]
    have hrc : r * c = a * coneHeight u := by dsimp [c]; field_simp
    have hrd : r * d = b * coneHeight v := by dsimp [d]; field_simp
    refine ⟨(c • x + d • y, z), ⟨A.convex hx hy hc hd hcd, hz⟩, Prod.ext ?_ rfl⟩
    change r • (c • x + d • y) = a • (coneHeight u • x) + b • (coneHeight v • y)
    simp only [smul_add, smul_smul, hrc, hrd]

/-- Convex body over the k-simplex with homothetic fibres. -/
def coneBody (A : ConvexBody E) (k : ℕ) : ConvexBody (E × Space k) :=
  ⟨coneSet A k, coneSet_convex A k, coneSet_compact A k, coneSet_nonempty A k⟩

theorem cone_projection (A : ConvexBody E) (k : ℕ) :
    projection (coneBody A k) = simplex k := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩, rfl⟩
    exact hz
  · intro hy
    obtain ⟨a, ha⟩ := A.nonempty
    exact ⟨(coneHeight y • a, y), ⟨(a, y), ⟨ha, hy⟩, rfl⟩, rfl⟩

theorem cone_fiber (A : ConvexBody E) (k : ℕ) {y : Space k} (hy : y ∈ simplex k) :
    fiberSet (coneBody A k) y = coneHeight y • (A : Set E) := by
  ext x
  constructor
  · rintro ⟨⟨a, z⟩, ⟨ha, hz⟩, heq⟩
    have hzy : z = y := congrArg Prod.snd heq
    subst z
    exact ⟨a, ha, congrArg Prod.fst heq⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a, y), ⟨ha, hy⟩, rfl⟩

theorem cone_fiberBody (A : ConvexBody E) (k : ℕ) {y : Space k}
    (hy : y ∈ simplex k) :
    fiberBody (coneBody A k) y = coneHeight y • A := by
  apply ConvexBody.ext
  rw [coe_fiberBody _ (by rwa [cone_projection]), cone_fiber A k hy]
  rfl

/-- Embedding of the base space scaled by k+1 in the first factor. -/
def baseMap (k : ℕ) : E →L[ℝ] E × Space k :=
  (k + 1 : ℝ) • ContinuousLinearMap.inl ℝ E (Space k)

/-- Apex over the ith coordinate vertex of the simplex. -/
def apex (k : ℕ) (i : Fin k) : E × Space k := (0, Pi.single i 1)

theorem base_mem_cone (A : ConvexBody E) (k : ℕ) {a : E} (ha : a ∈ A) :
    baseMap k a ∈ coneSet A k := by
  refine ⟨(a, 0), ⟨ha, zero_mem_simplex k⟩, ?_⟩
  simp [baseMap, coneHeight, height]

theorem apex_mem_cone (A : ConvexBody E) (k : ℕ) (i : Fin k) :
    apex (E := E) k i ∈ coneSet A k := by
  obtain ⟨a, ha⟩ := A.nonempty
  refine ⟨(a, Pi.single i 1), ⟨ha, coordinate_mem_simplex i⟩, ?_⟩
  simp [apex, coneHeight, height]

/-- Convex-hull description of the lift with every base point retained. -/
theorem cone_eq_convexHull (A : ConvexBody E) (k : ℕ) :
    coneSet A k = convexHull ℝ
      ((baseMap k '' (A : Set E)) ∪ range (apex (E := E) k)) := by
  apply le_antisymm
  · rintro _ ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
    let w : Fin (k + 1) → ℝ := Fin.cons (height y) y
    let v : Fin (k + 1) → E × Space k := Fin.cons (baseMap k a) (apex k)
    apply mem_convexHull_of_exists_fintype w v
    · intro i
      cases i using Fin.cases with
      | zero => exact height_nonnegative hy
      | succ i => exact hy.1 i
    · simp [w, Fin.sum_univ_succ, height]
    · intro i
      cases i using Fin.cases with
      | zero => exact Or.inl ⟨a, ha, rfl⟩
      | succ i => exact Or.inr (mem_range_self i)
    · apply Prod.ext
      · simp [w, v, baseMap, apex, Fin.sum_univ_succ, coneHeight, smul_smul, mul_comm,
          Prod.fst_sum]
      · ext j
        simp [w, v, baseMap, apex, Fin.sum_univ_succ, Finset.sum_apply, Pi.single_apply,
          Prod.snd_sum]
  · apply convexHull_min _ (coneSet_convex A k)
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact base_mem_cone A k ha
    · exact apex_mem_cone A k i

/-- A finite generating set for the planar body gives a finite generating
set for the lifted cone. This proves the polytope assertion in the converse. -/
theorem cone_finiteHull (A : ConvexBody E) (k : ℕ)
    (hA : PolytopeGeometry.IsFiniteHull (A : Set E)) :
    PolytopeGeometry.IsFiniteHull (coneSet A k) := by
  obtain ⟨S, hS, hA⟩ := hA
  refine ⟨baseMap k '' S ∪ range (apex (E := E) k),
    (hS.image _).union (Set.finite_range _), ?_⟩
  rw [cone_eq_convexHull, hA]
  have himage : baseMap k '' convexHull ℝ S = convexHull ℝ (baseMap k '' S) := by
    simpa only [ContinuousLinearMap.coe_coe] using
      (baseMap (E := E) k).toLinearMap.image_convexHull S
  rw [himage, convexHull_convexHull_union_left]

end VolumePolynomials.SimplexCone

end
end SimplexCone

@[expose] public section HigherLiftConverse

noncomputable section

/-!
# The converse in the higher-dimensional lifting proposition

An arbitrary realization of the cubic slice is lifted by the actual cone
over a simplex. Fubini and its proved first two height moments produce
exactly `X₁^k P_{cₖ α,s,z}`. A positive Haar factor accounts for the chosen
coordinate equivalence and is removed by a common dilation.
-/

open Set MeasureTheory MvPolynomial
open scoped Pointwise BigOperators

namespace VolumePolynomials.HigherLift

open SimplexCoordinates SimplexCone ConvexFibers FiberVolume

/-- Cone over the first body with the other two bodies embedded in the base. -/
def rawTuple (k : ℕ) (K : Fin 3 → Body 3) :
    Fin 3 → ConvexBody (Space 3 × Space k) :=
  ![coneBody (K 0) k, embedBody (K 1), embedBody (K 2)]

theorem raw_sum (k : ℕ) (K : Fin 3 → Body 3) (t : Fin 3 → ℝ) :
    (∑ i, t i • rawTuple k K i) =
      t 0 • coneBody (K 0) k + embedBody (t 1 • K 1 + t 2 • K 2) := by
  simp only [rawTuple, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    embedBody, mapBody_add, mapBody_smul, add_assoc]

theorem integrated_cubic {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z))
    (k : ℕ) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ y in simplex k, bodyVolume
      ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2)) =
      volume.real (simplex k) * CubicSlice.value (correction k * α) s z t := by
  let a₂ : ℝ := 3 * α * t 0 ^ 2 * t 1 + 3 * α * t 0 ^ 2 * t 2
  let a₁ : ℝ := 3 * t 0 * t 1 ^ 2 + 3 * s * t 0 * t 2 ^ 2 +
    6 * z * t 0 * t 1 * t 2
  let a₀ : ℝ := 3 * t 1 ^ 2 * t 2 + 3 * t 1 * t 2 ^ 2
  have heval (y : Space k) (hy : y ∈ simplex k) :
      bodyVolume ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2) =
        a₂ * coneHeight y ^ 2 + a₁ * coneHeight y + a₀ := by
    have h := (CubicSlice.realizes_iff α s z K).mp hK
      ![t 0 * coneHeight y, t 1, t 2] (by
        intro i
        fin_cases i
        · exact mul_nonneg (ht 0) (coneHeight_nonnegative hy)
        · exact ht 1
        · exact ht 2)
    simp only [volumeFunction, weightedSum, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    rw [h]
    dsimp only [CubicSlice.value, a₂, a₁, a₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hρ : IntegrableOn (coneHeight : Space k → ℝ) (simplex k) :=
    (continuous_coneHeight k).continuousOn.integrableOn_compact (simplex_compact k)
  have hρ₂ : IntegrableOn (fun y : Space k => coneHeight y ^ 2) (simplex k) :=
    ((continuous_coneHeight k).pow 2).continuousOn.integrableOn_compact (simplex_compact k)
  have hconst : IntegrableOn (fun _ : Space k => a₀) (simplex k) :=
    integrableOn_const (simplex_compact k).measure_ne_top
  calc
    _ = ∫ y in simplex k, a₂ * coneHeight y ^ 2 + a₁ * coneHeight y + a₀ := by
      apply setIntegral_congr_fun (simplex_compact k).measurableSet
      exact heval
    _ = a₂ * (∫ y in simplex k, coneHeight y ^ 2) +
        a₁ * (∫ y in simplex k, coneHeight y) + a₀ * volume.real (simplex k) := by
      rw [integral_add
        (f := fun y : Space k => a₂ * coneHeight y ^ 2 + a₁ * coneHeight y)
        (g := fun _ : Space k => a₀)
        ((hρ₂.const_mul a₂).add (hρ.const_mul a₁)) hconst,
        integral_add (f := fun y : Space k => a₂ * coneHeight y ^ 2)
          (g := fun y : Space k => a₁ * coneHeight y)
          (hρ₂.const_mul a₂) (hρ.const_mul a₁),
        integral_const_mul, integral_const_mul, setIntegral_const]
      simp only [smul_eq_mul, mul_comm a₀]
    _ = _ := by
      rw [integral_coneHeight_sq, integral_coneHeight]
      dsimp only [a₂, a₁, a₀, CubicSlice.value, correction]
      ring

/-- The full volume identity before the harmless common dilation. -/
theorem raw_volume {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z))
    {k : ℕ} (hk : 0 < k) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    volume.real ((∑ i, t i • rawTuple k K i : ConvexBody (Space 3 × Space k)) : Set
      (Space 3 × Space k)) =
      volume.real (simplex k) * evaluate (coefficients k α s z) t := by
  rw [raw_sum, realVolume_scaled_sum (by simpa [Space] using hk)
    (coneBody (K 0) k) (t 1 • K 1 + t 2 • K 2) (ht 0), cone_projection]
  have hinner : (∫ y in simplex k, volume.real
      ((t 0 • fiberBody (coneBody (K 0) k) y +
        (t 1 • K 1 + t 2 • K 2) : Body 3) : Set (Space 3))) =
      ∫ y in simplex k, bodyVolume
        ((t 0 * coneHeight y) • K 0 + t 1 • K 1 + t 2 • K 2) := by
    apply setIntegral_congr_fun (simplex_compact k).measurableSet
    intro y hy
    dsimp only
    rw [cone_fiberBody (K 0) k hy, smul_smul, ← add_assoc]
    rfl
  rw [hinner, integrated_cubic hK k t ht, evaluate_coefficients]
  simp only [Space, Module.finrank_pi,
    Fintype.card_fin]
  ring

/-- Concatenate the three original coordinates with the k lift coordinates. -/
def productLinearEquiv (k : ℕ) : (Space 3 × Space k) ≃ₗ[ℝ] Space (3 + k) where
  toFun p := Fin.addCases p.1 p.2
  invFun x := (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd 3 j))
  left_inv p := by ext <;> simp
  right_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  map_add' p q := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  map_smul' r p := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp

/-- Continuous linear identification of product coordinates with the lifted coordinate space. -/
def productEquiv (k : ℕ) : (Space 3 × Space k) ≃L[ℝ] Space (3 + k) :=
  (productLinearEquiv k).toContinuousLinearEquiv

/-- Simplex volume divided by the product-coordinate volume factor. -/
def rawScale (k : ℕ) : ℝ :=
  volume.real (simplex k) / (LinearFrame.volumeFactor (productEquiv k) : ℝ)

theorem rawScale_pos (k : ℕ) : 0 < rawScale k :=
  div_pos (simplex_volume_pos k) (by exact_mod_cast LinearFrame.volumeFactor_pos (productEquiv k))

/-- Lifted body tuple expressed in the standard coordinates of dimension 3+k. -/
def coordinateTuple (k : ℕ) (K : Fin 3 → Body 3) : Fin 3 → Body (3 + k) :=
  fun i => mapBody (productEquiv k).toContinuousLinearMap (rawTuple k K i)

theorem coordinate_realizes {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z)) {k : ℕ} (hk : 0 < k) :
    Realizes (coordinateTuple k K) (rawScale k • coefficients k α s z) := by
  intro t ht
  rw [evaluate_smul]
  have hsum : weightedSum (coordinateTuple k K) t =
      mapBody (productEquiv k).toContinuousLinearMap (∑ i, t i • rawTuple k K i) := by
    rw [show mapBody (productEquiv k).toContinuousLinearMap (∑ i, t i • rawTuple k K i) =
        ∑ i, mapBody (productEquiv k).toContinuousLinearMap (t i • rawTuple k K i) from
      map_sum (mapBodyHom (productEquiv k).toContinuousLinearMap) _ _]
    simp only [weightedSum, coordinateTuple, mapBody_smul]
  have hmeasure := LinearFrame.realVolume_eq_factor_mul_image (productEquiv k)
    ((∑ i, t i • rawTuple k K i : ConvexBody (Space 3 × Space k)) : Set (Space 3 × Space k))
  rw [raw_volume hK hk t ht] at hmeasure
  rw [volumeFunction, hsum]
  change rawScale k * evaluate (coefficients k α s z) t =
    volume.real (productEquiv k '' ((∑ i, t i • rawTuple k K i : ConvexBody _) : Set _))
  have hf : (LinearFrame.volumeFactor (productEquiv k) : ℝ) ≠ 0 :=
    (show 0 < (LinearFrame.volumeFactor (productEquiv k) : ℝ) by
      exact_mod_cast LinearFrame.volumeFactor_pos (productEquiv k)).ne'
  unfold rawScale
  field_simp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hmeasure

/-- Common dilation compensating for the volume factor in dimension 3+k. -/
def dilation (k : ℕ) : ℝ := (rawScale k)⁻¹ ^ (((3 + k : ℕ) : ℝ)⁻¹)

/-- Rescaled tuple realizing the corrected lifted coefficient array. -/
def liftedTuple (k : ℕ) (K : Fin 3 → Body 3) : Fin 3 → Body (3 + k) :=
  fun i => dilation k • coordinateTuple k K i

/-- Every cubic realization lifts, without restrictions on its shape or
on the parameters beyond the original realization itself. -/
theorem lifted_realizes {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (CubicSlice.coefficients α s z)) {k : ℕ} (hk : 0 < k) :
    Realizes (liftedTuple k K) (coefficients k α s z) := by
  have hr : 0 ≤ dilation k := Real.rpow_nonneg (inv_pos.mpr (rawScale_pos k)).le _
  have hpow : dilation k ^ (3 + k) = (rawScale k)⁻¹ := by
    exact Real.rpow_inv_natCast_pow (inv_pos.mpr (rawScale_pos k)).le (by omega)
  have h := (coordinate_realizes hK hk).dilate hr
  rw [hpow, smul_smul, inv_mul_cancel₀ (rawScale_pos k).ne', one_smul] at h
  exact h

theorem mem_volumeLocus_of_cubic {α s z : ℝ}
    (h : CubicSlice.coefficients α s z ∈ VolumeLocus 3 3) {k : ℕ} (hk : 0 < k) :
    coefficients k α s z ∈ VolumeLocus 3 (3 + k) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨liftedTuple k K, lifted_realizes hK hk⟩

/-- Finite convex hulls remain finite convex hulls through the construction. -/
theorem lifted_finiteHull (k : ℕ) (K : Fin 3 → Body 3)
    (hK : ∀ i, PolytopeGeometry.IsFiniteHull (K i : Set (Space 3))) (i : Fin 3) :
    PolytopeGeometry.IsFiniteHull (liftedTuple k K i : Set (Space (3 + k))) := by
  apply PolytopeGeometry.IsFiniteHull.smul
  apply PolytopeGeometry.IsFiniteHull.linear_image
  fin_cases i
  · exact cone_finiteHull (K 0) k (hK 0)
  · exact (hK 1).linear_image (ContinuousLinearMap.inl ℝ (Space 3) (Space k)).toLinearMap
  · exact (hK 2).linear_image (ContinuousLinearMap.inl ℝ (Space 3) (Space k)).toLinearMap

end VolumePolynomials.HigherLift

end
end HigherLiftConverse

end Papers.HeineShephard
