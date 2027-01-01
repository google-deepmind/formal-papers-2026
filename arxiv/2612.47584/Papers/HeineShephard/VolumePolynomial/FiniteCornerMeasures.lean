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

public import Papers.HeineShephard.VolumePolynomial.FirstVariableCoefficient
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section HalfZonotopeCaps

/-!
# Literal convex caps obtained by halving planar zonotopes

These are actual compact convex sets with Lebesgue area, not formal edge lists.
The cut through the center divides the area equally because negation exchanges
the two halves and their common line has measure zero. Nonnegative horizontal
and nonpositive vertical generators with sum `(1,-1)` give exact unit widths.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

/-- Linear functional summing the two planar coordinates. -/
def diagonalMap : Plane →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

@[simp] theorem diagonalMap_apply (p : Plane) : diagonalMap p = p.1 + p.2 := rfl

theorem volume_diagonal_zero : volume {p : Plane | p.1 + p.2 = 0} = 0 := by
  change volume (LinearMap.ker diagonalMap : Set Plane) = 0
  apply Measure.addHaar_submodule volume
  intro h
  have hmem : ((1, 0) : Plane) ∈ LinearMap.ker diagonalMap := by
    rw [h]
    trivial
  norm_num [LinearMap.mem_ker, diagonalMap] at hmem

theorem neg_mem_zonotope {vs : List Plane} {x : Plane} (hx : x ∈ zonotope vs) :
    -x ∈ zonotope vs := by
  induction vs generalizing x with
  | nil => simpa [zonotope] using hx
  | cons v vs ih =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hz
      refine ⟨-y, ih hy, (-t) • v, ?_, ?_⟩
      · exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · simp [add_comm]

theorem neg_mem_zonotope_iff (vs : List Plane) (x : Plane) :
    -x ∈ zonotope vs ↔ x ∈ zonotope vs := by
  constructor
  · intro h
    simpa using neg_mem_zonotope h
  · exact neg_mem_zonotope

/-- Part of the zonotope where the coordinate sum is nonpositive. -/
def lowerHalf (vs : List Plane) : Set Plane :=
  zonotope vs ∩ {p | p.1 + p.2 ≤ 0}

/-- Part of the zonotope where the coordinate sum is nonnegative. -/
def upperHalf (vs : List Plane) : Set Plane :=
  zonotope vs ∩ {p | 0 ≤ p.1 + p.2}

theorem lowerHalf_compact (vs : List Plane) : IsCompact (lowerHalf vs) :=
  (zonotope_compact vs).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

theorem upperHalf_compact (vs : List Plane) : IsCompact (upperHalf vs) :=
  (zonotope_compact vs).inter_right
    (isClosed_le continuous_const (continuous_fst.add continuous_snd))

theorem lowerHalf_convex (vs : List Plane) : Convex ℝ (lowerHalf vs) := by
  intro x hx y hy a b ha hb hab
  refine ⟨zonotope_convex vs hx.1 hy.1 ha hb hab, ?_⟩
  change (a • x + b • y).1 + (a • x + b • y).2 ≤ 0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hax := mul_nonpos_of_nonneg_of_nonpos ha hx.2
  have hby := mul_nonpos_of_nonneg_of_nonpos hb hy.2
  nlinarith

theorem upperHalf_eq_neg_preimage (vs : List Plane) :
    upperHalf vs = Neg.neg ⁻¹' lowerHalf vs := by
  ext x
  simp only [upperHalf, lowerHalf, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    neg_mem_zonotope_iff, Prod.fst_neg, Prod.snd_neg]
  constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩

theorem lowerHalf_union_upperHalf (vs : List Plane) :
    lowerHalf vs ∪ upperHalf vs = zonotope vs := by
  ext x
  simp only [lowerHalf, upperHalf, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases le_total (x.1 + x.2) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem volume_lowerHalf_inter_upperHalf (vs : List Plane) :
    volume (lowerHalf vs ∩ upperHalf vs) = 0 := by
  apply measure_mono_null _ volume_diagonal_zero
  intro x hx
  exact le_antisymm hx.1.2 hx.2.2

/-- Halving is a literal Lebesgue-area identity, including degenerate zonotopes. -/
theorem area_lowerHalf (vs : List Plane) :
    volume.real (lowerHalf vs) = pairArea vs / 2 := by
  have hneg : volume.real (upperHalf vs) = volume.real (lowerHalf vs) := by
    rw [upperHalf_eq_neg_preimage]
    exact congrArg ENNReal.toReal (Measure.measure_preimage_neg volume (lowerHalf vs))
  have hsplit := measureReal_union_add_inter
    (μ := (volume : Measure Plane)) (s := lowerHalf vs) (t := upperHalf vs)
    (upperHalf_compact vs).measurableSet
    (lowerHalf_compact vs).measure_lt_top.ne (upperHalf_compact vs).measure_lt_top.ne
  rw [lowerHalf_union_upperHalf, area_zonotope, hneg] at hsplit
  have hzero : volume.real (lowerHalf vs ∩ upperHalf vs) = 0 := by
    simp only [measureReal_def, volume_lowerHalf_inter_upperHalf, ENNReal.toReal_zero]
  rw [hzero] at hsplit
  linarith

/-- Translation places the diagonal endpoints at `(0,1)` and `(1,0)` when the
generators sum to `(1,-1)`. -/
def cap (vs : List Plane) : Set Plane :=
  {((1 / 2, 1 / 2) : Plane)} + lowerHalf vs

theorem cap_compact (vs : List Plane) : IsCompact (cap vs) :=
  isCompact_singleton.add (lowerHalf_compact vs)

theorem cap_convex (vs : List Plane) : Convex ℝ (cap vs) :=
  (convex_singleton _).add (lowerHalf_convex vs)

theorem area_cap (vs : List Plane) : volume.real (cap vs) = pairArea vs / 2 := by
  unfold cap
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  exact area_lowerHalf vs

theorem constant_parameter_mem_zonotope (vs : List Plane) (t : ℝ)
    (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : t • vs.sum ∈ zonotope vs := by
  induction vs with
  | nil => simp [zonotope]
  | cons v vs ih =>
      refine ⟨t • vs.sum, ih, t • v, ⟨t, ht, rfl⟩, ?_⟩
      simp only [List.sum_cons, smul_add]
      exact add_comm _ _

theorem diagonal_endpoints_mem_cap {vs : List Plane} (hsum : vs.sum = (1, -1)) :
    ((0, 1) : Plane) ∈ cap vs ∧ ((1, 0) : Plane) ∈ cap vs := by
  constructor
  · refine ⟨(1 / 2, 1 / 2), rfl, (-1 / 2 : ℝ) • vs.sum, ?_, ?_⟩
    · refine ⟨constant_parameter_mem_zonotope vs _ ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num [hsum]
    · norm_num [hsum]
  · refine ⟨(1 / 2, 1 / 2), rfl, (1 / 2 : ℝ) • vs.sum, ?_, ?_⟩
    · refine ⟨constant_parameter_mem_zonotope vs _ ⟨by norm_num, by norm_num⟩, ?_⟩
      norm_num [hsum]
    · norm_num [hsum]

theorem zonotope_coordinate_bounds {vs : List Plane} {x : Plane} (hx : x ∈ zonotope vs) :
    |x.1| ≤ (vs.map (fun v => |v.1|)).sum / 2 ∧
      |x.2| ≤ (vs.map (fun v => |v.2|)).sum / 2 := by
  induction vs generalizing x with
  | nil =>
      have hx0 : x = 0 := hx
      subst x
      simp
  | cons v vs ih =>
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hz
      have hi := ih hy
      have ht' : |t| ≤ 1 / 2 := abs_le.mpr ht
      have hfst := mul_le_mul_of_nonneg_right ht' (abs_nonneg v.1)
      have hsnd := mul_le_mul_of_nonneg_right ht' (abs_nonneg v.2)
      simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      constructor
      · have htri := abs_add_le y.1 (t * v.1)
        rw [abs_mul] at htri
        linarith [hi.1]
      · have htri := abs_add_le y.2 (t * v.2)
        rw [abs_mul] at htri
        linarith [hi.2]

theorem sum_abs_coordinates {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    (vs.map (fun v => |v.1|)).sum = vs.sum.1 ∧
      (vs.map (fun v => |v.2|)).sum = -vs.sum.2 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have hv := hvs v (List.mem_cons_self)
      have hi := ih (fun w hw => hvs w (List.mem_cons_of_mem v hw))
      simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add,
        abs_of_nonneg hv.1, abs_of_nonpos hv.2, hi.1, hi.2]
      constructor
      · trivial
      · ring

theorem cap_subset_unitSquare {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    cap vs ⊆ Icc ((0, 0) : Plane) (1, 1) := by
  intro x hx
  obtain ⟨c, hc, y, hy, rfl⟩ := hx
  change c = (1 / 2, 1 / 2) at hc
  subst c
  have hb := zonotope_coordinate_bounds hy.1
  have ha := sum_abs_coordinates hvs
  rw [ha.1, ha.2, hsum] at hb
  have hx := abs_le.mp hb.1
  have hy' := abs_le.mp hb.2
  constructor <;> constructor <;> simp only [Prod.fst_add, Prod.snd_add] <;>
    norm_num at * <;> linarith

/-- Both coordinate projections are the entire unit interval, not merely subsets. -/
theorem cap_coordinate_projections {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    Prod.fst '' cap vs = Icc (0 : ℝ) 1 ∧ Prod.snd '' cap vs = Icc (0 : ℝ) 1 := by
  have hb := cap_subset_unitSquare hvs hsum
  obtain ⟨h01, h10⟩ := diagonal_endpoints_mem_cap hsum
  have hdiag (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, 1 - t) ∈ cap vs := by
    have h := cap_convex vs h01 h10 (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    convert h using 1; ext <;> simp
  constructor
  · apply Subset.antisymm
    · rintro t ⟨x, hx, rfl⟩
      exact ⟨(hb hx).1.1, (hb hx).2.1⟩
    · intro t ht
      exact ⟨(t, 1 - t), hdiag t ht, rfl⟩
  · apply Subset.antisymm
    · rintro t ⟨x, hx, rfl⟩
      exact ⟨(hb hx).1.2, (hb hx).2.2⟩
    · intro t ht
      refine ⟨(1 - t, t), ?_, rfl⟩
      convert hdiag (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ using 1;
        ext <;> simp

end VolumePolynomials.HalfZonotope

end
end HalfZonotopeCaps

@[expose] public section FiniteCornerCaps

/-! # The exact corner deficit of a finite half-zonotope cap -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

/-- Minimum of the two cross-products of horizontal and downward edge components. -/
def cornerInteraction (v w : Plane) : ℝ :=
  min (v.1 * (-w.2)) (w.1 * (-v.2))

/-- Corner energy built from the diagonal terms and twice the pairwise interactions. -/
def cornerEnergy : List Plane → ℝ
  | [] => 0
  | v :: vs => cornerEnergy vs + v.1 * (-v.2) +
      2 * (vs.map (cornerInteraction v)).sum

theorem abs_sub_add_two_min (a b : ℝ) : |a - b| + 2 * min a b = a + b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

theorem pair_corner_identity (v w : Plane) :
    |determinant v w| + 2 * cornerInteraction v w =
      v.1 * (-w.2) + w.1 * (-v.2) := by
  have h := abs_sub_add_two_min (v.1 * (-w.2)) (w.1 * (-v.2))
  have he : v.1 * (-w.2) - w.1 * (-v.2) = -determinant v w := by
    simp only [determinant]
    ring
  rw [he, abs_neg] at h
  exact h

theorem sum_pair_corner_identity (v : Plane) (vs : List Plane) :
    (vs.map (fun w => |determinant v w|)).sum +
        2 * (vs.map (cornerInteraction v)).sum =
      v.1 * (-vs.sum.2) + vs.sum.1 * (-v.2) := by
  induction vs with
  | nil => simp
  | cons w vs ih =>
      have hp := pair_corner_identity v w
      simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
      nlinarith

/-- The full rectangle product is the sum of the zonotope area and the
double corner energy. This is an exact finite algebraic identity. -/
theorem pairArea_add_cornerEnergy (vs : List Plane) :
    pairArea vs + cornerEnergy vs = vs.sum.1 * (-vs.sum.2) := by
  induction vs with
  | nil => simp [pairArea, cornerEnergy]
  | cons v vs ih =>
      have hc := sum_pair_corner_identity v vs
      simp only [pairArea, cornerEnergy, List.sum_cons, Prod.fst_add, Prod.snd_add]
      nlinarith

/-- The area identity is proved for the actual cap defined by a halfspace cut. -/
theorem area_cap_eq_rectangle_sub_cornerEnergy (vs : List Plane) :
    volume.real (cap vs) = (vs.sum.1 * (-vs.sum.2) - cornerEnergy vs) / 2 := by
  rw [area_cap]
  linarith [pairArea_add_cornerEnergy vs]

theorem area_unit_cap {vs : List Plane} (hsum : vs.sum = (1, -1)) :
    volume.real (cap vs) = 1 / 2 - cornerEnergy vs / 2 := by
  rw [area_cap_eq_rectangle_sub_cornerEnergy, hsum]
  norm_num
  ring

theorem cornerInteraction_nonneg {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    0 ≤ cornerInteraction v w :=
  le_min (mul_nonneg hv.1 (neg_nonneg.mpr hw.2))
    (mul_nonneg hw.1 (neg_nonneg.mpr hv.2))

theorem cornerEnergy_nonneg {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) : 0 ≤ cornerEnergy vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      have hv := hvs v List.mem_cons_self
      have ht := fun w hw => hvs w (List.mem_cons_of_mem v hw)
      have hs : 0 ≤ (vs.map (cornerInteraction v)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact cornerInteraction_nonneg hv (ht w hw)
      dsimp only [cornerEnergy]
      exact add_nonneg (add_nonneg (ih ht) (mul_nonneg hv.1 (neg_nonneg.mpr hv.2)))
        (mul_nonneg (by norm_num) hs)

theorem cornerInteraction_smul (t : ℝ) (v w : Plane) :
    cornerInteraction (t • v) (t • w) = t ^ 2 * cornerInteraction v w := by
  simp only [cornerInteraction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h₁ : t * v.1 * -(t * w.2) = t ^ 2 * (v.1 * (-w.2)) := by ring
  have h₂ : t * w.1 * -(t * v.2) = t ^ 2 * (w.1 * (-v.2)) := by ring
  rw [h₁, h₂, ← mul_min_of_nonneg _ _ (sq_nonneg t)]

theorem cornerEnergy_smul (t : ℝ) (vs : List Plane) :
    cornerEnergy (vs.map (fun v => t • v)) = t ^ 2 * cornerEnergy vs := by
  induction vs with
  | nil => simp [cornerEnergy]
  | cons v vs ih =>
      simp only [List.map_cons, cornerEnergy, ih, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, List.map_map, Function.comp_def, cornerInteraction_smul]
      rw [List.sum_map_mul_left]
      ring

theorem cornerEnergy_cons_horizontal {r : ℝ} (hr : 0 ≤ r) {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy ((r, 0) :: vs) = cornerEnergy vs := by
  have hs : (vs.map (cornerInteraction (r, 0))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    simp only [cornerInteraction, neg_zero, mul_zero]
    exact min_eq_right (mul_nonneg hr (neg_nonneg.mpr (hvs v hv).2))
  simp [cornerEnergy, hs]

theorem cornerEnergy_cons_vertical {r : ℝ} (hr : 0 ≤ r) {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy ((0, -r) :: vs) = cornerEnergy vs := by
  have hs : (vs.map (cornerInteraction (0, -r))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    simp only [cornerInteraction, zero_mul, neg_neg]
    exact min_eq_left (mul_nonneg (hvs v hv).1 hr)
  simp [cornerEnergy, hs]

/-- Adding the two axis directions restores widths while preserving the
quadratic scaling of the genuine area deficit. -/
def interpolatedGenerators (t : ℝ) (vs : List Plane) : List Plane :=
  (1 - t, 0) :: (0, -(1 - t)) :: vs.map (fun v => t • v)

theorem interpolatedGenerators_signed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {vs : List Plane} (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    ∀ v ∈ interpolatedGenerators t vs, 0 ≤ v.1 ∧ v.2 ≤ 0 := by
  intro v hv
  simp only [interpolatedGenerators, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | rfl | ⟨w, hw, rfl⟩
  · exact ⟨sub_nonneg.mpr ht.2, le_rfl⟩
  · exact ⟨le_rfl, neg_nonpos.mpr (sub_nonneg.mpr ht.2)⟩
  · exact ⟨mul_nonneg ht.1 (hvs w hw).1,
      mul_nonpos_of_nonneg_of_nonpos ht.1 (hvs w hw).2⟩

theorem interpolatedGenerators_sum (t : ℝ) {vs : List Plane}
    (hsum : vs.sum = (1, -1)) : (interpolatedGenerators t vs).sum = (1, -1) := by
  simp only [interpolatedGenerators, List.sum_cons, ← List.smul_sum, hsum]
  ext <;> simp; ring

theorem cornerEnergy_interpolated {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {vs : List Plane} (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy (interpolatedGenerators t vs) = t ^ 2 * cornerEnergy vs := by
  have hm : ∀ w ∈ vs.map (fun v => t • v), 0 ≤ w.1 ∧ w.2 ≤ 0 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ⟨mul_nonneg ht.1 (hvs v hv).1,
      mul_nonpos_of_nonneg_of_nonpos ht.1 (hvs v hv).2⟩
  unfold interpolatedGenerators
  rw [cornerEnergy_cons_horizontal (sub_nonneg.mpr ht.2),
    cornerEnergy_cons_vertical (sub_nonneg.mpr ht.2) hm, cornerEnergy_smul]
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨le_rfl, neg_nonpos.mpr (sub_nonneg.mpr ht.2)⟩
  · exact hm v hv

theorem area_interpolated_cap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {vs : List Plane} (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0)
    (hsum : vs.sum = (1, -1)) :
    volume.real (cap (interpolatedGenerators t vs)) =
      1 / 2 - t ^ 2 * (1 / 2 - volume.real (cap vs)) := by
  rw [area_unit_cap (interpolatedGenerators_sum t hsum), area_unit_cap hsum,
    cornerEnergy_interpolated ht hvs]
  ring

end VolumePolynomials.HalfZonotope

end
end FiniteCornerCaps

@[expose] public section FiniteCornerMeasures

/-! # Actual slope measures and the exact area of finite convex caps -/

noncomputable section
open MeasureTheory Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace VolumePolynomials.HalfZonotope

open PlanarExtrusion

/-- Logarithm of the ratio of the downward and horizontal edge components. -/
def edgeSlope (v : Plane) : ℝ := Real.log ((-v.2) / v.1)

/-- Nonnegative square root of the product of the horizontal and downward components. -/
def edgeWeight (v : Plane) : ℝ≥0 :=
  NNReal.mk (Real.sqrt (v.1 * (-v.2))) (Real.sqrt_nonneg _)

/-- Corner feature at the logarithmic slope scaled by the edge weight. -/
def edgeVector (v : Plane) : Lp ℝ 2 (volume : Measure ℝ) :=
  (edgeWeight v : ℝ) • cornerFeature (edgeSlope v)

/-- Point mass of the edge weight at its logarithmic slope. -/
def edgeMeasure (v : Plane) : Measure ℝ :=
  edgeWeight v • Measure.dirac (edgeSlope v)

instance edgeMeasure_finite (v : Plane) : IsFiniteMeasure (edgeMeasure v) := by
  unfold edgeMeasure
  infer_instance

/-- Sum of the edge measures over a finite list of corner vectors. -/
def cornerMeasure : List Plane → Measure ℝ
  | [] => 0
  | v :: vs => cornerMeasure vs + edgeMeasure v

instance cornerMeasure_finite (vs : List Plane) : IsFiniteMeasure (cornerMeasure vs) := by
  induction vs with
  | nil => dsimp only [cornerMeasure]; infer_instance
  | cons v vs ih =>
      let : IsFiniteMeasure (cornerMeasure vs) := ih
      change IsFiniteMeasure (cornerMeasure vs + edgeMeasure v)
      infer_instance

theorem integrable_edgeMeasure (v : Plane) (f : ℝ → ℝ) : Integrable f (edgeMeasure v) :=
  (integrable_dirac (f := f) (a := edgeSlope v) eNorm_lt_top).smul_measure_nnreal

theorem integrable_cornerMeasure (vs : List Plane) (f : ℝ → ℝ) :
    Integrable f (cornerMeasure vs) := by
  induction vs with
  | nil => exact integrable_zero_measure
  | cons v vs ih => exact ih.add_measure (integrable_edgeMeasure v f)

theorem integral_edgeMeasure (v : Plane) (f : ℝ → ℝ) :
    (∫ x, f x ∂edgeMeasure v) = (edgeWeight v : ℝ) * f (edgeSlope v) := by
  change (∫ x, f x ∂(edgeWeight v • Measure.dirac (edgeSlope v))) = _
  rw [integral_smul_nnreal_measure, integral_dirac]
  rfl

theorem edgeMeasure_exponential_moments_le {v : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    (∫ x, Real.exp (-x / 2) ∂edgeMeasure v) ≤ v.1 ∧
      (∫ x, Real.exp (x / 2) ∂edgeMeasure v) ≤ -v.2 := by
  rw [integral_edgeMeasure, integral_edgeMeasure]
  change Real.sqrt (v.1 * (-v.2)) * Real.exp (-Real.log ((-v.2) / v.1) / 2) ≤ v.1 ∧
    Real.sqrt (v.1 * (-v.2)) * Real.exp (Real.log ((-v.2) / v.1) / 2) ≤ -v.2
  by_cases ha : v.1 = 0
  · simpa [ha] using neg_nonneg.mpr hv.2
  by_cases hb : v.2 = 0
  · simpa [hb] using hv.1
  have hm := atom_exponential_moments (lt_of_le_of_ne hv.1 (Ne.symm ha))
    (neg_pos.mpr (lt_of_le_of_ne hv.2 hb))
  exact ⟨hm.1.le, hm.2.le⟩

/-- Omitting axis edges can only decrease the signed coordinate totals. -/
theorem cornerMeasure_exponential_moments_le {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    (∫ x, Real.exp (-x / 2) ∂cornerMeasure vs) ≤ vs.sum.1 ∧
      (∫ x, Real.exp (x / 2) ∂cornerMeasure vs) ≤ -vs.sum.2 := by
  induction vs with
  | nil => simp [cornerMeasure]
  | cons v vs ih =>
      have hv := edgeMeasure_exponential_moments_le (hvs v List.mem_cons_self)
      have ht := ih (fun w hw => hvs w (List.mem_cons_of_mem v hw))
      simp only [cornerMeasure, integral_add_measure (integrable_cornerMeasure vs _)
        (integrable_edgeMeasure v _), List.sum_cons, Prod.fst_add, Prod.snd_add]
      constructor <;> linarith

/-- The genuine nonnegative integrals, so nonintegrability cannot make the
moment condition vacuous. -/
theorem unit_cornerMeasure_lintegral_moments {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-x / 2)) ∂cornerMeasure vs) ≤ 1 ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (x / 2)) ∂cornerMeasure vs) ≤ 1 := by
  have h := cornerMeasure_exponential_moments_le hvs
  rw [hsum] at h
  constructor
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cornerMeasure vs _)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h.1
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cornerMeasure vs _)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    simpa using ENNReal.ofReal_le_ofReal h.2

theorem inner_edgeVector {v w : Plane}
    (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) (hw : 0 ≤ w.1 ∧ w.2 ≤ 0) :
    ⟪edgeVector v, edgeVector w⟫_ℝ = cornerInteraction v w := by
  have h := weighted_cornerKernel hv.1 (neg_nonneg.mpr hv.2)
    hw.1 (neg_nonneg.mpr hw.2)
  simpa only [edgeVector, real_inner_smul_left, real_inner_smul_right, inner_cornerFeature,
    edgeWeight, edgeSlope, NNReal.coe_mk, cornerInteraction,
    mul_comm, mul_left_comm, mul_assoc] using h

theorem cornerMean_edgeMeasure (v : Plane) : cornerMean (edgeMeasure v) = edgeVector v := by
  simp only [cornerMean, edgeMeasure, integral_smul_nnreal_measure, integral_dirac,
    NNReal.smul_def, edgeVector]

theorem cornerMean_cons (v : Plane) (vs : List Plane) :
    cornerMean (cornerMeasure (v :: vs)) = cornerMean (cornerMeasure vs) + edgeVector v := by
  change (∫ x, cornerFeature x ∂(cornerMeasure vs + edgeMeasure v)) = _
  rw [integral_add_measure (integrable_cornerFeature _) (integrable_cornerFeature _)]
  exact congrArg (cornerMean (cornerMeasure vs) + ·) (cornerMean_edgeMeasure v)

theorem inner_cornerMean_edgeVector {vs : List Plane} {v : Plane}
    (hvs : ∀ w ∈ vs, 0 ≤ w.1 ∧ w.2 ≤ 0) (hv : 0 ≤ v.1 ∧ v.2 ≤ 0) :
    ⟪cornerMean (cornerMeasure vs), edgeVector v⟫_ℝ =
      (vs.map (cornerInteraction v)).sum := by
  induction vs with
  | nil => simp [cornerMeasure, cornerMean]
  | cons w vs ih =>
      rw [cornerMean_cons, inner_add_left, ih (fun z hz => hvs z (List.mem_cons_of_mem w hz)),
        real_inner_comm (edgeVector v) (edgeVector w),
        inner_edgeVector hv (hvs w List.mem_cons_self)]
      simp only [List.map_cons, List.sum_cons, add_comm]

/-- The finite algebraic energy equals the genuine double exponential-kernel
integral of the actual slope measure. Axis generators automatically carry zero mass. -/
theorem cornerEnergy_eq_mean_norm {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerEnergy vs = ‖cornerMean (cornerMeasure vs)‖ ^ 2 := by
  induction vs with
  | nil => simp [cornerEnergy, cornerMeasure, cornerMean]
  | cons v vs ih =>
      have hv := hvs v List.mem_cons_self
      have ht := fun w hw => hvs w (List.mem_cons_of_mem v hw)
      rw [cornerMean_cons, norm_add_sq_real,
        inner_cornerMean_edgeVector ht hv, ← ih ht]
      have hn : ‖edgeVector v‖ ^ 2 = v.1 * (-v.2) := by
        rw [← real_inner_self_eq_norm_sq, inner_edgeVector hv hv]
        simp [cornerInteraction]
      rw [hn]
      dsimp only [cornerEnergy]
      ring

theorem area_cap_eq_kernel_energy {vs : List Plane}
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hsum : vs.sum = (1, -1)) :
    volume.real (cap vs) = 1 / 2 -
      (1 / 2) * (∫ x, ∫ y, cornerKernel x y ∂cornerMeasure vs ∂cornerMeasure vs) := by
  rw [area_unit_cap hsum, cornerEnergy_eq_mean_norm hvs, norm_cornerMean_sq]
  ring

end VolumePolynomials.HalfZonotope

end
end FiniteCornerMeasures

end Papers.HeineShephard
