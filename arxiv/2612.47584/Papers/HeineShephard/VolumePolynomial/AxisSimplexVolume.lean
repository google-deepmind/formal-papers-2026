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
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates
public import TauCeti.Analysis.Convex.Body

namespace Papers.HeineShephard

@[expose] public section BodyContinuity

/-!
# Lebesgue-volume continuity for actual convex bodies

The proof uses separating linear functionals to show that Hausdorff convergence
preserves membership of every interior point eventually. Exterior points are
handled by positive distance. The exceptional frontier has Haar measure zero,
so dominated convergence proves continuity, including lower-dimensional limits.
-/

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology Pointwise

namespace VolumePolynomials
namespace BodySupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Maximum of the linear functional on the compact convex body. -/
def support (K : ConvexBody E) (f : E →L[ℝ] ℝ) : ℝ := sSup (f '' (K : Set E))

theorem le_support (K : ConvexBody E) (f : E →L[ℝ] ℝ) {x : E} (hx : x ∈ K) :
    f x ≤ support K f :=
  le_csSup (K.isCompact.image f.continuous).bddAbove (mem_image_of_mem f hx)

theorem support_le (K : ConvexBody E) (f : E →L[ℝ] ℝ) {a : ℝ}
    (ha : ∀ x ∈ K, f x ≤ a) : support K f ≤ a :=
  csSup_le (K.nonempty.image f) (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx)

theorem exists_support (K : ConvexBody E) (f : E →L[ℝ] ℝ) :
    ∃ x ∈ K, f x = support K f :=
  (K.isCompact.image f.continuous).sSup_mem (K.nonempty.image f)

theorem mem_iff_le_support (K : ConvexBody E) {x : E} :
    x ∈ K ↔ ∀ f : E →L[ℝ] ℝ, f x ≤ support K f := by
  refine ⟨fun hx f => le_support K f hx, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx
  exact (hux.trans_le ((h f).trans (support_le K f fun y hy => (hu y hy).le))).false

theorem support_le_add_norm_mul_dist (K L : ConvexBody E) (f : E →L[ℝ] ℝ) :
    support K f ≤ support L f + ‖f‖ * dist K L := by
  obtain ⟨x, hx, hfx⟩ := exists_support K f
  obtain ⟨y, hy, hxy⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hd : dist x y ≤ dist K L := by
    rw [← hxy]
    exact infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
  have hf : f x - f y ≤ ‖f‖ * dist x y := by
    calc
      f x - f y = f (x - y) := (map_sub f x y).symm
      _ ≤ ‖f (x - y)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm _
      _ = ‖f‖ * dist x y := by rw [dist_eq_norm]
  have hfy := le_support L f hy
  have hmul := mul_le_mul_of_nonneg_left hd (norm_nonneg f)
  rw [← hfx]
  linarith

end BodySupport

section MeasureContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem tendsto_convexBody_measure {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K : ConvexBody E} {L : ι → ConvexBody E} (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun i => μ (L i : Set E)) l (𝓝 (μ (K : Set E))) := by
  apply tendsto_measure_of_ae_tendsto_indicator l K.isCompact.measurableSet
    (fun i => (L i).isCompact.measurableSet)
    (isClosed_cthickening (E := (K : Set E)) (δ := 1)).measurableSet
    K.isBounded.cthickening.measure_lt_top.ne
  · have hevent := hL.eventually (Metric.ball_mem_nhds K zero_lt_one)
    filter_upwards [hevent] with i hi x hx
    obtain ⟨y, hy, hxy⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    apply mem_cthickening_of_dist_le x y 1 (K : Set E) hy
    rw [← hxy]
    exact (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hi.le
  · have hnull := K.convex.addHaar_frontier μ
    have hae : ∀ᵐ x ∂μ, x ∉ frontier (K : Set E) := by
      exact measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hae] with x hx
    by_cases hxK : x ∈ K
    · have hxi : x ∈ interior (K : Set E) := (mem_interior_iff_notMem_frontier hxK).mpr hx
      filter_upwards [hL.eventually (ConvexBody.eventually_mem_of_mem_interior hxi)] with i hi
      exact iff_of_true hi hxK
    · filter_upwards [hL.eventually (ConvexBody.eventually_notMem_of_notMem hxK)] with i hi
      exact iff_of_false hi hxK

theorem continuous_convexBody_measure :
    Continuous (fun K : ConvexBody E => μ (K : Set E)) := by
  rw [continuous_iff_continuousAt]
  intro K
  exact tendsto_convexBody_measure μ tendsto_id

theorem continuous_convexBody_realMeasure :
    Continuous (fun K : ConvexBody E => μ.real (K : Set E)) := by
  rw [continuous_iff_continuousAt]
  intro K
  have hfinite : μ (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  exact (ENNReal.tendsto_toReal hfinite).comp
    ((continuous_convexBody_measure μ).tendsto K)

end MeasureContinuity
end VolumePolynomials

end
end BodyContinuity

@[expose] public section AxisSimplex

noncomputable section

/-!
# Axis simplices and their literal coordinate sections

The defining body is a linear image of the coordinate simplex, hence the
convex hull of the origin and the listed axis vertices. Positive axis
lengths give an exact linear-inequality description, including a zero
dilation parameter. This is the geometric input to Theorem 2.3.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

/-- Diagonal linear map with the prescribed coordinate factors. -/
def diagonalMap {n : ℕ} (lam : Fin n → ℝ) : Space n →L[ℝ] Space n where
  toFun x i := lam i * x i
  map_add' x y := by ext i; simp only [Pi.add_apply, mul_add]
  map_smul' r x := by
    ext i
    change lam i * (r * x i) = r * (lam i * x i)
    ring
  cont := continuous_pi (fun i => continuous_const.mul (continuous_apply i))

@[simp] theorem diagonalMap_apply {n : ℕ} (lam : Fin n → ℝ) (x : Space n) (i : Fin n) :
    diagonalMap lam x i = lam i * x i := rfl

/-- Image of the standard simplex by the diagonal map. -/
def axisBody {n : ℕ} (lam : Fin n → ℝ) : Body n :=
  mapBody (diagonalMap lam) (body n)

theorem zero_mem_axisBody {n : ℕ} (lam : Fin n → ℝ) :
    (0 : Space n) ∈ axisBody lam :=
  ⟨0, zero_mem_simplex n, map_zero _⟩

theorem axisBody_finiteHull {n : ℕ} (lam : Fin n → ℝ) :
    PolytopeGeometry.IsFiniteHull (axisBody lam : Set (Space n)) :=
  (simplex_finiteHull n).linear_image (diagonalMap lam).toLinearMap

theorem axisBody_one (n : ℕ) : axisBody (fun _ : Fin n => 1) = body n := by
  apply ConvexBody.ext
  change diagonalMap (fun _ : Fin n => (1 : ℝ)) '' simplex n = simplex n
  have heq : (diagonalMap (fun _ : Fin n => (1 : ℝ)) : Space n → Space n) = id := by
    funext x i
    simp [diagonalMap]
  rw [heq, Set.image_id]

theorem axisBody_scalar {n : ℕ} (lam : Fin n → ℝ) (r : ℝ) :
    axisBody (fun i => r * lam i) = r • axisBody lam := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨diagonalMap lam y, ⟨y, hy, rfl⟩, ?_⟩
    ext i
    simp [diagonalMap, mul_assoc]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    ext i
    simp [diagonalMap, mul_assoc]

theorem mem_axisBody_iff {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (x : Space n) :
    x ∈ axisBody lam ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i / lam i ≤ 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => mul_nonneg (hlam i).le (hy.1 i), ?_⟩
    have heq (i : Fin n) : diagonalMap lam y i / lam i = y i := by
      dsimp only [diagonalMap]
      exact mul_div_cancel_left₀ _ (hlam i).ne'
    simpa only [heq] using hy.2
  · rintro ⟨hx, hs⟩
    refine ⟨fun i => x i / lam i,
      ⟨fun i => div_nonneg (hx i) (hlam i).le, hs⟩, ?_⟩
    ext i
    exact mul_div_cancel₀ _ (hlam i).ne'

theorem mem_smul_axisBody_iff {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : 0 ≤ t) (x : Space n) :
    x ∈ t • axisBody lam ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i / lam i ≤ t := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' := (mem_axisBody_iff hlam y).mp hy
    refine ⟨fun i => mul_nonneg ht (hy'.1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hy'.2 ht).trans_eq (mul_one t)
  · rintro ⟨hx, hs⟩
    by_cases ht0 : t = 0
    · have hx0 : x = 0 := by
        ext i
        change x i = 0
        have hsum : x i / lam i ≤ ∑ j, x j / lam j :=
          Finset.single_le_sum (fun j _ => div_nonneg (hx j) (hlam j).le)
            (Finset.mem_univ i)
        have hdiv : x i / lam i ≤ 0 := hsum.trans (ht0 ▸ hs)
        exact le_antisymm (by simpa only [zero_mul] using (div_le_iff₀ (hlam i)).mp hdiv) (hx i)
      rw [ht0, hx0, body_zero_smul]
      rfl
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      refine ⟨t⁻¹ • x, (mem_axisBody_iff hlam _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro i
        exact mul_nonneg (inv_nonneg.mpr ht) (hx i)
      · simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]
        rw [← div_eq_inv_mul]
        exact (div_le_one htpos).mpr hs
      · change t • (t⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]

theorem coordinate_nonnegative {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : 0 ≤ t) {x : Space n}
    (hx : x ∈ t • axisBody lam) (i : Fin n) : 0 ≤ x i :=
  ((mem_smul_axisBody_iff hlam ht x).mp hx).1 i

theorem coordinate_upper_bound {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : 0 ≤ t) {x : Space n}
    (hx : x ∈ t • axisBody lam) (i : Fin n) : x i ≤ t * lam i := by
  have hx' := (mem_smul_axisBody_iff hlam ht x).mp hx
  have h : x i / lam i ≤ t :=
    (Finset.single_le_sum (fun j _ => div_nonneg (hx'.1 j) (hlam j).le)
      (Finset.mem_univ i)).trans hx'.2
  exact (div_le_iff₀ (hlam i)).mp h

/-- A section at the first coordinate, before any Minkowski summation. -/
theorem section_smul_axisBody {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {t z : ℝ} (ht : 0 ≤ t)
    (hz0 : 0 ≤ z) (hzt : z ≤ t * lam 0) :
    {x : Space n | Fin.cons z x ∈ t • axisBody lam} =
      (t - z / lam 0) • (axisBody (Fin.tail lam) : Set (Space n)) := by
  have hr : 0 ≤ t - z / lam 0 :=
    sub_nonneg.mpr ((div_le_iff₀ (hlam 0)).mpr hzt)
  ext x
  rw [Set.mem_ofPred_eq, mem_smul_axisBody_iff hlam ht,
    show x ∈ (t - z / lam 0) • (axisBody (Fin.tail lam) : Set (Space n)) ↔
      x ∈ (t - z / lam 0) • axisBody (Fin.tail lam) from Iff.rfl,
    mem_smul_axisBody_iff (lam := Fin.tail lam) (fun i => hlam i.succ) hr x]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
    Fin.tail_def]
  constructor
  · rintro ⟨⟨_, hx⟩, hs⟩
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hs⟩
    exact ⟨⟨hz0, hx⟩, by linarith⟩

theorem scaled_simplex_subset_axisBody {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, r ≤ lam i) :
    r • body n ≤ axisBody lam := by
  rintro _ ⟨x, hx, rfl⟩
  apply (mem_axisBody_iff hlam _).mpr
  refine ⟨fun i => mul_nonneg hr (hx.1 i), ?_⟩
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans hx.2
  change r * x i / lam i ≤ x i
  apply (div_le_iff₀ (hlam i)).mpr
  nlinarith [mul_le_mul_of_nonneg_right (hle i) (hx.1 i)]

theorem diagonal_dist_le {n : ℕ} (lam mu : Fin n → ℝ)
    {x : Space n} (hx : x ∈ simplex n) :
    dist (diagonalMap lam x) (diagonalMap mu x) ≤ dist lam mu := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have hxi := (simplex_subset_unit_box n hx).2 i
  have habs : |x i| ≤ 1 := by rwa [abs_of_nonneg (hx.1 i)]
  calc
    dist (diagonalMap lam x i) (diagonalMap mu x i) =
        |lam i - mu i| * |x i| := by
      rw [Real.dist_eq]
      change |lam i * x i - mu i * x i| = |lam i - mu i| * |x i|
      rw [← sub_mul, abs_mul]
    _ ≤ |lam i - mu i| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ ≤ dist lam mu := by simpa only [Real.dist_eq] using dist_le_pi_dist lam mu i

theorem axisBody_dist_le {n : ℕ} (lam mu : Fin n → ℝ) :
    dist (axisBody lam) (axisBody mu) ≤ dist lam mu := by
  rw [← ConvexBody.hausdorffDist_coe]
  apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨diagonalMap mu x, ⟨x, hx, rfl⟩, diagonal_dist_le lam mu hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨diagonalMap lam x, ⟨x, hx, rfl⟩, by
      simpa only [dist_comm mu lam] using diagonal_dist_le mu lam hx⟩

theorem continuous_axisBody (n : ℕ) : Continuous (axisBody (n := n)) := by
  have h : LipschitzWith 1 (axisBody (n := n)) :=
    LipschitzWith.of_dist_le_mul (fun lam mu => by
      simpa only [NNReal.coe_one, one_mul] using axisBody_dist_le lam mu)
  exact h.continuous

end VolumePolynomials.AxisSimplex

end
end AxisSimplex

@[expose] public section AxisSimplexSections

noncomputable section

/-!
# Sections of a sum of two ordered axis simplices

When the first axis of the second simplex is its shortest, a section of
`t Δ + s Λ` allocates as much first-coordinate height as possible to Δ.
The proof is a literal set equality. Moving height from Λ to Δ enlarges
the remaining section because the shortest-axis multiple of Δ is
contained in the tail simplex.
-/

open Set
open scoped Pointwise BigOperators

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

theorem add_body_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D : ConvexBody E} (hAB : A ≤ B) (hCD : C ≤ D) : A + C ≤ B + D := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hAB hx, y, hCD hy, rfl⟩

theorem smul_body_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ConvexBody E} (hAB : A ≤ B) (r : ℝ) : r • A ≤ r • B := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hAB hx, rfl⟩

theorem transfer_summand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : ConvexBody E) {c : ℝ} (hc : 0 < c) (hPQ : c • P ≤ Q)
    {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδb : δ / c ≤ b) :
    (a + δ) • P + (b - δ / c) • Q ≤ a • P + b • Q := by
  have hd : 0 ≤ δ / c := div_nonneg hδ hc.le
  have hrest : 0 ≤ b - δ / c := sub_nonneg.mpr hδb
  have hdelta : δ • P ≤ (δ / c) • Q := by
    have heq : δ • P = (δ / c) • (c • P) := by
      rw [smul_smul, div_mul_cancel₀ δ hc.ne']
    rw [heq]
    exact smul_body_mono hPQ _
  calc
    (a + δ) • P + (b - δ / c) • Q =
        (a • P + δ • P) + (b - δ / c) • Q := by rw [body_add_smul P ha hδ]
    _ ≤ (a • P + (δ / c) • Q) + (b - δ / c) • Q :=
      add_body_mono (add_body_mono le_rfl hdelta) le_rfl
    _ = a • P + b • Q := by
      rw [add_assoc, ← body_add_smul Q hd hrest]
      congr 2
      ring

/-- Section of K at first coordinate z, expressed in the remaining coordinates. -/
def firstSection {n : ℕ} (K : Body (n + 1)) (z : ℝ) : Set (Space n) :=
  {x | Fin.cons z x ∈ K}

theorem firstSection_sum_support {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : (firstSection (t • body (n + 1) + s • axisBody lam) z).Nonempty) :
    0 ≤ z ∧ z ≤ t + s * lam 0 := by
  obtain ⟨x, u, hu, v, hv, heq⟩ := hne
  have hu' : u ∈ t • axisBody (fun _ : Fin (n + 1) => 1) := by
    rwa [axisBody_one]
  have h0 : u 0 + v 0 = z := congrArg (fun w : Space (n + 1) => w 0) heq
  have hu0 := coordinate_nonnegative (fun _ => zero_lt_one) ht hu' 0
  have hv0 := coordinate_nonnegative hlam hs hv 0
  have hut := coordinate_upper_bound (fun _ => zero_lt_one) ht hu' 0
  have hvs := coordinate_upper_bound hlam hs hv 0
  constructor <;> nlinarith

theorem firstSection_sum_empty {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hz : z ∉ Icc (0 : ℝ) (t + s * lam 0)) :
    firstSection (t • body (n + 1) + s • axisBody lam) z = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hne
  exact hz (firstSection_sum_support hlam ht hs hne)

theorem firstSection_sum_lower {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ)
    {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hz0 : 0 ≤ z) (hzt : z ≤ t) :
    firstSection (t • body (n + 1) + s • axisBody lam) z =
      ((t - z) • body n + s • axisBody (Fin.tail lam) : Body n) := by
  have hcontain : lam 0 • body n ≤ axisBody (Fin.tail lam) :=
    scaled_simplex_subset_axisBody (fun i => hlam i.succ) (hlam 0).le hmin
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, heq⟩
    have hu' : u ∈ t • axisBody (fun _ : Fin (n + 1) => 1) := by
      rwa [axisBody_one]
    have hu0 := coordinate_nonnegative (fun _ => zero_lt_one) ht hu' 0
    have hv0 := coordinate_nonnegative hlam hs hv 0
    have hut : u 0 ≤ t := by
      simpa only [mul_one] using coordinate_upper_bound (fun _ => zero_lt_one) ht hu' 0
    have hvs := coordinate_upper_bound hlam hs hv 0
    have h0 : u 0 + v 0 = z := congrArg (fun w : Space (n + 1) => w 0) heq
    have htail : Fin.tail u + Fin.tail v = x := by
      funext i
      exact congrArg (fun w : Space (n + 1) => w i.succ) heq
    have husection : Fin.tail u ∈ (t - u 0) • body n := by
      have h := Set.ext_iff.mp (section_smul_axisBody (fun _ => zero_lt_one) ht hu0
        (by simpa only [mul_one] using hut)) (Fin.tail u)
      have hone : Fin.tail (fun _ : Fin (n + 1) => (1 : ℝ)) =
          (fun _ : Fin n => (1 : ℝ)) := rfl
      simp only [hone, axisBody_one, div_one, Set.mem_ofPred_eq,
        ← ConvexBody.coe_smul] at h
      apply Iff.mp h
      simpa only [axisBody_one, Fin.cons_self_tail] using hu'
    have hvsection : Fin.tail v ∈ (s - v 0 / lam 0) • axisBody (Fin.tail lam) := by
      apply (Set.ext_iff.mp (section_smul_axisBody hlam hs hv0 hvs) (Fin.tail v)).mp
      change Fin.cons (v 0) (Fin.tail v) ∈
        ((s • axisBody lam : Body (n + 1)) : Set (Space (n + 1)))
      rw [Fin.cons_self_tail]
      exact hv
    have htransfer := transfer_summand (body n) (axisBody (Fin.tail lam))
      (hlam 0) hcontain (sub_nonneg.mpr hzt) hv0
      ((div_le_iff₀ (hlam 0)).mpr hvs)
    have harith : (t - z) + v 0 = t - u 0 := by linarith
    rw [harith] at htransfer
    exact htransfer ⟨Fin.tail u, husection, Fin.tail v, hvsection, htail⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    have hu' : Fin.cons z u ∈ t • body (n + 1) := by
      have h := Set.ext_iff.mp (section_smul_axisBody (fun _ : Fin (n + 1) => zero_lt_one)
        ht hz0 (by simpa only [mul_one] using hzt)) u
      have hone : Fin.tail (fun _ : Fin (n + 1) => (1 : ℝ)) =
          (fun _ : Fin n => (1 : ℝ)) := rfl
      simp only [hone, axisBody_one, div_one, Set.mem_ofPred_eq,
        ← ConvexBody.coe_smul] at h
      apply Iff.mpr h
      change u ∈ (t - z) • body n
      exact hu
    have hv' : Fin.cons 0 v ∈ s • axisBody lam := by
      apply (Set.ext_iff.mp (section_smul_axisBody hlam hs le_rfl
        (mul_nonneg hs (hlam 0).le)) v).mpr
      simp only [zero_div, sub_zero]
      change v ∈ s • axisBody (Fin.tail lam)
      exact hv
    refine ⟨Fin.cons z u, hu', Fin.cons 0 v, hv', ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact congrFun huv i

theorem firstSection_sum_upper {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ)
    {t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (htz : t ≤ z)
    (hzs : z ≤ t + s * lam 0) :
    firstSection (t • body (n + 1) + s • axisBody lam) z =
      (s - (z - t) / lam 0) • (axisBody (Fin.tail lam) : Set (Space n)) := by
  have hcontain : lam 0 • body n ≤ axisBody (Fin.tail lam) :=
    scaled_simplex_subset_axisBody (fun i => hlam i.succ) (hlam 0).le hmin
  have hr : 0 ≤ s - (z - t) / lam 0 :=
    sub_nonneg.mpr ((div_le_iff₀ (hlam 0)).mpr (by linarith))
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, heq⟩
    have hu' : u ∈ t • axisBody (fun _ : Fin (n + 1) => 1) := by
      rwa [axisBody_one]
    have hu0 := coordinate_nonnegative (fun _ => zero_lt_one) ht hu' 0
    have hv0 := coordinate_nonnegative hlam hs hv 0
    have hut : u 0 ≤ t := by
      simpa only [mul_one] using coordinate_upper_bound (fun _ => zero_lt_one) ht hu' 0
    have hvs := coordinate_upper_bound hlam hs hv 0
    have h0 : u 0 + v 0 = z := congrArg (fun w : Space (n + 1) => w 0) heq
    have htail : Fin.tail u + Fin.tail v = x := by
      funext i
      exact congrArg (fun w : Space (n + 1) => w i.succ) heq
    have husection : Fin.tail u ∈ (t - u 0) • body n := by
      have h := Set.ext_iff.mp (section_smul_axisBody (fun _ => zero_lt_one) ht hu0
        (by simpa only [mul_one] using hut)) (Fin.tail u)
      have hone : Fin.tail (fun _ : Fin (n + 1) => (1 : ℝ)) =
          (fun _ : Fin n => (1 : ℝ)) := rfl
      simp only [hone, axisBody_one, div_one, Set.mem_ofPred_eq,
        ← ConvexBody.coe_smul] at h
      apply Iff.mp h
      simpa only [axisBody_one, Fin.cons_self_tail] using hu'
    have hvsection : Fin.tail v ∈ (s - v 0 / lam 0) • axisBody (Fin.tail lam) := by
      apply (Set.ext_iff.mp (section_smul_axisBody hlam hs hv0 hvs) (Fin.tail v)).mp
      change Fin.cons (v 0) (Fin.tail v) ∈
        ((s • axisBody lam : Body (n + 1)) : Set (Space (n + 1)))
      rw [Fin.cons_self_tail]
      exact hv
    have hδb : (t - u 0) / lam 0 ≤ s - (z - t) / lam 0 := by
      have hvs' := (div_le_iff₀ (hlam 0)).mpr hvs
      have hid : (t - u 0) / lam 0 + (z - t) / lam 0 = v 0 / lam 0 := by
        rw [← add_div]
        congr 1
        linarith
      linarith
    have htransfer := transfer_summand (body n) (axisBody (Fin.tail lam))
      (hlam 0) hcontain (a := 0) le_rfl (sub_nonneg.mpr hut) hδb
    have harith : s - (z - t) / lam 0 - (t - u 0) / lam 0 = s - v 0 / lam 0 := by
      rw [sub_sub, ← add_div]
      congr 2
      linarith
    simp only [zero_add, body_zero_smul, harith] at htransfer
    exact htransfer ⟨Fin.tail u, husection, Fin.tail v, hvsection, htail⟩
  · intro hx
    have hu : Fin.cons t (0 : Space n) ∈ t • body (n + 1) := by
      refine ⟨Pi.single (0 : Fin (n + 1)) 1, coordinate_mem_simplex 0, ?_⟩
      funext i
      cases i using Fin.cases <;> simp
    have hv : Fin.cons (z - t) x ∈ s • axisBody lam := by
      apply (Set.ext_iff.mp (section_smul_axisBody hlam hs (sub_nonneg.mpr htz)
        (by linarith)) x).mpr
      exact hx
    refine ⟨Fin.cons t 0, hu, Fin.cons (z - t) x, hv, ?_⟩
    funext i
    cases i using Fin.cases <;> simp

end VolumePolynomials.AxisSimplex

end
end AxisSimplexSections

@[expose] public section AxisSimplexVolume

noncomputable section

/-!
# Actual volume recurrence for ordered axis simplices

The coordinate splitting is the measure-preserving equivalence already
proved for product Lebesgue measure. Fubini and the exact section identities
give the recurrence for the binary criterion, including zero Minkowski coefficients.
The axis lengths are strictly positive here; the final polynomial identity
extends to nonnegative lengths by Hausdorff continuity.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

theorem firstSection_measurable {n : ℕ} (K : Body (n + 1)) (z : ℝ) :
    MeasurableSet (firstSection K z) := by
  have hc : Continuous (fun x : Space n => (Fin.cons z x : Space (n + 1))) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i
  exact K.isCompact.measurableSet.preimage hc.measurable

/-- Both the integrability assertion and the equality concern the actual
Lebesgue volumes of the coordinate sections. -/
theorem firstSection_fubini {n : ℕ} (K : Body (n + 1)) :
    Integrable (fun z : ℝ => volume.real (firstSection K z)) ∧
      bodyVolume K = ∫ z : ℝ, volume.real (firstSection K z) := by
  let e : ℝ × Space n ≃ᵐ Space (n + 1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
  have he_apply (z : ℝ) (x : Space n) : e (z, x) = (Fin.cons z x : Space (n + 1)) := by
    change Fin.insertNth 0 z x = (Fin.cons z x : Space (n + 1))
    exact Fin.insertNth_zero' z x
  let f : Space (n + 1) → ℝ := (K : Set (Space (n + 1))).indicator (fun _ => 1)
  have hf : Integrable f :=
    (integrableOn_const K.isCompact.measure_ne_top).integrable_indicator
      K.isCompact.measurableSet
  have hfe : Integrable (f ∘ e) ((volume : Measure ℝ).prod (volume : Measure (Space n))) := by
    simpa only [← Measure.volume_eq_prod] using he.integrable_comp_of_integrable hf
  have hinner (z : ℝ) : (∫ x : Space n, f (e (z, x))) =
      volume.real (firstSection K z) := by
    simp only [he_apply]
    change (∫ x : Space n, (firstSection K z).indicator (fun _ => (1 : ℝ)) x) = _
    rw [integral_indicator (firstSection_measurable K z), setIntegral_const]
    simp only [smul_eq_mul, mul_one]
  have htotal : (∫ x : Space (n + 1), f x) = bodyVolume K := by
    rw [integral_indicator K.isCompact.measurableSet, setIntegral_const]
    simp only [smul_eq_mul, mul_one, bodyVolume]
  constructor
  · simpa only [Function.comp_apply, hinner] using hfe.integral_prod_left
  · have hp := integral_prod (f ∘ e) hfe
    rw [← Measure.volume_eq_prod] at hp
    simpa only [Function.comp_apply, he.integral_comp' f, htotal, hinner] using hp

theorem integral_upper_section_power (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (t s : ℝ) :
    (∫ z in t..t + s * lam, (s - (z - t) / lam) ^ n) =
      lam * s ^ (n + 1) / (n + 1) := by
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun w : ℝ => (s - w / lam) ^ n) t (a := t) (b := t + s * lam)
  simp only [sub_self, add_sub_cancel_left] at hshift
  rw [hshift, intervalIntegral.integral_comp_sub_div (fun w : ℝ => w ^ n) hlam.ne' s]
  have hcancel : s * lam / lam = s := mul_div_cancel_right₀ s hlam.ne'
  rw [hcancel, zero_div, sub_zero, sub_self, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul]
  ring

/-- The recurrence obtained from the actual sections, with the shortest
axis listed first. -/
theorem volume_sum_recurrence {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body (n + 1) + s • axisBody lam) =
      (∫ u in 0..t, bodyVolume (u • body n + s • axisBody (Fin.tail lam))) +
        lam 0 * s ^ (n + 1) / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
  let K : Body (n + 1) := t • body (n + 1) + s • axisBody lam
  let f : ℝ → ℝ := fun z => volume.real (firstSection K z)
  have hf : Integrable f := (firstSection_fubini K).1
  have htop : t ≤ t + s * lam 0 := le_add_of_nonneg_right (mul_nonneg hs (hlam 0).le)
  have hsupport : ∀ z, z ∉ Icc (0 : ℝ) (t + s * lam 0) → f z = 0 := by
    intro z hz
    dsimp only [f, K]
    rw [firstSection_sum_empty hlam ht hs hz, measureReal_empty]
  have hwhole : bodyVolume K = ∫ z in 0..t + s * lam 0, f z := by
    rw [(firstSection_fubini K).2]
    change (∫ z, f z) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (ht.trans htop)]
  have hlower : (∫ z in 0..t, f z) =
      ∫ u in 0..t, bodyVolume (u • body n + s • axisBody (Fin.tail lam)) := by
    calc
      (∫ z in 0..t, f z) = ∫ z in 0..t,
          bodyVolume ((t - z) • body n + s • axisBody (Fin.tail lam)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht
        intro z hz
        dsimp only [f, K]
        rw [firstSection_sum_lower hlam hmin ht hs hz.1.le hz.2.le]
        rfl
      _ = _ := by
        simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
          (fun u : ℝ => bodyVolume (u • body n + s • axisBody (Fin.tail lam)))
          t (a := 0) (b := t)
  have hupper : (∫ z in t..t + s * lam 0, f z) =
      lam 0 * s ^ (n + 1) / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
    calc
      (∫ z in t..t + s * lam 0, f z) =
          ∫ z in t..t + s * lam 0,
            (s - (z - t) / lam 0) ^ n * bodyVolume (axisBody (Fin.tail lam)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le htop
        intro z hz
        dsimp only [f, K]
        rw [firstSection_sum_upper hlam hmin ht hs hz.1.le hz.2.le]
        change bodyVolume ((s - (z - t) / lam 0) • axisBody (Fin.tail lam)) = _
        apply bodyVolume_smul
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (hlam 0)).mpr
        linarith [hz.2]
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_upper_section_power n (hlam 0)]
  change bodyVolume K = _
  rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := 0) (b := t))
    (hf.intervalIntegrable (a := t) (b := t + s * lam 0)), hlower, hupper]

theorem simplex_volume_zero : bodyVolume (body 0) = 1 := by
  have heq : simplex 0 = Icc (0 : Space 0) (fun _ => 1) := by
    ext x
    simp [simplex]
  change volume.real (simplex 0) = 1
  rw [heq]
  simp [measureReal_def, Real.volume_Icc_pi]

theorem simplex_volume (n : ℕ) : bodyVolume (body n) = 1 / (n.factorial : ℝ) := by
  induction n with
  | zero => simpa only [Nat.factorial_zero, Nat.cast_one, div_one] using simplex_volume_zero
  | succ n ih =>
      have hrec := volume_sum_recurrence (fun _ : Fin (n + 1) => zero_lt_one)
        (fun _ => le_rfl) (t := 1) (s := 0) zero_le_one le_rfl
      simp only [one_smul, body_zero_smul, add_zero,
        zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, zero_mul] at hrec
      rw [hrec]
      have hfn : (∫ u in (0 : ℝ)..1, bodyVolume (u • body n)) =
          ∫ u in (0 : ℝ)..1, u ^ n * bodyVolume (body n) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro u hu
        exact bodyVolume_smul _ hu.1.le
      rw [hfn, intervalIntegral.integral_mul_const, integral_pow, ih,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div, ← mul_inv]

theorem det_diagonalMap {n : ℕ} (lam : Fin n → ℝ) :
    LinearMap.det (diagonalMap lam).toLinearMap = ∏ i, lam i := by
  rw [← LinearMap.det_toMatrix']
  have hm : LinearMap.toMatrix' (diagonalMap lam).toLinearMap = Matrix.diagonal lam := by
    ext i j
    simp [LinearMap.toMatrix'_apply, diagonalMap, Matrix.diagonal_apply, Pi.single_apply]
  rw [hm, Matrix.det_diagonal]

theorem axisBody_volume {n : ℕ} (lam : Fin n → ℝ) :
    bodyVolume (axisBody lam) = |∏ i, lam i| / (n.factorial : ℝ) := by
  rw [axisBody, bodyVolume_map, det_diagonalMap, simplex_volume]
  ring

end VolumePolynomials.AxisSimplex

end
end AxisSimplexVolume

end Papers.HeineShephard
