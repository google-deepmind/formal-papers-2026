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
public import Papers.HeineShephard.VolumePolynomial.FiniteRepresentedPolygons
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section BerwaldMoments
noncomputable section

/-!
# Measurability and the actual moment identities

A bounded concave function is allowed to be discontinuous on the boundary
of its convex domain. Its interior continuity and the null frontier give
the required almost-everywhere measurability. The moment identities below
are actual Lebesgue integrals, obtained from Mathlib's layer-cake theorem.
-/

open Set MeasureTheory Filter

namespace VolumePolynomials.BerwaldMoments

section ConvexDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open BerwaldLevelSets

theorem convex_ae_eq_interior {Z : Set E} (hZ : Convex ℝ Z) :
    Z =ᵐ[volume] interior Z := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hZ.addHaar_frontier volume)] with x hx
  exact ⟨fun hxZ => (mem_interior_iff_notMem_frontier hxZ).mpr hx,
    fun hxZ => interior_subset hxZ⟩

theorem concave_aestronglyMeasurable {Z : Set E} {f : E → ℝ}
    (hf : ConcaveOn ℝ Z f) : AEStronglyMeasurable f (volume.restrict Z) := by
  rw [Measure.restrict_congr_set (convex_ae_eq_interior hf.1)]
  exact hf.continuousOn_interior.aestronglyMeasurable isOpen_interior.measurableSet

theorem bounded_concave_integrable_signed {Z : Set E} {f : E → ℝ}
    (hZ : IsCompact Z) (hf : ConcaveOn ℝ Z f) {C : ℝ}
    (hb : ∀ x ∈ Z, ‖f x‖ ≤ C) : IntegrableOn f Z := by
  let : IsFiniteMeasure (volume.restrict Z) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hZ.measure_lt_top⟩
  apply (integrable_const C).mono' (concave_aestronglyMeasurable hf)
  filter_upwards [ae_restrict_mem hZ.measurableSet] with x hx
  exact hb x hx

/-- Boundary values require no continuity hypothesis. -/
theorem bounded_concave_integrable {Z : Set E} {f : E → ℝ}
    (hZ : IsCompact Z) (hf : ConcaveOn ℝ Z f) {M : ℝ}
    (hn : ∀ x ∈ Z, 0 ≤ f x) (hb : ∀ x ∈ Z, f x ≤ M) :
    IntegrableOn f Z := by
  let : IsFiniteMeasure (volume.restrict Z) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hZ.measure_lt_top⟩
  apply Integrable.of_mem_Icc 0 M (concave_aestronglyMeasurable hf).aemeasurable
  filter_upwards [ae_restrict_mem hZ.measurableSet] with x hx
  exact ⟨hn x hx, hb x hx⟩

theorem concave_pow_integrable {Z : Set E} {f : E → ℝ}
    (hZ : IsCompact Z) (hf : ConcaveOn ℝ Z f) {M : ℝ} (_hM : 0 ≤ M)
    (hn : ∀ x ∈ Z, 0 ≤ f x) (hb : ∀ x ∈ Z, f x ≤ M) (p : ℕ) :
    IntegrableOn (fun x => f x ^ p) Z := by
  let : IsFiniteMeasure (volume.restrict Z) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hZ.measure_lt_top⟩
  apply Integrable.of_mem_Icc 0 (M ^ p)
    ((concave_aestronglyMeasurable hf).aemeasurable.pow_const p)
  filter_upwards [ae_restrict_mem hZ.measurableSet] with x hx
  exact ⟨pow_nonneg (hn x hx) p, pow_le_pow_left₀ (hn x hx) (hb x hx) p⟩

/-- Fraction of the base volume on which the function is at least t. -/
def tail (Z : Set E) (f : E → ℝ) (t : ℝ) : ℝ :=
  volume.real (superlevel Z f t) / volume.real Z

theorem tail_nonnegative (Z : Set E) (f : E → ℝ) (t : ℝ) : 0 ≤ tail Z f t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem tail_antitone {Z : Set E} (hZ : IsCompact Z) (f : E → ℝ) :
    Antitone (tail Z f) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact measureReal_mono (fun _ hx => ⟨hx.1, hst.trans hx.2⟩)
    (ne_top_of_le_ne_top hZ.measure_ne_top
      (measure_mono (superlevel_subset Z f s)))

theorem tail_le_one {Z : Set E} (hZ : IsCompact Z) (f : E → ℝ) (t : ℝ) :
    tail Z f t ≤ 1 := by
  by_cases hz : volume.real Z = 0
  · simp [tail, hz]
  · apply (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr
    exact measureReal_mono (superlevel_subset Z f t) hZ.measure_ne_top

theorem tail_zero_of_sup_lt {Z : Set E} {f : E → ℝ}
    (hb : BddAbove (f '' Z)) {t : ℝ} (ht : sSup (f '' Z) < t) : tail Z f t = 0 := by
  have he : superlevel Z f t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact not_le_of_gt ht (hx.2.trans (le_csSup hb ⟨x, hx.1, rfl⟩))
  simp only [tail, he, measureReal_empty, zero_div]

/-- Normalized superlevel volume set to zero at and above the supremum. -/
def clippedTail (Z : Set E) (f : E → ℝ) (t : ℝ) : ℝ :=
  if t < sSup (f '' Z) then tail Z f t else 0

theorem clippedTail_ae_eq_tail {Z : Set E} {f : E → ℝ}
    (hb : BddAbove (f '' Z)) : clippedTail Z f =ᵐ[volume] tail Z f := by
  filter_upwards [volume.ae_ne (sSup (f '' Z))] with t ht
  by_cases hlt : t < sSup (f '' Z)
  · simp only [clippedTail, ite_eq_left hlt]
  · rw [clippedTail, ite_eq_right hlt]
    exact (tail_zero_of_sup_lt hb (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht))).symm

theorem clippedTail_nonnegative (Z : Set E) (f : E → ℝ) (t : ℝ) :
    0 ≤ clippedTail Z f t := by
  unfold clippedTail
  split_ifs
  · exact tail_nonnegative Z f t
  · exact le_rfl

theorem clippedTail_antitone {Z : Set E} (hZ : IsCompact Z) (f : E → ℝ) :
    Antitone (clippedTail Z f) := by
  intro s t hst
  by_cases ht : t < sSup (f '' Z)
  · simp only [clippedTail, ite_eq_left ht, ite_eq_left (hst.trans_lt ht)]
    exact tail_antitone hZ f hst
  · rw [clippedTail, ite_eq_right ht]
    exact clippedTail_nonnegative Z f s

theorem clippedTail_integrableOn {Z : Set E} (hZ : IsCompact Z) (f : E → ℝ)
    (a b : ℝ) : IntegrableOn (clippedTail Z f) (Icc a b) :=
  ((clippedTail_antitone hZ f).antitoneOn (Icc a b)).integrableOn_isCompact isCompact_Icc

theorem clippedTail_first_moment_integrableOn {Z : Set E} (hZ : IsCompact Z)
    (f : E → ℝ) {a : ℝ} (_ha : 0 ≤ a) :
    IntegrableOn (fun t => t * clippedTail Z f t) (Icc 0 a) := by
  apply (clippedTail_integrableOn hZ f 0 a).bdd_mul (c := a)
    continuous_id.measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2

theorem moment_identity {Z : Set E} {f : E → ℝ}
    (hZ : IsCompact Z) (hf : ConcaveOn ℝ Z f) (hn : ∀ x ∈ Z, 0 ≤ f x)
    (hb : BddAbove (f '' Z)) (p : ℕ) :
    (∫ x in Z, f x ^ (p + 1)) / volume.real Z =
      (p + 1 : ℝ) * ∫ t in Ioi 0, t ^ p * clippedTail Z f t := by
  let : IsFiniteMeasure (volume.restrict Z) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hZ.measure_lt_top⟩
  have hn' : 0 ≤ᵐ[volume.restrict Z] f := by
    filter_upwards [ae_restrict_mem hZ.measurableSet] with x hx
    exact hn x hx
  have ht (t : ℝ) : (volume.restrict Z).real {x | t ≤ f x} =
      volume.real (superlevel Z f t) := by
    unfold Measure.real
    rw [Measure.restrict_apply' hZ.measurableSet]
    apply congrArg (fun S : Set E => (volume S).toReal)
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, superlevel, and_comm]
  rw [power_layer_cake (concave_aestronglyMeasurable hf).aemeasurable hn' p]
  simp only [ht]
  rw [mul_div_assoc, ← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (clippedTail_ae_eq_tail hb)] with t ht'
  rw [ht', tail, mul_div_assoc]

/-- A finite upper integration limit is justified by the actual support of
the survival function, including a possible positive plateau at its maximum. -/
theorem moment_identity_bounded {Z : Set E} {f : E → ℝ}
    (hZ : IsCompact Z) (hf : ConcaveOn ℝ Z f) (hn : ∀ x ∈ Z, 0 ≤ f x)
    (hb : BddAbove (f '' Z)) {a : ℝ} (ha : sSup (f '' Z) ≤ a) (p : ℕ) :
    (∫ x in Z, f x ^ (p + 1)) / volume.real Z =
      (p + 1 : ℝ) * ∫ t in Icc 0 a, t ^ p * clippedTail Z f t := by
  rw [moment_identity hZ hf hn hb p, integral_Icc_eq_integral_Ioc]
  congr 1
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    nullMeasurableSet_Ioi Ioc_subset_Ioi_self
  exact Eventually.of_forall fun t ht => by
    have hta : a < t := by
      have ht0 := ht.1
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and] at ht
      exact lt_of_not_ge (ht.2 ht0)
    simp only [clippedTail, ite_eq_right (not_lt.mpr (ha.trans hta.le)), mul_zero]

end ConvexDomain

end VolumePolynomials.BerwaldMoments

end
end BerwaldMoments

@[expose] public section SharpBerwald
noncomputable section

/-!
# The sharp second-moment inequality for bounded concave functions

All moments are uniform Lebesgue averages over the actual convex domain.
No regularity at its boundary, strict positivity of the function, or
attainment of its supremum is assumed.
-/

open Set MeasureTheory Module

namespace VolumePolynomials

open BerwaldComparison BerwaldLevelSets BerwaldMoments

/-- Factor 2(k+1)/(k+2) in the second-moment inequality on a k-dimensional base. -/
def berwaldConstant (k : ℕ) : ℝ := 2 * (k + 1 : ℝ) / (k + 2 : ℝ)

/-- Integral over Z divided by its Lebesgue volume. -/
def uniformAverage {E : Type*} [MeasureSpace E]
    (Z : Set E) (f : E → ℝ) : ℝ := (∫ x in Z, f x) / volume.real Z

/-- The scalar averaging estimate in arbitrary positive finite
dimension. The positive volume assumption specifies the uniform averaging
operation already required by the integral. -/
theorem sharp_berwald_second_moment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < finrank ℝ E) {Z : Set E} (hZ : IsCompact Z)
    (hvol : 0 < volume.real Z) {f : E → ℝ} (hf : ConcaveOn ℝ Z f)
    (hn : ∀ x ∈ Z, 0 ≤ f x) (hb : BddAbove (f '' Z)) :
    uniformAverage Z (fun x => f x ^ 2) ≤
      berwaldConstant (finrank ℝ E) * uniformAverage Z f ^ 2 := by
  have hne : Z.Nonempty := by
    by_contra h
    have hz : Z = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [hz, measureReal_empty, lt_self_iff_false] at hvol
  let M : ℝ := sSup (f '' Z)
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hne
    exact (hn x hx).trans (le_csSup hb ⟨x, hx, rfl⟩)
  by_cases hM : M = 0
  · have hzero : ∀ x ∈ Z, f x = 0 := by
      intro x hx
      apply le_antisymm _ (hn x hx)
      have hfx : f x ≤ M := le_csSup hb ⟨x, hx, rfl⟩
      simpa only [hM] using hfx
    have hi : (∫ x in Z, f x) = 0 := by
      calc
        (∫ x in Z, f x) = ∫ x in Z, (0 : ℝ) :=
          setIntegral_congr_fun hZ.measurableSet hzero
        _ = 0 := integral_zero _ _
    have hi2 : (∫ x in Z, f x ^ 2) = 0 := by
      calc
        (∫ x in Z, f x ^ 2) = ∫ x in Z, (0 : ℝ) := by
          apply setIntegral_congr_fun hZ.measurableSet
          intro x hx
          change f x ^ 2 = 0
          rw [hzero x hx, zero_pow (by decide : 2 ≠ 0)]
        _ = 0 := integral_zero _ _
    simp only [uniformAverage, hi, hi2, zero_div, zero_pow (by decide : 2 ≠ 0),
      mul_zero, le_refl]
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM)
    have hconc := rootTail_concave_nonnegative hdim.ne' hZ hne hvol hf
    have hpow : ∀ t ∈ Ico 0 M, clippedTail Z f t = rootTail Z f t ^ finrank ℝ E := by
      intro t ht
      rw [clippedTail, ite_eq_left ht.2, rootTail_pow hdim.ne', tail]
    have hz : ∀ t, M ≤ t → clippedTail Z f t = 0 := by
      intro t ht
      exact ite_eq_right (not_lt.mpr ht)
    have hbound := sharp_moment_bound hdim hMpos
      (rootTail Z f) (clippedTail Z f) hconc (rootTail_zero hvol hn)
      (fun t _ => rootTail_nonnegative Z f t) hpow hz
      (fun a _ => clippedTail_integrableOn hZ f 0 a)
      (fun _ ha => clippedTail_first_moment_integrableOn hZ f ha)
    have hfirst : uniformAverage Z f = ∫ t in Icc 0 M, clippedTail Z f t := by
      simpa only [uniformAverage, Nat.zero_add, pow_one, Nat.cast_zero,
        zero_add, pow_zero, one_mul] using
        moment_identity_bounded hZ hf hn hb (a := M) le_rfl 0
    have hsecond : uniformAverage Z (fun x => f x ^ 2) =
        2 * ∫ t in Icc 0 M, t * clippedTail Z f t := by
      simpa only [uniformAverage, Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two,
        pow_one] using moment_identity_bounded hZ hf hn hb (a := M) le_rfl 1
    rw [hsecond, hfirst]
    exact hbound

end VolumePolynomials

end
end SharpBerwald

@[expose] public section MinkowskiAverages

noncomputable section

/-!
# Minkowski averages of actual convex fibers

Finite-dimensional averaging is applied to finitely many support or other
monotone Minkowski functionals at a time. Blaschke compactness and the finite
intersection property then produce one actual body satisfying every average
identity simultaneously. This avoids assuming a representation theorem for
abstract support functions or continuity of fibers at the boundary.
-/

open Set Metric MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.MinkowskiAverages

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Volume raised to the reciprocal of the ambient dimension. -/
def rootVolume (K : ConvexBody E) : ℝ :=
  volume.real (K : Set E) ^ ((finrank ℝ E : ℝ)⁻¹)

theorem rootVolume_nonnegative (K : ConvexBody E) : 0 ≤ rootVolume K :=
  Real.rpow_nonneg measureReal_nonneg _

theorem continuous_rootVolume : Continuous (rootVolume (E := E)) :=
  (continuous_convexBody_realMeasure volume).rpow_const
    (fun _ => Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))

theorem rootVolume_mono {K L : ConvexBody E} (h : (K : Set E) ⊆ L) :
    rootVolume K ≤ rootVolume L :=
  Real.rpow_le_rpow measureReal_nonneg (measureReal_mono h L.isCompact.measure_ne_top)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem rootVolume_minkowski_concave (hdim : finrank ℝ E ≠ 0)
    (K L : ConvexBody E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * rootVolume K + b * rootVolume L ≤ rootVolume (a • K + b • L) := by
  exact TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim
    K.nonempty L.nonempty L.isCompact.measurableSet.nullMeasurableSet ha hb
    (a • K + b • L).isCompact.measure_ne_top

/-- Convex bodies contained in the closed ball of radius R around zero. -/
def boundedBodies (R : ℝ) : Set (ConvexBody E) :=
  {K | (K : Set E) ⊆ closedBall 0 R}

omit [MeasurableSpace E] [BorelSpace E] in
theorem boundedBodies_compact (R : ℝ) : IsCompact (boundedBodies (E := E) R) :=
  isCompact_bodies_subset_compact (isCompact_closedBall 0 R)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem boundedBodies_combination {R : ℝ} {K L : ConvexBody E}
    (hK : K ∈ boundedBodies R) (hL : L ∈ boundedBodies R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • K + b • L ∈ boundedBodies R := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact convex_closedBall (0 : E) R (hK hx) (hL hy) ha hb hab

/-- Nonnegative heights below the volume root over bodies bounded by R. -/
def bodyHypograph (R : ℝ) : Set (ConvexBody E × ℝ) :=
  {p | p.1 ∈ boundedBodies R ∧ 0 ≤ p.2 ∧ p.2 ≤ rootVolume p.1}

theorem bodyHypograph_compact (R : ℝ) : IsCompact (bodyHypograph (E := E) R) := by
  obtain ⟨B, hB⟩ := ((boundedBodies_compact (E := E) R).image continuous_rootVolume).bddAbove
  have heq : bodyHypograph (E := E) R =
      (boundedBodies R ×ˢ Icc 0 B) ∩ {p : ConvexBody E × ℝ | p.2 ≤ rootVolume p.1} := by
    ext p
    constructor
    · rintro ⟨hp, hz0, hzK⟩
      exact ⟨⟨hp, hz0, hzK.trans (hB ⟨p.1, hp, rfl⟩)⟩, hzK⟩
    · rintro ⟨⟨hp, hz0, _⟩, hzK⟩
      exact ⟨hp, hz0, hzK⟩
  rw [heq]
  exact ((boundedBodies_compact R).prod isCompact_Icc).inter_right
    (isClosed_le continuous_snd (continuous_rootVolume.comp continuous_fst))

/-- Record finitely many functional values of the body together with its height. -/
def finiteObservation {ι : Type*} (F : ι → MinkowskiFunctional E)
    (p : ConvexBody E × ℝ) : (ι → ℝ) × ℝ := (fun i => F i p.1, p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_finiteObservation {ι : Type*} (F : ι → MinkowskiFunctional E) :
    Continuous (finiteObservation F) :=
  (continuous_pi (fun i => (F i).continuous_toFun.comp continuous_fst)).prodMk continuous_snd

theorem finiteObservation_image_convex {ι : Type*} (hdim : finrank ℝ E ≠ 0)
    (F : ι → MinkowskiFunctional E) (R : ℝ) :
    Convex ℝ (finiteObservation F '' bodyHypograph R) := by
  rintro _ ⟨⟨K, x⟩, ⟨hK, hx0, hxK⟩, rfl⟩
    _ ⟨⟨L, y⟩, ⟨hL, hy0, hyL⟩, rfl⟩ a b ha hb hab
  refine ⟨(a • K + b • L, a * x + b * y), ?_, ?_⟩
  · refine ⟨boundedBodies_combination hK hL ha hb hab,
      add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0), ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hxK ha)
      (mul_le_mul_of_nonneg_left hyL hb)).trans
      (rootVolume_minkowski_concave hdim K L ha hb)
  · ext i
    · exact (F i).map_convex_combination K L ha hb
    · rfl

section Fibers

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
  {Z : Set U} {K : U → ConvexBody E}

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
theorem rootVolume_fiber_concave (hdim : finrank ℝ E ≠ 0)
    (hK : FiberConcave Z K) : ConcaveOn ℝ Z (fun y => rootVolume (K y)) := by
  refine ⟨hK.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (rootVolume_minkowski_concave hdim (K x) (K y) ha hb).trans
    (rootVolume_mono (hK.2 x hx y hy a b ha hb hab))

omit [MeasurableSpace E] [BorelSpace E] in
theorem functional_fiber_integrable (hZ : IsCompact Z) (hK : FiberConcave Z K)
    {R : ℝ} (hR : ∀ y ∈ Z, K y ∈ boundedBodies R) (φ : MinkowskiFunctional E) :
    IntegrableOn (fun y => φ (K y)) Z := by
  obtain ⟨B, hB⟩ := ((boundedBodies_compact (E := E) R).image
    φ.continuous_toFun).isBounded.exists_norm_le
  exact BerwaldMoments.bounded_concave_integrable_signed hZ
    (hK.functional_concave φ) (fun y hy => hB _ ⟨K y, hR y hy, rfl⟩)

theorem rootVolume_fiber_integrable (hdim : finrank ℝ E ≠ 0)
    (hZ : IsCompact Z) (hK : FiberConcave Z K)
    {R : ℝ} (hR : ∀ y ∈ Z, K y ∈ boundedBodies R) :
    IntegrableOn (fun y => rootVolume (K y)) Z := by
  obtain ⟨B, hB⟩ := ((boundedBodies_compact (E := E) R).image
    continuous_rootVolume).isBounded.exists_norm_le
  exact BerwaldMoments.bounded_concave_integrable_signed hZ
    (rootVolume_fiber_concave hdim hK) (fun y hy => hB _ ⟨K y, hR y hy, rfl⟩)

theorem finite_average_body {ι : Type*} [Finite ι]
    (hdim : finrank ℝ E ≠ 0) (hZ : IsCompact Z) (hvol : 0 < volume.real Z)
    (hK : FiberConcave Z K) {R : ℝ} (hR : ∀ y ∈ Z, K y ∈ boundedBodies R)
    (F : ι → MinkowskiFunctional E) :
    ∃ A ∈ boundedBodies R,
      (∀ i, F i A = ⨍ y in Z, F i (K y)) ∧
      (⨍ y in Z, rootVolume (K y)) ≤ rootVolume A := by
  let := Fintype.ofFinite ι
  have hF (i : ι) := functional_fiber_integrable hZ hK hR (F i)
  have hFi : IntegrableOn (fun y => fun i => F i (K y)) Z := Integrable.of_eval hF
  have hroot := rootVolume_fiber_integrable hdim hZ hK hR
  have hs := finiteObservation_image_convex hdim F R
  have hsc := ((bodyHypograph_compact R).image (continuous_finiteObservation F)).isClosed
  have hvol0 : volume Z ≠ 0 := by
    intro hz
    simp only [measureReal_def, hz, ENNReal.toReal_zero, lt_self_iff_false] at hvol
  have hp := hs.set_average_mem hsc hvol0 hZ.measure_ne_top
    (show ∀ᵐ y ∂volume.restrict Z,
      (fun i => F i (K y), rootVolume (K y)) ∈ finiteObservation F '' bodyHypograph R from by
      filter_upwards [ae_restrict_mem hZ.measurableSet] with y hy
      exact ⟨(K y, rootVolume (K y)), ⟨hR y hy, rootVolume_nonnegative _, le_rfl⟩, rfl⟩)
    (hFi.prodMk hroot)
  rw [average_pair hFi hroot] at hp
  obtain ⟨⟨A, z⟩, ⟨hA, hz0, hzA⟩, hobs⟩ := hp
  have hz : z = ⨍ y in Z, rootVolume (K y) := congrArg Prod.snd hobs
  refine ⟨A, hA, ?_, hz ▸ hzA⟩
  intro i
  have hi := congrArg (fun p : (ι → ℝ) × ℝ => p.1 i) hobs
  simpa only [finiteObservation, setAverage_eq, Pi.smul_apply, smul_eq_mul,
    eval_integral hF i] using hi

/-- Existence of a single actual Minkowski average, with the Brunn--Minkowski
lower bound and all continuous monotone Minkowski functionals preserved. -/
theorem exists_average_body (hdim : finrank ℝ E ≠ 0)
    (hZ : IsCompact Z) (hvol : 0 < volume.real Z) (hK : FiberConcave Z K)
    {R : ℝ} (hR : ∀ y ∈ Z, K y ∈ boundedBodies R) :
    ∃ A ∈ boundedBodies R,
      (∀ φ : MinkowskiFunctional E, φ A = ⨍ y in Z, φ (K y)) ∧
      (⨍ y in Z, rootVolume (K y)) ≤ rootVolume A := by
  classical
  let q : ℝ := ⨍ y in Z, rootVolume (K y)
  let C : Set (ConvexBody E) := boundedBodies R ∩ {A | q ≤ rootVolume A}
  have hC : IsCompact C := (boundedBodies_compact R).inter_right
    (isClosed_le continuous_const continuous_rootVolume)
  let T : MinkowskiFunctional E → Set (ConvexBody E) :=
    fun φ => {A | φ A = ⨍ y in Z, φ (K y)}
  have hT (φ : MinkowskiFunctional E) : IsClosed (T φ) :=
    isClosed_eq φ.continuous_toFun continuous_const
  have hfinite (s : Finset (MinkowskiFunctional E)) : (C ∩ ⋂ φ ∈ s, T φ).Nonempty := by
    obtain ⟨A, hA, heq, hq⟩ := finite_average_body hdim hZ hvol hK hR
      (fun φ : s => φ.val)
    refine ⟨A, ⟨hA, hq⟩, ?_⟩
    simp only [mem_iInter]
    intro φ hφ
    exact heq ⟨φ, hφ⟩
  obtain ⟨A, hA, hAT⟩ := hC.inter_iInter_nonempty T hT hfinite
  exact ⟨A, hA.1, fun φ => mem_iInter.mp hAT φ, hA.2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem average_body_unique {A B : ConvexBody E}
    (hA : ∀ φ : MinkowskiFunctional E, φ A = ⨍ y in Z, φ (K y))
    (hB : ∀ φ : MinkowskiFunctional E, φ B = ⨍ y in Z, φ (K y)) : A = B :=
  MinkowskiFunctional.separating (fun φ => (hA φ).trans (hB φ).symm)

end Fibers

end VolumePolynomials.MinkowskiAverages

end
end MinkowskiAverages

@[expose] public section ConvexFibers

noncomputable section

/-!
# Fibers of compact convex sets and their planar average

The fibers are literal sections of a compact convex subset of a product.
Only nonempty fibers over the actual projection enter the averaging measure.
-/

open Set Metric MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.MinkowskiAverages

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

open ConvexFibers

theorem uniformAverage_eq_setAverage (Z : Set U) (f : U → ℝ) :
    uniformAverage Z f = ⨍ y in Z, f y := by
  rw [uniformAverage, setAverage_eq, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem rootVolume_sq_of_finrank_two (hdim : finrank ℝ E = 2) (K : ConvexBody E) :
    rootVolume K ^ 2 = volume.real (K : Set E) := by
  have hn : finrank ℝ E ≠ 0 := by omega
  have h := Real.rpow_inv_natCast_pow (x := volume.real (K : Set E)) measureReal_nonneg hn
  simpa only [rootVolume, hdim] using h

/-- The geometric averaging estimate for an arbitrary compact convex
total set, with an actual Minkowski average. It preserves support values,
widths, and every other continuous monotone Minkowski functional. -/
theorem planar_average_area (hdim : finrank ℝ E = 2) (hbase : 0 < finrank ℝ U)
    (C : ConvexBody (E × U)) (hvol : 0 < volume.real (projection C)) :
    ∃ A : ConvexBody E,
      (∀ φ : MinkowskiFunctional E,
        φ A = uniformAverage (projection C) (fun y => φ (fiberBody C y))) ∧
      (berwaldConstant (finrank ℝ U))⁻¹ *
          uniformAverage (projection C) (fun y => volume.real (fiberBody C y : Set E)) ≤
        volume.real (A : Set E) := by
  obtain ⟨R, hR⟩ := fibers_uniformly_bounded C
  have hn : finrank ℝ E ≠ 0 := by omega
  have hZ := projection_compact C
  have hK := fiberBody_concave C
  obtain ⟨A, hA, hφ, hroot⟩ := exists_average_body hn hZ hvol hK hR
  refine ⟨A, ?_, ?_⟩
  · intro φ
    rw [uniformAverage_eq_setAverage]
    exact hφ φ
  · let f : U → ℝ := fun y => rootVolume (fiberBody C y)
    have hf : ConcaveOn ℝ (projection C) f := rootVolume_fiber_concave hn hK
    have hfn : ∀ y ∈ projection C, 0 ≤ f y := fun y _ => rootVolume_nonnegative _
    have hfb : BddAbove (f '' projection C) := by
      apply (((boundedBodies_compact (E := E) R).image continuous_rootVolume).bddAbove).mono
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨fiberBody C y, hR y hy, rfl⟩
    have hB := sharp_berwald_second_moment hbase hZ hvol hf hfn hfb
    have hmean0 : 0 ≤ uniformAverage (projection C) f := by
      unfold uniformAverage
      apply div_nonneg _ hvol.le
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem hZ.measurableSet] with y hy
      exact hfn y hy
    have hmean : uniformAverage (projection C) f ≤ rootVolume A := by
      rw [uniformAverage_eq_setAverage]
      exact hroot
    have hmean2 : uniformAverage (projection C) f ^ 2 ≤ volume.real (A : Set E) := by
      rw [← rootVolume_sq_of_finrank_two hdim A]
      nlinarith [rootVolume_nonnegative A]
    have hsecond : uniformAverage (projection C) (fun y => f y ^ 2) =
        uniformAverage (projection C) (fun y => volume.real (fiberBody C y : Set E)) := by
      congr 1
      funext y
      exact rootVolume_sq_of_finrank_two hdim _
    have hc : 0 < berwaldConstant (finrank ℝ U) := by
      unfold berwaldConstant
      positivity
    rw [hsecond] at hB
    have hfinal := hB.trans (mul_le_mul_of_nonneg_left hmean2 hc.le)
    have hh := mul_le_mul_of_nonneg_left hfinal (inv_pos.mpr hc).le
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh

end VolumePolynomials.MinkowskiAverages

end
end ConvexFibers

@[expose] public section TripleMinkowskiFunctional

/-! # Actual mixed volume as a monotone Minkowski functional -/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Mixed volume as a Minkowski functional of its first argument. -/
def mixedVolumeFunctional {n : ℕ} (K : Fin n → ConvexBody E)
    (hdim : finrank ℝ E = n + 1) : MinkowskiFunctional E where
  toFun A := mixedVolume μ (Fin.cons A K)
  continuous_toFun := by
    apply (continuous_mixedVolume μ (n + 1)).comp
    apply continuous_pi
    intro i
    refine Fin.cases continuous_id (fun _ => continuous_const) i
  monotone h := by
    let : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
    exact mixedVolume_mono_first_all μ K hdim _ _ h
  map_add A B := by
    simpa only [Fin.update_cons_zero] using mixedVolume_add μ (Fin.cons A K) 0 A B
  map_nonneg_smul r hr A := by
    simpa only [Fin.update_cons_zero] using mixedVolume_smul μ (Fin.cons A K) 0 A hr

namespace PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner

theorem triple_add_first (A D B C : ConvexBody Plane) :
    triple (A + D) B C = triple A B C + triple D B C := by
  simp only [triple, mapBody_add, mixed3_add_first]

theorem triple_smul_first (A B C : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) :
    triple (r • A) B C = r * triple A B C := by
  simp only [triple, mapBody_smul, mixed3_smul_first _ _ _ hr]

theorem triple_mono_first {A D : ConvexBody Plane} (B C : ConvexBody Plane)
    (hAD : A ≤ D) : triple A B C ≤ triple D B C := by
  exact mixedVolume_mono_first_all volume ![mapBody embedYZ B, mapBody embedXZ C]
    space_finrank (mapBody embedXY A) (mapBody embedXY D) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hAD hx, rfl⟩)

theorem continuous_triple_first (B C : ConvexBody Plane) :
    Continuous (fun A : ConvexBody Plane => triple A B C) := by
  apply (continuous_mixedVolume volume 3).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_mapBody embedXY
  · exact continuous_const
  · exact continuous_const

/-- This is the functional integrated in the fiber-volume formula. Its value is the
ordinary squarefree cubic coefficient for the three coordinate-plane bodies. -/
def tripleFunctional (B C : ConvexBody Plane) : MinkowskiFunctional Plane where
  toFun A := 6 * triple A B C
  continuous_toFun := continuous_const.mul (continuous_triple_first B C)
  monotone h := mul_le_mul_of_nonneg_left (triple_mono_first B C h) (by norm_num)
  map_add A D := by rw [triple_add_first]; ring
  map_nonneg_smul r hr A := by rw [triple_smul_first _ _ _ hr]; ring

@[simp] theorem tripleFunctional_apply (B C A : ConvexBody Plane) :
    tripleFunctional B C A = 6 * triple A B C := rfl

end PlanarInteraction
end VolumePolynomials

end
end TripleMinkowskiFunctional

end Papers.HeineShephard
