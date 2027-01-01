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
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.PolynomialCoordinates
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

namespace Papers.HeineShephard

@[expose] public section MinkowskiFunctional
noncomputable section

/-!
# Continuous monotone Minkowski functionals

Support values and directional widths are examples. The construction of
Minkowski averages will preserve all such functionals simultaneously.
-/

open Set Metric MeasureTheory
open scoped Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Blaschke compactness for bodies in a fixed compact set, with no
requirement that the individual bodies contain the origin. -/
theorem isCompact_bodies_subset_compact {C : Set E} (hC : IsCompact C) :
    IsCompact {K : ConvexBody E | (K : Set E) ⊆ C} := by
  have hr : IsClosed (Set.range (bodyToNonemptyCompacts (E := E))) := by
    rw [range_bodyToNonemptyCompacts]
    exact isClosed_compacts_convex
  have hbase := TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact hC
  have hc : IsCompact {K : TopologicalSpace.NonemptyCompacts E |
      (K : Set E) ⊆ C ∧ Convex ℝ (K : Set E)} :=
    hbase.inter_right isClosed_compacts_convex
  have h := isometry_bodyToNonemptyCompacts.isUniformInducing.isInducing.isCompact_preimage hr hc
  convert h using 1
  ext K
  simp only [mem_ofPred_eq, mem_preimage, coe_bodyToNonemptyCompacts]
  exact ⟨fun hK => ⟨hK, K.convex⟩, fun hK => hK.1⟩

namespace BodySupport

theorem continuous_support (f : E →L[ℝ] ℝ) :
    Continuous (fun K : ConvexBody E => support K f) := by
  apply LipschitzWith.continuous (K := ‖f‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro K L
  have hKL := support_le_add_norm_mul_dist K L f
  have hLK := support_le_add_norm_mul_dist L K f
  rw [dist_comm L K] at hLK
  rw [Real.dist_eq, coe_nnNorm, abs_le]
  constructor <;> linarith

theorem support_add (K L : ConvexBody E) (f : E →L[ℝ] ℝ) :
    support (K + L) f = support K f + support L f := by
  apply le_antisymm
  · apply support_le
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact add_le_add (le_support K f hx) (le_support L f hy)
  · obtain ⟨x, hx, hfx⟩ := exists_support K f
    obtain ⟨y, hy, hfy⟩ := exists_support L f
    simpa only [map_add, hfx, hfy] using
      le_support (K + L) f (Set.add_mem_add hx hy)

theorem support_smul (K : ConvexBody E) (f : E →L[ℝ] ℝ)
    {r : ℝ} (hr : 0 ≤ r) : support (r • K) f = r * support K f := by
  apply le_antisymm
  · apply support_le
    rintro _ ⟨x, hx, rfl⟩
    simp only [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_support K f hx) hr
  · obtain ⟨x, hx, hfx⟩ := exists_support K f
    simpa only [map_smul, smul_eq_mul, hfx] using
      le_support (r • K) f (smul_mem_smul_set hx)

theorem support_mono {K L : ConvexBody E} (h : (K : Set E) ⊆ L)
    (f : E →L[ℝ] ℝ) : support K f ≤ support L f :=
  support_le K f (fun _ hx => le_support L f (h hx))

end BodySupport

/-- Continuous monotone functional on convex bodies additive
under Minkowski sums and positively homogeneous. -/
structure MinkowskiFunctional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Real value assigned to each convex body. -/
  toFun : ConvexBody E → ℝ
  continuous_toFun : Continuous toFun
  monotone : ∀ {K L : ConvexBody E}, (K : Set E) ⊆ L → toFun K ≤ toFun L
  map_add : ∀ K L, toFun (K + L) = toFun K + toFun L
  map_nonneg_smul : ∀ r : ℝ, 0 ≤ r → ∀ K, toFun (r • K) = r * toFun K

instance : CoeFun (MinkowskiFunctional E) (fun _ => ConvexBody E → ℝ) :=
  ⟨MinkowskiFunctional.toFun⟩

namespace MinkowskiFunctional

/-- Support value in a fixed dual direction as a Minkowski functional. -/
def support (f : E →L[ℝ] ℝ) : MinkowskiFunctional E where
  toFun K := BodySupport.support K f
  continuous_toFun := BodySupport.continuous_support f
  monotone h := BodySupport.support_mono h f
  map_add K L := BodySupport.support_add K L f
  map_nonneg_smul _ hr K := BodySupport.support_smul K f hr

/-- Pointwise sum of two Minkowski functionals. -/
def add (f g : MinkowskiFunctional E) : MinkowskiFunctional E where
  toFun K := f K + g K
  continuous_toFun := f.continuous_toFun.add g.continuous_toFun
  monotone h := add_le_add (f.monotone h) (g.monotone h)
  map_add K L := by rw [f.map_add, g.map_add]; ring
  map_nonneg_smul r hr K := by rw [f.map_nonneg_smul r hr, g.map_nonneg_smul r hr]; ring

/-- Sum of the support values in the two opposite directions. -/
def width (f : E →L[ℝ] ℝ) : MinkowskiFunctional E := add (support f) (support (-f))

theorem map_convex_combination (φ : MinkowskiFunctional E)
    (K L : ConvexBody E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    φ (a • K + b • L) = a * φ K + b * φ L := by
  rw [φ.map_add, φ.map_nonneg_smul a ha, φ.map_nonneg_smul b hb]

/-- Equality of all monotone Minkowski functionals implies equality of the
actual bodies, because support values are among the functionals. -/
theorem separating {K L : ConvexBody E} (h : ∀ φ : MinkowskiFunctional E, φ K = φ L) :
    K = L := by
  apply SetLike.coe_injective
  ext x
  change x ∈ K ↔ x ∈ L
  rw [BodySupport.mem_iff_le_support K, BodySupport.mem_iff_le_support L]
  have hs : ∀ f : E →L[ℝ] ℝ, BodySupport.support K f = BodySupport.support L f :=
    fun f => h (support f)
  simp only [hs]

end MinkowskiFunctional

/-- Concavity of a body-valued family means literal set containment. -/
theorem FiberConcave.functional_concave {U : Type*} [AddCommMonoid U] [Module ℝ U]
    {Z : Set U} {K : U → ConvexBody E} (hK : FiberConcave Z K)
    (φ : MinkowskiFunctional E) : ConcaveOn ℝ Z (fun y => φ (K y)) := by
  refine ⟨hK.1, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [smul_eq_mul, smul_eq_mul, ← φ.map_convex_combination _ _ ha hb]
  exact φ.monotone (hK.2 x hx y hy a b ha hb hab)

end VolumePolynomials

end
end MinkowskiFunctional

@[expose] public section PowerLayerCake

noncomputable section

/-! The real power layer-cake identity for arbitrary finite measures. -/

open Set MeasureTheory Filter

namespace VolumePolynomials.BerwaldMoments

section LayerCake

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- A real-valued power version of layer cake on a finite measure space. -/
theorem power_layer_cake {f : α → ℝ} (hf : AEMeasurable f μ)
    (hn : 0 ≤ᵐ[μ] f) (p : ℕ) :
    (∫ x, f x ^ (p + 1) ∂μ) =
      (p + 1 : ℝ) * ∫ t in Ioi 0, t ^ p * μ.real {x | t ≤ f x} := by
  have hg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact pow_nonneg ht.le p
  have h := lintegral_comp_eq_lintegral_meas_le_mul (g := fun t : ℝ => t ^ p) μ hn hf
    (fun t _ => (continuous_id.pow p).intervalIntegrable 0 t) hg
  have hint (x : α) : (∫ t in 0..f x, t ^ p) =
      f x ^ (p + 1) / (p + 1 : ℝ) := by
    rw [integral_pow]
    simp
  simp only [hint] at h
  have htail : Measurable (fun t : ℝ => μ {x | t ≤ f x}) :=
    Antitone.measurable (fun _ _ hst => measure_mono (fun _ hx => hst.trans hx))
  have hrhs : AEStronglyMeasurable
      (fun t : ℝ => t ^ p * μ.real {x | t ≤ f x}) (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const p).mul htail.ennreal_toReal).aestronglyMeasurable
  have hrhsn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t ^ p * μ.real {x | t ≤ f x}) := by
    filter_upwards [hg] with t ht
    exact mul_nonneg ht measureReal_nonneg
  have hlhsn : 0 ≤ᵐ[μ] (fun x => f x ^ (p + 1) / (p + 1 : ℝ)) := by
    filter_upwards [hn] with x hx
    exact div_nonneg (pow_nonneg hx _) (by positivity)
  have hlin : (∫ t in Ioi 0, t ^ p * μ.real {x | t ≤ f x}) =
      ENNReal.toReal (∫⁻ t in Ioi 0, μ {x | t ≤ f x} * ENNReal.ofReal (t ^ p)) := by
    rw [integral_eq_lintegral_of_nonneg_ae hrhsn hrhs]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hg] with t ht
    rw [ENNReal.ofReal_mul ht, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  have hreal : (∫ x, f x ^ (p + 1) / (p + 1 : ℝ) ∂μ) =
      ∫ t in Ioi 0, t ^ p * μ.real {x | t ≤ f x} := by
    rw [integral_eq_lintegral_of_nonneg_ae hlhsn
      ((hf.pow_const (p + 1)).div_const _).aestronglyMeasurable, h, hlin]
  rw [integral_div] at hreal
  have hp : (p + 1 : ℝ) ≠ 0 := by positivity
  exact (div_eq_iff hp).mp hreal |>.trans (mul_comm _ _)

end LayerCake

end VolumePolynomials.BerwaldMoments

end
end PowerLayerCake

@[expose] public section BerwaldComparison
noncomputable section

/-!
# The one-crossing comparison in the sharp second-moment inequality

This file proves the scalar comparison used in the level-set proof of
Berwald's inequality. The geometric superlevel-set concavity and layer-cake
identifications must be proved separately before applying these lemmas to
fibers of convex bodies.
-/

open Set MeasureTheory Filter

namespace VolumePolynomials.BerwaldComparison

/-- If a function can change sign only from positive to negative, a crossing
point makes its product with the centered coordinate nonpositive everywhere. -/
theorem exists_crossing_point {a : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ)
    (hcross : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, x < y → g x < 0 → g y ≤ 0) :
    ∃ τ ∈ Icc 0 a, ∀ t ∈ Icc 0 a, (t - τ) * g t ≤ 0 := by
  classical
  let S : Set ℝ := {t | t ∈ Icc 0 a ∧ 0 < g t}
  by_cases hS : S.Nonempty
  · have hbounded : BddAbove S := ⟨a, fun t ht => ht.1.2⟩
    have hτa : sSup S ≤ a := csSup_le hS (fun t ht => ht.1.2)
    obtain ⟨t₀, ht₀⟩ := hS
    have hτ0 : 0 ≤ sSup S := ht₀.1.1.trans (le_csSup hbounded ht₀)
    refine ⟨sSup S, ⟨hτ0, hτa⟩, ?_⟩
    intro t ht
    rcases lt_trichotomy t (sSup S) with hlt | heq | hgt
    · have hgt0 : 0 ≤ g t := by
        by_contra h
        obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ hlt
        exact (not_lt_of_ge (hcross t ht u hu.1 htu (lt_of_not_ge h))) hu.2
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hgt0
    · simp only [heq, sub_self, zero_mul, le_refl]
    · have hgt0 : g t ≤ 0 := by
        by_contra h
        have hm : t ∈ S := ⟨ht, lt_of_not_ge h⟩
        exact (not_le_of_gt hgt) (le_csSup hbounded hm)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) hgt0
  · refine ⟨0, ⟨le_rfl, ha⟩, ?_⟩
    intro t ht
    have hg : g t ≤ 0 := by
      by_contra h
      exact hS ⟨t, ht, lt_of_not_ge h⟩
    simpa only [sub_zero] using mul_nonpos_of_nonneg_of_nonpos ht.1 hg

theorem first_moment_nonpos {a : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc 0 a))
    (hxg : IntegrableOn (fun t => t * g t) (Icc 0 a))
    (hzero : (∫ t in Icc 0 a, g t) = 0)
    (hcross : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, x < y → g x < 0 → g y ≤ 0) :
    (∫ t in Icc 0 a, t * g t) ≤ 0 := by
  obtain ⟨τ, _, hτ⟩ := exists_crossing_point ha g hcross
  have hnonpos : (∫ t in Icc 0 a, (t - τ) * g t) ≤ 0 :=
    integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hτ t ht)
  have heq : (∫ t in Icc 0 a, (t - τ) * g t) = ∫ t in Icc 0 a, t * g t := by
    calc
      (∫ t in Icc 0 a, (t - τ) * g t) =
          ∫ t in Icc 0 a, t * g t - τ * g t := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun t => by ring)
      _ = (∫ t in Icc 0 a, t * g t) - τ * ∫ t in Icc 0 a, g t := by
        rw [integral_sub hxg (hg.const_mul τ), integral_const_mul]
      _ = ∫ t in Icc 0 a, t * g t := by rw [hzero, mul_zero, sub_zero]
  rwa [heq] at hnonpos

/-- Equal masses and one crossing imply the required comparison of first
moments of the survival functions. -/
theorem first_moment_le {a : ℝ} (ha : 0 ≤ a) (v w : ℝ → ℝ)
    (hv : IntegrableOn v (Icc 0 a)) (hw : IntegrableOn w (Icc 0 a))
    (hxv : IntegrableOn (fun t => t * v t) (Icc 0 a))
    (hxw : IntegrableOn (fun t => t * w t) (Icc 0 a))
    (hmass : (∫ t in Icc 0 a, v t) = ∫ t in Icc 0 a, w t)
    (hcross : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, x < y → v x < w x → v y ≤ w y) :
    (∫ t in Icc 0 a, t * v t) ≤ ∫ t in Icc 0 a, t * w t := by
  have hg : IntegrableOn (fun t => v t - w t) (Icc 0 a) := hv.sub hw
  have hxg : IntegrableOn (fun t => t * (v t - w t)) (Icc 0 a) := by
    convert hxv.sub hxw using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have hzero : (∫ t in Icc 0 a, v t - w t) = 0 := by
    rw [integral_sub hv hw, hmass, sub_self]
  have hn := first_moment_nonpos ha (fun t => v t - w t) hg hxg hzero
    (fun x hx y hy hxy h => sub_nonpos.mpr (hcross x hx y hy hxy (sub_neg.mp h)))
  have heq : (∫ t in Icc 0 a, t * (v t - w t)) =
      (∫ t in Icc 0 a, t * v t) - ∫ t in Icc 0 a, t * w t := by
    simp_rw [mul_sub]
    exact integral_sub hxv hxw
  rw [heq] at hn
  exact sub_nonpos.mp hn

/-- The reference survival function has exactly the mass required in the
Berwald comparison. -/
theorem reference_integral (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Icc 0 a, (1 - t / a) ^ k) = a / (k + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le]
  have h := intervalIntegral.integral_comp_sub_div (fun u : ℝ => u ^ k) ha.ne' 1
    (a := (0 : ℝ)) (b := a)
  rw [div_self ha.ne', sub_self, zero_div, sub_zero,
    integral_pow] at h
  simpa only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    smul_eq_mul, mul_one_div] using h

/-- The first moment of the reference survival function gives the sharp
constant `2*(k+1)/(k+2)` after layer-cake integration. -/
theorem reference_first_moment (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Icc 0 a, t * (1 - t / a) ^ k) =
      a ^ 2 / ((k + 1) * (k + 2)) := by
  have hidentity (t : ℝ) : t * (1 - t / a) ^ k =
      a * ((1 - t / a) ^ k - (1 - t / a) ^ (k + 1)) := by
    rw [pow_succ]
    field_simp
    ring
  have hk : IntegrableOn (fun t : ℝ => (1 - t / a) ^ k) (Icc 0 a) :=
    ((continuous_const.sub (continuous_id.div_const a)).pow k).integrableOn_Icc
  have hk1 : IntegrableOn (fun t : ℝ => (1 - t / a) ^ (k + 1)) (Icc 0 a) :=
    ((continuous_const.sub (continuous_id.div_const a)).pow (k + 1)).integrableOn_Icc
  simp_rw [hidentity]
  rw [integral_const_mul, integral_sub hk hk1,
    reference_integral k ha, reference_integral (k + 1) ha]
  push_cast
  field_simp
  ring

/-- A concave graph starting at height one can cross an affine graph
starting at the same point only once, from above to below. -/
theorem concave_below_line_persists {M a : ℝ} {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ (Ico 0 M) u) (hM : 0 < M) (hu0 : u 0 = 1)
    {x y : ℝ} (hx : x ∈ Ico 0 M) (hy : y ∈ Ico 0 M)
    (hxy : x < y) (hux : u x < 1 - x / a) : u y < 1 - y / a := by
  have hxpos : 0 < x := by
    by_contra h
    have hx0 : x = 0 := le_antisymm (le_of_not_gt h) hx.1
    simp only [hx0, hu0, zero_div, sub_zero, lt_self_iff_false] at hux
  have hypos : 0 < y := hxpos.trans hxy
  have hweight : 0 ≤ 1 - x / y :=
    sub_nonneg.mpr ((div_le_one hypos).mpr hxy.le)
  have hpoint : (1 - x / y) * 0 + (x / y) * y = x := by
    rw [mul_zero, zero_add, div_mul_cancel₀ x hypos.ne']
  have hconc : 1 - x / y + x / y * u y ≤ u x := by
    simpa only [smul_eq_mul, hu0, mul_one, hpoint] using
      hu.2 (show (0 : ℝ) ∈ Ico 0 M from ⟨le_rfl, hM⟩) hy
        hweight (div_nonneg hx.1 hypos.le) (by ring : (1 - x / y) + x / y = 1)
  have hscaled := mul_le_mul_of_nonneg_left hconc hypos.le
  have hidentity : y * (1 - x / y + x / y * u y) = y - x + x * u y := by
    field_simp [hypos.ne']
  rw [hidentity] at hscaled
  have hsmall := mul_lt_mul_of_pos_left hux hypos
  have hprod : x * u y < x * (1 - y / a) := by
    calc
      x * u y ≤ y * u x - y + x := by linarith
      _ < y * (1 - x / a) - y + x := by linarith
      _ = x * (1 - y / a) := by ring
  by_contra h
  exact (not_le_of_gt hprod)
    (mul_le_mul_of_nonneg_left (le_of_not_gt h) hxpos.le)

/-- The dimension-root concavity of a survival function implies the exact
one-crossing condition for the polynomial reference survival function. -/
theorem root_concavity_one_crossing {k : ℕ} (hk : 0 < k)
    {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (u v : ℝ → ℝ) (hu : ConcaveOn ℝ (Ico 0 M) u) (hu0 : u 0 = 1)
    (hunonneg : ∀ t ∈ Ico 0 M, 0 ≤ u t)
    (hv : ∀ t ∈ Ico 0 M, v t = (u t) ^ k)
    (hvzero : ∀ t, M ≤ t → v t = 0) :
    ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, x < y →
      v x < (1 - x / a) ^ k → v y ≤ (1 - y / a) ^ k := by
  intro x hx y hy hxy hsmall
  have hbase (t : ℝ) (ht : t ∈ Icc 0 a) : 0 ≤ 1 - t / a :=
    sub_nonneg.mpr ((div_le_one ha).mpr ht.2)
  by_cases hyM : M ≤ y
  · rw [hvzero y hyM]
    exact pow_nonneg (hbase y hy) k
  · have hy' : y ∈ Ico 0 M := ⟨hy.1, lt_of_not_ge hyM⟩
    have hx' : x ∈ Ico 0 M := ⟨hx.1, hxy.trans hy'.2⟩
    rw [hv x hx'] at hsmall
    have hxroot : u x < 1 - x / a :=
      (pow_lt_pow_iff_left₀ (hunonneg x hx') (hbase x hx) hk.ne').mp hsmall
    have hyroot := concave_below_line_persists hu hM hu0 hx' hy' hxy hxroot
    rw [hv y hy']
    exact pow_le_pow_left₀ (hunonneg y hy') hyroot.le k

/-- Concavity and nonnegativity force the chord joining `(0,1)` to the
limiting endpoint `(M,0)` to lie below the graph. No endpoint continuity
at `M` is required. -/
theorem concave_reference_lower_bound {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ}
    (hu : ConcaveOn ℝ (Ico 0 M) u) (hu0 : u 0 = 1)
    (hn : ∀ t ∈ Ico 0 M, 0 ≤ u t) {t : ℝ} (ht : t ∈ Ico 0 M) :
    1 - t / M ≤ u t := by
  have hclosed : IsClosed {b : ℝ | b - t ≤ b * u t} :=
    isClosed_le (continuous_id.sub continuous_const)
      (continuous_id.mul continuous_const)
  have hsubset : Ioo t M ⊆ {b : ℝ | b - t ≤ b * u t} := by
    intro b hb
    have hb0 : 0 < b := ht.1.trans_lt hb.1
    have hwt : 0 ≤ 1 - t / b :=
      sub_nonneg.mpr ((div_le_one hb0).mpr hb.1.le)
    have hpoint : (1 - t / b) * 0 + (t / b) * b = t := by
      rw [mul_zero, zero_add, div_mul_cancel₀ t hb0.ne']
    have hc := hu.2 (show (0 : ℝ) ∈ Ico 0 M from ⟨le_rfl, hM⟩)
      (show b ∈ Ico 0 M from ⟨hb0.le, hb.2⟩) hwt
      (div_nonneg ht.1 hb0.le) (by ring : 1 - t / b + t / b = 1)
    simp only [smul_eq_mul, hu0, mul_one, hpoint] at hc
    have hterm : 0 ≤ t / b * u b :=
      mul_nonneg (div_nonneg ht.1 hb0.le) (hn b ⟨hb0.le, hb.2⟩)
    have hlow : 1 - t / b ≤ u t := by linarith
    have hh := mul_le_mul_of_nonneg_left hlow hb0.le
    have hid : b * (1 - t / b) = b - t := by
      field_simp [hb0.ne']
    change b - t ≤ b * u t
    simpa only [hid] using hh
  have hMc : M ∈ closure (Ioo t M) := by
    rw [closure_Ioo ht.2.ne]
    exact ⟨ht.2.le, le_rfl⟩
  have hlim : M - t ≤ M * u t := closure_minimal hsubset hclosed hMc
  have hid : 1 - t / M = (M - t) / M := by field_simp
  rw [hid]
  exact (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hlim)

/-- The complete scalar comparison, with no assumed upper bound on the
support in terms of its first moment. That bound is a conclusion of
concavity, and fixes the comparison interval. -/
theorem sharp_moment_bound {k : ℕ} (hk : 0 < k) {M : ℝ} (hM : 0 < M)
    (u v : ℝ → ℝ) (hu : ConcaveOn ℝ (Ico 0 M) u) (hu0 : u 0 = 1)
    (hun : ∀ t ∈ Ico 0 M, 0 ≤ u t)
    (hvp : ∀ t ∈ Ico 0 M, v t = u t ^ k)
    (hvz : ∀ t, M ≤ t → v t = 0)
    (hvint : ∀ a : ℝ, 0 ≤ a → IntegrableOn v (Icc 0 a))
    (hxvint : ∀ a : ℝ, 0 ≤ a → IntegrableOn (fun t => t * v t) (Icc 0 a)) :
    2 * (∫ t in Icc 0 M, t * v t) ≤
      (2 * (k + 1 : ℝ) / (k + 2 : ℝ)) * (∫ t in Icc 0 M, v t) ^ 2 := by
  let m : ℝ := ∫ t in Icc 0 M, v t
  have hk1 : 0 < (k + 1 : ℝ) := by positivity
  have hmasslow : M / (k + 1 : ℝ) ≤ m := by
    rw [← reference_integral k hM]
    apply integral_mono_ae
      (((continuous_const.sub (continuous_id.div_const M)).pow k).integrableOn_Icc)
      (hvint M hM.le)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change (1 - t / M) ^ k ≤ v t
    by_cases hlt : t < M
    · rw [hvp t ⟨ht.1, hlt⟩]
      exact pow_le_pow_left₀
        (sub_nonneg.mpr ((div_le_one hM).mpr ht.2))
        (concave_reference_lower_bound hM hu hu0 hun ⟨ht.1, hlt⟩) k
    · have heq : t = M := le_antisymm ht.2 (le_of_not_gt hlt)
      subst t
      simp only [hvz M le_rfl, div_self hM.ne', sub_self, zero_pow hk.ne', le_refl]
  have hm : 0 < m := (div_pos hM hk1).trans_le hmasslow
  let a : ℝ := (k + 1 : ℝ) * m
  have ha : 0 < a := mul_pos hk1 hm
  have hMa : M ≤ a := by
    exact (div_le_iff₀ hk1).mp hmasslow |>.trans_eq (mul_comm _ _)
  have hvmass : (∫ t in Icc 0 a, v t) = m := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Icc
      (Icc_subset_Icc_right hMa)
    exact Eventually.of_forall fun t ht => by
      have hMt : M < t := by
        have ht0 := ht.1.1
        by_contra h
        exact ht.2 ⟨ht0, le_of_not_gt h⟩
      exact hvz t hMt.le
  have hxveq : (∫ t in Icc 0 a, t * v t) = ∫ t in Icc 0 M, t * v t := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Icc
      (Icc_subset_Icc_right hMa)
    exact Eventually.of_forall fun t ht => by
      have hMt : M < t := by
        have ht0 := ht.1.1
        by_contra h
        exact ht.2 ⟨ht0, le_of_not_gt h⟩
      rw [hvz t hMt.le, mul_zero]
  have hrefint : IntegrableOn (fun t : ℝ => (1 - t / a) ^ k) (Icc 0 a) :=
    ((continuous_const.sub (continuous_id.div_const a)).pow k).integrableOn_Icc
  have hrefxint : IntegrableOn (fun t : ℝ => t * (1 - t / a) ^ k) (Icc 0 a) :=
    (continuous_id.mul ((continuous_const.sub (continuous_id.div_const a)).pow k)).integrableOn_Icc
  have hmass : (∫ t in Icc 0 a, v t) = ∫ t in Icc 0 a, (1 - t / a) ^ k := by
    rw [hvmass, reference_integral k ha]
    dsimp only [a]
    field_simp
  have hcmp := first_moment_le ha.le v (fun t => (1 - t / a) ^ k)
    (hvint a ha.le) hrefint (hxvint a ha.le) hrefxint hmass
    (root_concavity_one_crossing hk hM ha u v hu hu0 hun hvp hvz)
  rw [hxveq, reference_first_moment k ha] at hcmp
  have htwice := mul_le_mul_of_nonneg_left hcmp (by norm_num : (0 : ℝ) ≤ 2)
  have hconstant : 2 * (a ^ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ))) =
      (2 * (k + 1 : ℝ) / (k + 2 : ℝ)) * m ^ 2 := by
    dsimp only [a]
    field_simp
  simpa only [hconstant, m] using htwice

end VolumePolynomials.BerwaldComparison

end
end BerwaldComparison

@[expose] public section BerwaldLevelSets
noncomputable section

/-!
# Actual superlevel sets of concave functions

Brunn--Minkowski gives concavity of the normalized dimension root of their
volumes. Superlevel sets need not be closed: convexity supplies their null
measurability, and compact containment supplies finiteness.
-/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.BerwaldLevelSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Points of Z where f is at least t. -/
def superlevel (Z : Set E) (f : E → ℝ) (t : ℝ) : Set E := {x | x ∈ Z ∧ t ≤ f x}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] in
theorem superlevel_subset (Z : Set E) (f : E → ℝ) (t : ℝ) : superlevel Z f t ⊆ Z :=
  fun _ h => h.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem superlevel_convex {Z : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ Z f) (t : ℝ) :
    Convex ℝ (superlevel Z f t) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, ?_⟩
  have h := hf.2 hx.1 hy.1 ha hb hab
  change a * f x + b * f y ≤ f (a • x + b • y) at h
  have hleft := mul_le_mul_of_nonneg_left hx.2 ha
  have hright := mul_le_mul_of_nonneg_left hy.2 hb
  have ht : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem superlevel_minkowski_subset {Z : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ Z f)
    (s t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • superlevel Z f s + b • superlevel Z f t ⊆ superlevel Z f (a * s + b * t) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans (hf.2 hx.1 hy.1 ha hb hab)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] in
theorem superlevel_zero {Z : Set E} {f : E → ℝ} (hf : ∀ x ∈ Z, 0 ≤ f x) :
    superlevel Z f 0 = Z := by
  ext x
  exact ⟨fun h => h.1, fun hx => ⟨hx, hf x hx⟩⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] in
theorem superlevel_nonempty_of_lt_sup {Z : Set E} {f : E → ℝ}
    (hZ : Z.Nonempty) {t : ℝ} (ht : t < sSup (f '' Z)) :
    (superlevel Z f t).Nonempty := by
  obtain ⟨v, ⟨x, hx, rfl⟩, htx⟩ := exists_lt_of_lt_csSup (hZ.image f) ht
  exact ⟨x, hx, htx.le⟩

/-- Dimension root of the superlevel volume normalized by the corresponding root for Z. -/
def rootTail (Z : Set E) (f : E → ℝ) (t : ℝ) : ℝ :=
  volume.real (superlevel Z f t) ^ ((finrank ℝ E : ℝ)⁻¹) /
    volume.real Z ^ ((finrank ℝ E : ℝ)⁻¹)

theorem rootTail_nonnegative (Z : Set E) (f : E → ℝ) (t : ℝ) :
    0 ≤ rootTail Z f t := by
  exact div_nonneg (Real.rpow_nonneg (measureReal_nonneg) _)
    (Real.rpow_nonneg measureReal_nonneg _)

theorem rootTail_zero {Z : Set E} {f : E → ℝ}
    (hvol : 0 < volume.real Z) (hf : ∀ x ∈ Z, 0 ≤ f x) : rootTail Z f 0 = 1 := by
  unfold rootTail
  rw [superlevel_zero hf, div_self (Real.rpow_pos_of_pos hvol _).ne']

theorem rootTail_pow {Z : Set E} {f : E → ℝ} (hdim : finrank ℝ E ≠ 0) (t : ℝ) :
    rootTail Z f t ^ finrank ℝ E = volume.real (superlevel Z f t) / volume.real Z := by
  unfold rootTail
  rw [div_pow, Real.rpow_inv_natCast_pow measureReal_nonneg hdim,
    Real.rpow_inv_natCast_pow measureReal_nonneg hdim]

/-- The geometric concavity input to the scalar Berwald comparison. -/
theorem rootTail_concave {Z : Set E} {f : E → ℝ}
    (hdim : finrank ℝ E ≠ 0) (hZ : IsCompact Z) (hne : Z.Nonempty)
    (hvol : 0 < volume.real Z) (hf : ConcaveOn ℝ Z f) :
    ConcaveOn ℝ (Iio (sSup (f '' Z))) (rootTail Z f) := by
  refine ⟨convex_Iio _, ?_⟩
  intro s hs t ht a b ha hb hab
  have hsne := superlevel_nonempty_of_lt_sup hne hs
  have htne := superlevel_nonempty_of_lt_sup hne ht
  have hsubset := superlevel_minkowski_subset hf s t ha hb hab
  have hbound : volume (a • superlevel Z f s + b • superlevel Z f t) ≠ ⊤ :=
    ne_top_of_le_ne_top hZ.measure_ne_top
      (measure_mono (hsubset.trans (superlevel_subset Z f _)))
  have hbm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim
    hsne htne ((superlevel_convex hf t).nullMeasurableSet volume) ha hb hbound
  have hmono := Real.rpow_le_rpow (measureReal_nonneg (μ := volume)
    (s := a • superlevel Z f s + b • superlevel Z f t))
    (measureReal_mono hsubset
      (ne_top_of_le_ne_top hZ.measure_ne_top (measure_mono (superlevel_subset Z f _))))
    (inv_nonneg.mpr (Nat.cast_nonneg (finrank ℝ E)))
  have hden : 0 < volume.real Z ^ ((finrank ℝ E : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos hvol _
  have h := div_le_div_of_nonneg_right (hbm.trans hmono) hden.le
  simpa only [rootTail, smul_eq_mul, add_div, mul_div_assoc] using h

theorem rootTail_concave_nonnegative {Z : Set E} {f : E → ℝ}
    (hdim : finrank ℝ E ≠ 0) (hZ : IsCompact Z) (hne : Z.Nonempty)
    (hvol : 0 < volume.real Z) (hf : ConcaveOn ℝ Z f) :
    ConcaveOn ℝ (Ico 0 (sSup (f '' Z))) (rootTail Z f) :=
  (rootTail_concave hdim hZ hne hvol hf).subset (fun _ h => h.2) (convex_Ico _ _)

end VolumePolynomials.BerwaldLevelSets

end
end BerwaldLevelSets

end Papers.HeineShephard
