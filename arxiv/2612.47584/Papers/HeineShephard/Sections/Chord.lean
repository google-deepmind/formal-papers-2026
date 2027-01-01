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

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.LinearCombination
public import Papers.HeineShephard.Reduction.ReferencePairs

namespace Papers.HeineShephard

/-! # Derivatives of compact convex graphs

Bounded variation gives an integrable derivative. The one-sided fundamental
theorem of calculus applies on the entire interval, even for vertical tangents. -/

@[expose] public section Curve
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

/-- A continuous convex endpoint of a horizontal section. No Lipschitz bound
is assumed at the supporting lines. -/
structure Curve (H : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < H
  convex : ConvexOn ℝ (Icc 0 H) f
  cont : ContinuousOn f (Icc 0 H)

variable {H a b : ℝ} {f : ℝ → ℝ}

theorem variation_of_mono (hab : a ≤ b) (hm : MonotoneOn f (Icc a b)) :
    BoundedVariationOn f (Icc a b) := by
  have h := hm.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at h
  rw [BoundedVariationOn,h]
  exact ENNReal.ofReal_ne_top

theorem Curve.variation (h : Curve H f) : BoundedVariationOn f (Icc 0 H) := by
  obtain ⟨m,hm,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.pos.le) h.cont
  have h₁ : MonotoneOn (-f) (Icc 0 m) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc 0 H := ⟨hx.1,hx.2.trans hm.2⟩
    have hle := h.convex.le_max_of_mem_segment hx' hm
      (show y ∈ segment ℝ x m by rw [segment_eq_Icc hx.2]; exact ⟨hxy,hy.2⟩)
    rw [max_eq_left (he hx')] at hle
    exact neg_le_neg hle
  have h₂ : MonotoneOn f (Icc m H) := by
    intro x hx y hy hxy
    have hy' : y ∈ Icc 0 H := ⟨hm.1.trans hy.1,hy.2⟩
    have hle := h.convex.le_max_of_mem_segment hm hy'
      (show x ∈ segment ℝ m y by rw [segment_eq_Icc hy.1]; exact ⟨hx.1,hxy⟩)
    rwa [max_eq_right (he hy')] at hle
  have h₃ : BoundedVariationOn f (Icc 0 m) := by
    simpa only [BoundedVariationOn,eVariationOn,Pi.neg_apply,edist_neg_neg] using
      variation_of_mono hm.1 h₁
  have hj := eVariationOn.Icc_add_Icc f hm.1 hm.2 (mem_univ m)
  simp only [univ_inter] at hj
  unfold BoundedVariationOn
  rw [← hj]
  exact ENNReal.add_ne_top.mpr ⟨h₃,variation_of_mono hm.2 h₂⟩

theorem Curve.variation' (h : Curve H f) : BoundedVariationOn f (uIcc 0 H) := by
  rw [uIcc_of_le h.pos.le]
  exact h.variation

theorem Curve.ae_mem (h : Curve H f) : ∀ᵐ x : ℝ, x ∈ Icc 0 H → DifferentiableAt ℝ f x := by
  simpa only [uIcc_of_le h.pos.le] using h.variation'.ae_differentiableAt_of_mem_uIcc

theorem Curve.ae_diff (h : Curve H f) :
    ∀ᵐ x ∂volume.restrict (Icc 0 H), DifferentiableAt ℝ f x :=
  (ae_restrict_iff' measurableSet_Icc).mpr h.ae_mem

theorem Curve.integrable (h : Curve H f) : IntervalIntegrable (deriv f) volume 0 H :=
  h.variation'.intervalIntegrable_deriv

theorem Curve.integrableOn (h : Curve H f) : IntegrableOn (deriv f) (Icc 0 H) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h.pos.le).mp h.integrable

/-- Right derivative computed within the open ray from x. -/
def right (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x

theorem right_eq {x : ℝ} (h : DifferentiableAt ℝ f x) : right f x = deriv f x :=
  h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)

theorem Curve.integrable_right (h : Curve H f) : IntervalIntegrable (right f) volume 0 H := by
  apply h.integrable.congr_ae
  rw [uIoc_of_le h.pos.le]
  filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem measurableSet_Ioc] with t hd ht
  exact (right_eq (hd (Ioc_subset_Icc_self ht))).symm

theorem Curve.hasRight (h : Curve H f) {x : ℝ} (hx : x ∈ Ioo 0 H) :
    HasDerivWithinAt f (right f x) (Ioi x) x :=
  h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc])

theorem Curve.delta (h : Curve H f) (ha : 0 ≤ a) (hb : b ≤ H) (hab : a ≤ b) :
    ∫ t in a..b, deriv f t = f b - f a := by
  have hsub : Icc a b ⊆ Icc 0 H := Icc_subset_Icc ha hb
  calc
    _ = ∫ t in a..b, right f t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hab]
      filter_upwards [h.ae_mem] with x hd hx
      exact (right_eq (hd (hsub (Ioc_subset_Icc_self hx)))).symm
    _ = f b - f a := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (h.cont.mono hsub)
        (fun x hx => h.hasRight ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
        (h.integrable_right.mono_set ?_)
      rwa [uIcc_of_le hab,uIcc_of_le h.pos.le]

theorem Curve.moment (h : Curve H f) :
    (∫ t in (0:ℝ)..H, deriv f t * t) = f H * H - ∫ t in (0:ℝ)..H, f t := by
  have hf : IntervalIntegrable f volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.pos.le]
    exact h.cont
  have hi : IntervalIntegrable (fun x => right f x * x) volume 0 H :=
    h.integrable_right.mul_continuousOn continuousOn_id
  have hp : (∫ t in (0:ℝ)..H, right f t * t + f t) =
      f H * H - f 0 * 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun x => f x * x) h.pos.le (h.cont.mul continuousOn_id) ?_ (hi.add hf)
    intro x hx
    have hm := (h.hasRight hx).mul (hasDerivWithinAt_id x (Ioi x))
    simp only [id_eq,mul_one] at hm
    exact hm
  rw [intervalIntegral.integral_add hi hf,mul_zero,sub_zero] at hp
  rw [← eq_sub_iff_add_eq.mpr hp]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le h.pos.le]
  filter_upwards [h.ae_mem] with x hd hx
  rw [right_eq (hd (Ioc_subset_Icc_self hx))]

theorem Curve.monotone (h : Curve H f) {x y : ℝ} (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H)
    (hd : DifferentiableAt ℝ f x) (he : DifferentiableAt ℝ f y) (hxy : x ≤ y) :
    deriv f x ≤ deriv f y := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  exact (h.convex.deriv_le_slope hx hy hxy hd).trans (h.convex.slope_le_deriv hx hy hxy he)

end Sections

end
end Curve

/-! # The two endpoints of a compact horizontal section -/

@[expose] public section Body
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

/-- Lowest vertical coordinate of the planar body. -/
def bottom (K : K2) := -support K (-yAxis)

/-- Horizontal coordinates in the section at height t above the bottom. -/
def level (K : K2) (t : ℝ) : Set ℝ := {x | (x,bottom K+t) ∈ K}

/-- Left endpoint of the horizontal section. -/
def lower (K : K2) (t : ℝ) := sInf (level K t)

/-- Body reflected through the origin. -/
def turn (K : K2) : K2 := mapBody (-(ContinuousLinearMap.id ℝ P2)) K

/-- Right endpoint obtained from the left endpoint of the reflected section. -/
def upper (K : K2) (t : ℝ) := -lower (turn K) (ht K - t)

variable {K : K2} {t x : ℝ}

theorem bottom_top (K : K2) : bottom K + ht K = support K yAxis := by
  rw [bottom,ht,breadth]
  ring

theorem height_range (K : K2) : Prod.snd '' (K : Set P2) = Icc (bottom K) (bottom K + ht K) := by
  rw [bottom_top]
  exact breadth_image K yAxis

theorem height_mem {p : P2} (hp : p ∈ K) : p.2 - bottom K ∈ Icc 0 (ht K) := by
  have h : p.2 ∈ Prod.snd '' (K : Set P2) := ⟨p,hp,rfl⟩
  rw [height_range] at h
  exact ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩

theorem level_nonempty (h : t ∈ Icc 0 (ht K)) : (level K t).Nonempty := by
  have hs : bottom K+t ∈ Prod.snd '' (K : Set P2) := by
    rw [height_range]
    exact ⟨le_add_of_nonneg_right h.1,add_le_add_right h.2 _⟩
  obtain ⟨⟨x,y⟩,hp,he⟩ := hs
  change y = _ at he
  subst y
  exact ⟨x,hp⟩

theorem level_compact (K : K2) (t : ℝ) : IsCompact (level K t) := by
  have he : level K t = Prod.fst '' ((K : Set P2) ∩ {p | p.2 = bottom K+t}) := by
    ext x
    constructor
    · exact fun hx => ⟨(x,bottom K+t),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hp,hv⟩,hu⟩
      change v = _ at hv
      change u = _ at hu
      subst u v
      exact hp
  rw [he]
  exact (K.isCompact.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem lower_mem (h : t ∈ Icc 0 (ht K)) : (lower K t,bottom K+t) ∈ K :=
  (level_compact K t).sInf_mem (level_nonempty h)

theorem lower_le (h : (x, bottom K + t) ∈ K) : lower K t ≤ x :=
  csInf_le (level_compact K t).bddBelow h

theorem lower_convex (K : K2) : ConvexOn ℝ (Icc 0 (ht K)) (lower K) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  apply lower_le
  have hf : a • (lower K x,bottom K + x) + b • (lower K y,bottom K + y) =
      (a • lower K x + b • lower K y,bottom K + (a • x + b • y)) := by
    ext
    · rfl
    · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linear_combination (bottom K) * he
  rw [← hf]
  exact K.convex (lower_mem hx) (lower_mem hy) ha hb he

theorem lower_lsc (K : K2) : LowerSemicontinuousOn (lower K) (Icc 0 (ht K)) := by
  intro t _ a ha
  let S := (fun p : P2 => p.2 - bottom K) '' ((K : Set P2) ∩ {p | p.1 ≤ a})
  have hc : IsCompact S :=
    (K.isCompact.inter_right (isClosed_le continuous_fst continuous_const)).image
      (continuous_snd.sub continuous_const)
  have hn : t ∉ S := by
    rintro ⟨⟨u,v⟩,⟨hp,hu⟩,hv⟩
    change v - bottom K = t at hv
    have h : v = bottom K + t := by linarith
    subst v
    exact ha.not_ge ((lower_le hp).trans hu)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hn),
    self_mem_nhdsWithin] with y hy hy'
  by_contra! h
  exact hy ⟨(lower K y,bottom K+y),⟨lower_mem hy',h⟩,by dsimp; ring⟩

theorem lower_continuous (hK : 0 < ht K) : ContinuousOn (lower K) (Icc 0 (ht K)) := by
  intro t ht'
  by_cases hi : t ∈ Ioo 0 (ht K)
  · have h := (lower_convex K).continuousOn_interior
    rw [interior_Icc] at h
    exact (h.continuousAt (isOpen_Ioo.mem_nhds hi)).continuousWithinAt
  let l := fun u => (1-u/ht K) * lower K 0 + (u/ht K) * lower K (ht K)
  have hc : Continuous l := by unfold l; fun_prop
  have he : l t = lower K t := by
    have h : t = 0 ∨ t = ht K := by
      simp only [mem_Ioo,not_and,not_lt] at hi
      rcases ht'.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      exact Or.inr (le_antisymm ht'.2 (hi h))
    rcases h with rfl | rfl <;> simp [l,hK.ne']
  apply tendsto_order.mpr
  refine ⟨lower_lsc K t ht',?_⟩
  intro b hb
  have hl : l t < b := he.trans_lt hb
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.tendsto t).eventually (gt_mem_nhds hl)),
    self_mem_nhdsWithin] with y hy hy'
  have h₁ := div_nonneg hy'.1 hK.le
  have h₂ := sub_nonneg.mpr ((div_le_one hK).mpr hy'.2)
  have hw := (lower_convex K).2 (left_mem_Icc.mpr hK.le) (right_mem_Icc.mpr hK.le)
    h₂ h₁ (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hK.ne'] at hw
  exact hw.trans_lt hy

theorem lower_curve (hK : 0 < ht K) : Curve (ht K) (lower K) :=
  ⟨hK,lower_convex K,lower_continuous hK⟩

theorem turn_support (K : K2) (l : L2) : support (turn K) l = support K (-l) := by
  rw [turn,MixedVolume.SeriesSupport.support_map]
  congr 1
  apply ContinuousLinearMap.ext
  intro p
  simp

theorem turn_ht (K : K2) : ht (turn K) = ht K := by
  rw [ht,ht,breadth,breadth,turn_support,turn_support,neg_neg,add_comm]

theorem bottom_turn (K : K2) : bottom (turn K) = -(bottom K + ht K) := by
  rw [bottom_top,bottom,turn_support,neg_neg]

theorem turn_mem {p : P2} : p ∈ turn K ↔ -p ∈ K := by
  change p ∈ (turn K : Set P2) ↔ _
  rw [turn,coe_mapBody]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · exact fun hp => ⟨-p,hp,by simp⟩

theorem level_turn (K : K2) (x t : ℝ) :
    (-x,bottom (turn K) + (ht K - t)) ∈ turn K ↔ (x,bottom K+t) ∈ K := by
  rw [turn_mem,bottom_turn]
  have he : -(-x,-(bottom K + ht K) + (ht K - t)) = (x,bottom K+t) := by
    ext <;> simp
    ring
  rw [he]

theorem upper_mem (h : t ∈ Icc 0 (ht K)) : (upper K t,bottom K+t) ∈ K := by
  rw [← level_turn,upper,neg_neg]
  exact lower_mem (by rw [turn_ht]; exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩)

theorem le_upper (h : (x, bottom K + t) ∈ K) : x ≤ upper K t :=
  le_neg.mpr (lower_le ((level_turn _ _ _).mpr h))

theorem level_eq (h : t ∈ Icc 0 (ht K)) : level K t = Icc (lower K t) (upper K t) := by
  refine Subset.antisymm (fun _ hx => ⟨lower_le hx,le_upper hx⟩) ?_
  have hc : Convex ℝ (level K t) := by
    intro x hx y hy a b ha hb he
    have hp := K.convex hx hy ha hb he
    have hh : a • (x,bottom K+t) + b • (y,bottom K+t) =
        (a • x + b • y,bottom K+t) := by
      ext
      · rfl
      · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
        linear_combination (bottom K + t) * he
    rw [hh] at hp
    exact hp
  exact hc.ordConnected.out (lower_mem h) (upper_mem h)

end Sections

end
end Body

/-! # The slope distribution and its first absolute difference -/

@[expose] public section Moment
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

/-- Push the horizontal height coordinate forward by the ordinary
derivative. For H = 1 this is a probability law. -/
def slopes (H : ℝ) (f : ℝ → ℝ) := (volume.restrict (Icc 0 H)).map (deriv f)

/-- Integral of absolute slope differences over the product of the measure with itself. -/
def E (μ : Measure ℝ) := ∫ z : ℝ × ℝ, |z.1-z.2| ∂μ.prod μ

variable {H : ℝ} {f : ℝ → ℝ}

instance slopes_finite (H : ℝ) (f : ℝ → ℝ) : IsFiniteMeasure (slopes H f) := by
  unfold slopes
  infer_instance

theorem slopes_mass (H : ℝ) (f : ℝ → ℝ) : slopes H f univ = ENNReal.ofReal H := by
  rw [slopes,Measure.map_apply (measurable_deriv _) MeasurableSet.univ]
  simp [Real.volume_Icc]

instance slopes_probability (f : ℝ → ℝ) : IsProbabilityMeasure (slopes 1 f) :=
  ⟨by simp [slopes_mass]⟩

theorem Curve.first_moment (h : Curve H f) : Integrable (fun x => x) (slopes H f) :=
  (integrable_map_measure (by fun_prop) (measurable_deriv f).aemeasurable).mpr h.integrableOn

theorem slopes_E (h : Curve H f) :
    E (slopes H f) =
    ∫ x in (0:ℝ)..H, ∫ y in (0:ℝ)..H, |deriv f x - deriv f y| := by
  let μ := volume.restrict (Icc 0 H)
  have hi : Integrable (deriv f) μ := h.integrableOn
  have hp : Integrable (fun z => |deriv f z.1 - deriv f z.2|) (μ.prod μ) :=
    ((hi.comp_fst μ).sub (hi.comp_snd μ)).abs
  rw [E,slopes,Measure.map_prod_map _ _ (measurable_deriv _) (measurable_deriv _)]
  rw [integral_map ((measurable_deriv f).prodMap (measurable_deriv f)).aemeasurable
    (by fun_prop)]
  change (∫ z, |deriv f z.1 - deriv f z.2| ∂μ.prod μ) = _
  rw [integral_prod _ hp]
  simp only [μ,intervalIntegral.integral_of_le h.pos.le,integral_Icc_eq_integral_Ioc]

theorem Curve.inner (h : Curve H f) {x : ℝ} (hx : x ∈ Icc 0 H) (hd : DifferentiableAt ℝ f x) :
    (∫ y in (0:ℝ)..H, |deriv f x - deriv f y|) =
      2 * (deriv f x * x) - H * deriv f x + (f 0 + f H) - 2 * f x := by
  have hs : IntervalIntegrable (deriv f) volume 0 x :=
    h.integrable.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le h.pos.le]
      exact Icc_subset_Icc le_rfl hx.2)
  have ht : IntervalIntegrable (deriv f) volume x H :=
    h.integrable.mono_set (by
      rw [uIcc_of_le hx.2, uIcc_of_le h.pos.le]
      exact Icc_subset_Icc hx.1 le_rfl)
  have hs' : IntervalIntegrable (fun y => deriv f x - deriv f y) volume 0 x :=
    intervalIntegrable_const.sub hs
  have ht' : IntervalIntegrable (fun y => deriv f x - deriv f y) volume x H :=
    intervalIntegrable_const.sub ht
  have hleft : (∫ y in (0:ℝ)..x, |deriv f x - deriv f y|) =
      ∫ y in (0:ℝ)..x, deriv f x - deriv f y := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx.1]
    filter_upwards [h.ae_mem] with y hey hy
    have hy' : y ∈ Icc 0 H := ⟨hy.1.le,hy.2.trans hx.2⟩
    exact abs_of_nonneg (sub_nonneg.mpr (h.monotone hy' hx (hey hy') hd hy.2))
  have hright : (∫ y in x..H, |deriv f x - deriv f y|) =
      ∫ y in x..H, deriv f y - deriv f x := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx.2]
    filter_upwards [h.ae_mem] with y hey hy
    have hy' : y ∈ Icc 0 H := ⟨hx.1.trans hy.1.le,hy.2⟩
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (h.monotone hx hy' hd (hey hy') hy.1.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals hs'.abs ht'.abs,
    hleft,hright,intervalIntegral.integral_sub intervalIntegrable_const hs,
    intervalIntegral.integral_sub ht intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,h.delta le_rfl hx.2 hx.1,h.delta hx.1 le_rfl hx.2]
  simp only [smul_eq_mul]
  ring

/-- The double integral of slope differences measures the deficit
from the chord joining the two endpoint values. -/
theorem Curve.distance_formula (h : Curve H f) :
    E (slopes H f) = 2 * H * (f 0 + f H) - 4 * ∫ t in (0:ℝ)..H, f t := by
  rw [slopes_E h]
  have hf : IntervalIntegrable f volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.pos.le]
    exact h.cont
  have hi : IntervalIntegrable (fun x => deriv f x * x) volume 0 H :=
    h.integrable.mul_continuousOn continuousOn_id
  have hs := (hi.const_mul 2).sub (h.integrable.const_mul H)
  have hc : IntervalIntegrable (fun _ => f 0 + f H) volume 0 H := intervalIntegrable_const
  calc
    _ = ∫ x in (0:ℝ)..H, 2 * (deriv f x * x) - H * deriv f x + (f 0 + f H) - 2 * f x := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le h.pos.le]
      filter_upwards [h.ae_mem] with x hd hx
      have hx' := Ioc_subset_Icc_self hx
      exact h.inner hx' (hd hx')
    _ = _ := by
      rw [intervalIntegral.integral_sub (hs.add hc) (hf.const_mul 2),
        intervalIntegral.integral_add hs hc,intervalIntegral.integral_sub (hi.const_mul 2)
          (h.integrable.const_mul H),intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,h.moment,h.delta le_rfl le_rfl h.pos.le]
      simp only [smul_eq_mul]
      ring

end Sections

end
end Moment

/-! # Reflection of the upper graph and its ordinary derivative -/

@[expose] public section Reflection
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

/-- Slope measure of the left endpoint as the section height varies. -/
abbrev leftLaw (K : K2) := slopes (ht K) (lower K)
/-- Slope measure of the right endpoint as the section height varies. -/
abbrev rightLaw (K : K2) := slopes (ht K) (upper K)

theorem reflection (H : ℝ) :
    MeasurePreserving (fun x => H-x) (volume.restrict (Icc 0 H)) (volume.restrict (Icc 0 H)) := by
  have he : (fun x => H-x) ⁻¹' Icc 0 H = Icc 0 H := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h := (volume.measurePreserving_sub_left H).restrict_preimage
    (measurableSet_Icc (a := 0) (b := H))
  rwa [he] at h

theorem upper_deriv (K : K2) :
    deriv (upper K) = deriv (lower (turn K)) ∘ (fun x => ht K-x) := by
  funext x
  change deriv (-(fun z => lower (turn K) (ht K-z))) x =
    deriv (lower (turn K)) (ht K-x)
  rw [deriv.neg,deriv_comp_const_sub,neg_neg]

theorem right_eq_left_turn (K : K2) : rightLaw K = leftLaw (turn K) := by
  unfold rightLaw leftLaw slopes
  rw [upper_deriv,turn_ht,← Measure.map_map (measurable_deriv _)
    (reflection (ht K)).measurable,(reflection (ht K)).map_eq]

variable {K : K2}

theorem turn_curve (hK : 0 < ht K) : Curve (ht K) (lower (turn K)) := by
  rw [← turn_ht K]
  exact lower_curve (by rw [turn_ht]; exact hK)

theorem upper_continuous (hK : 0 < ht K) : ContinuousOn (upper K) (Icc 0 (ht K)) := by
  have hm : MapsTo (fun x => ht K - x) (Icc 0 (ht K)) (Icc 0 (ht K)) :=
    fun _ hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  exact ((turn_curve hK).cont.comp (by fun_prop) hm).neg

theorem upper_ae (hK : 0 < ht K) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (ht K)), DifferentiableAt ℝ (upper K) x := by
  have ha := (reflection (ht K)).quasiMeasurePreserving.tendsto_ae.eventually
    (turn_curve hK).ae_diff
  filter_upwards [ha] with x hx
  exact (hx.comp x (differentiableAt_const _ |>.sub differentiableAt_id)).neg

theorem left_moment (hK : 0 < ht K) : Integrable (fun x => x) (leftLaw K) :=
  (lower_curve hK).first_moment

theorem right_moment (hK : 0 < ht K) : Integrable (fun x => x) (rightLaw K) := by
  rw [right_eq_left_turn]
  exact left_moment (by rw [turn_ht]; exact hK)

theorem upper_integrable (hK : 0 < ht K) : IntegrableOn (deriv (upper K)) (Icc 0 (ht K)) := by
  rw [upper_deriv]
  exact ((reflection _).integrable_comp (measurable_deriv _).aestronglyMeasurable).mpr
    (turn_curve hK).integrableOn

theorem upper_integral (K : K2) :
    (∫ t in (0:ℝ)..ht K, upper K t) = -∫ t in (0:ℝ)..ht K, lower (turn K) t := by
  unfold upper
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem right_distance (hK : 0 < ht K) :
    E (rightLaw K) =
      4 * (∫ t in (0:ℝ)..ht K, upper K t) - 2 * ht K * (upper K 0 + upper K (ht K)) := by
  rw [right_eq_left_turn,leftLaw,turn_ht,(turn_curve hK).distance_formula,upper_integral,
    upper,upper,sub_zero,sub_self]
  ring

end Sections

end
end Reflection

/-! # Horizontal support faces and area by Fubini -/

@[expose] public section Area
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

/-- Total horizontal length of the two support faces. -/
def faceLength (K : K2) : ℝ :=
  volume.real (level K 0) + volume.real (level K (ht K))

theorem level_length {K : K2} {t : ℝ} (ht' : t ∈ Icc 0 (ht K)) :
    volume.real (level K t) = upper K t - lower K t := by
  rw [level_eq ht',Real.volume_real_Icc]
  exact max_eq_left (sub_nonneg.mpr (lower_le (upper_mem ht')))

theorem faceLength_eq (K : K2) :
    faceLength K = upper K 0 - lower K 0 + (upper K (ht K) - lower K (ht K)) := by
  rw [faceLength,level_length (left_mem_Icc.mpr (ht_nonneg K)),
    level_length (right_mem_Icc.mpr (ht_nonneg K))]

theorem faceLength_support (K : K2) :
    faceLength K = volume.real {x : ℝ | (x,-support K (-yAxis)) ∈ K} +
      volume.real {x : ℝ | (x,support K yAxis) ∈ K} := by
  rw [faceLength,level,level,bottom_top,add_zero]
  rfl

theorem level_empty {K : K2} {t : ℝ} (ht' : t ∉ Icc 0 (ht K)) : level K t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hh := height_mem (K := K) (p := (x,bottom K+t)) hx
  exact ht' (by simpa using hh)

theorem section_integral (K : K2) :
    area K = ∫ t : ℝ, volume.real (level K t) := by
  have hm : MeasurableSet (K : Set P2) := K.isCompact.measurableSet
  have hi : Integrable ((K : Set P2).indicator (1 : P2 → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,integrable_indicator_iff hm]
    exact integrableOn_const K.isCompact.measure_lt_top.ne
  rw [area,← integral_indicator_one hm,Measure.volume_eq_prod,integral_prod_symm _ hi]
  rw [← integral_add_left_eq_self _ (bottom K)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [← integral_indicator_one (level_compact K t).measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : (x,bottom K+t) ∈ K
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ level K t from hx)]
    rfl
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ level K t from hx)]

theorem area_integral (K : K2) :
    area K = ∫ t in (0:ℝ)..ht K, upper K t - lower K t := by
  rw [section_integral,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc 0 (ht K)) (fun _ ht' => by simp [level_empty ht']),
    intervalIntegral.integral_of_le (ht_nonneg K),← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ ht' => level_length ht'

/-- The first horizontal-section identity, also valid without height
normalization when the two slope laws have mass H. -/
theorem area_formula {K : K2} (hK : 0 < ht K) :
    area K = (E (leftLaw K) + E (rightLaw K)) / 4 + ht K * faceLength K / 2 := by
  have hl : IntervalIntegrable (lower K) volume 0 (ht K) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hK.le]
    exact lower_continuous hK
  have hr : IntervalIntegrable (upper K) volume 0 (ht K) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hK.le]
    exact upper_continuous hK
  rw [area_integral,intervalIntegral.integral_sub hr hl,right_distance hK,leftLaw,
    (lower_curve hK).distance_formula,faceLength_eq]
  ring

end Sections

end
end Area

/-! # Characterizing slope laws by supporting lines -/

@[expose] public section Chord
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

variable {μ ν : Measure ℝ} {f g : ℝ → ℝ}

/-- The open and closed cumulative masses bound every secant slope.
This formulation keeps atoms without any one-sided choices. -/
def Tracks (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s < t →
    μ.real (Iio s) * (t-s) ≤ f t - f s ∧ f t - f s ≤ μ.real (Iic t) * (t-s)

theorem Tracks.add [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Tracks μ f) (k : Tracks ν g) :
    Tracks (μ + ν) (fun s => f s + g s) := by
  intro s t hst
  rw [measureReal_add_apply (measure_ne_top μ _) (measure_ne_top ν _),
    measureReal_add_apply (measure_ne_top μ _) (measure_ne_top ν _),add_mul,add_mul]
  constructor <;> linarith [(h hst).1,(h hst).2,(k hst).1,(k hst).2]

theorem Tracks.congr (h : Tracks μ f) (he : ∀ s t, g t - g s = f t - f s) : Tracks μ g := by
  intro s t hst
  rw [he]
  exact h hst

/-- Pushforward of the slope measure by translation by r. -/
def shift (μ : Measure ℝ) (r : ℝ) := μ.map (fun x => x+r)

instance shift_finite [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (shift μ r) :=
  Measure.isFiniteMeasure_map _ _

theorem Tracks.shifted (h : Tracks μ f) (r : ℝ) : Tracks (shift μ r) (fun s => f (s-r)) := by
  intro s t hst
  have h₁ : (fun x => x+r) ⁻¹' Iio s = Iio (s-r) := by
    ext x
    exact lt_sub_iff_add_lt.symm
  have h₂ : (fun x => x+r) ⁻¹' Iic t = Iic (t-r) := by
    ext x
    exact le_sub_iff_add_le.symm
  rw [measureReal_def,measureReal_def,shift,Measure.map_apply (by fun_prop) measurableSet_Iio,
    Measure.map_apply (by fun_prop) measurableSet_Iic,h₁,h₂]
  have ha := h (sub_lt_sub_right hst r)
  rwa [sub_sub_sub_cancel_right] at ha

theorem cumulative_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    Tendsto (fun t => μ.real (Iic t)) (𝓝[>] s) (𝓝 (μ.real (Iic s))) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioi s) μ := integrable_const _
  have hj : ContinuousWithinAt (fun t => μ.real (Ioi t)) (Ici s) s := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hi.continuousWithinAt_Ici_primitive_Ioi
  have he : (fun t => μ.real (Iic t)) = fun t => μ.real univ - μ.real (Ioi t) := by
    funext t
    have hh := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := t))
    rw [compl_Iic] at hh
    exact eq_sub_iff_add_eq.mpr hh
  change ContinuousWithinAt (fun t => μ.real (Iic t)) (Ioi s) s
  rw [he]
  exact continuousWithinAt_const.sub (hj.mono Ioi_subset_Ici_self)

theorem Tracks.cumulative_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Tracks μ f) (k : Tracks ν f) (s : ℝ) : μ.real (Iic s) ≤ ν.real (Iic s) := by
  apply ge_of_tendsto (cumulative_limit ν s)
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨u,hu,hu'⟩ := exists_between (show s < t from ht)
  refine (measureReal_mono (Iic_subset_Iio.mpr hu)).trans ?_
  exact le_of_mul_le_mul_right ((h hu').1.trans (k hu').2) (sub_pos.mpr hu')

theorem Tracks.unique [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Tracks μ f) (k : Tracks ν f) : μ = ν := by
  apply Measure.ext_of_Iic
  intro s
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((h.cumulative_le k s).antisymm (k.cumulative_le h s))

variable {H : ℝ}

/-- A maximizer of sx−f(x) splits the distribution at slope s. -/
theorem Curve.split (h : Curve H f) {s x : ℝ} (hx : x ∈ Icc 0 H)
    (he : ∀ y ∈ Icc 0 H, s * y - f y ≤ s * x - f x) :
    (slopes H f).real (Iio s) ≤ x ∧ x ≤ (slopes H f).real (Iic s) := by
  let μ := volume.restrict (Icc 0 H)
  have hi : μ.real (Icc 0 x) = x := by
    rw [measureReal_restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl hx.2),measureReal_def,
      Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hx.1]
  have hj : μ.real (Ico 0 x) = x := by
    rw [measureReal_restrict_apply measurableSet_Ico,
      inter_eq_self_of_subset_left (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hx.2)),
      measureReal_def,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hx.1]
  constructor
  · refine le_trans ?_ hi.le
    rw [measureReal_def,slopes,Measure.map_apply (measurable_deriv _) measurableSet_Iio]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h.ae_diff,ae_restrict_mem measurableSet_Icc] with y hd hy
    intro hy'
    have ht : deriv f y < s := hy'
    refine ⟨hy.1,le_of_not_gt fun hxy => ?_⟩
    have hs := h.convex.slope_le_deriv hx hy hxy hd
    rw [slope_def_field] at hs
    have hh := (div_lt_iff₀ (sub_pos.mpr hxy)).mp (hs.trans_lt ht)
    linarith [he y hy]
  · refine le_trans hj.ge ?_
    rw [measureReal_def (slopes H f),slopes,Measure.map_apply
      (measurable_deriv _) measurableSet_Iic]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h.ae_diff,ae_restrict_mem measurableSet_Icc] with y hd hy
    intro hy'
    have hyx : y < x := hy'.2
    change deriv f y ≤ s
    refine (h.convex.deriv_le_slope hy hx hyx hd).trans ?_
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hyx)]
    linarith [he y hy]

theorem Curve.tracks (h : Curve H f)
    (he : ∀ s, ∃ x ∈ Icc 0 H, g s = s * x - f x ∧ ∀ y ∈ Icc 0 H, s * y - f y ≤ g s) :
    Tracks (slopes H f) g := by
  intro s t hst
  obtain ⟨x,hx,hx',hs⟩ := he s
  obtain ⟨y,hy,hy',ht⟩ := he t
  have h₁ := (h.split (s := s) hx (fun z hz => (hs z hz).trans_eq hx')).1
  have h₂ := (h.split (s := t) hy (fun z hz => (ht z hz).trans_eq hy')).2
  constructor
  · refine (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hst.le)).trans ?_
    linarith [ht x hx]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst.le))
    linarith [hs y hy]

end Sections

end
end Chord

end Papers.HeineShephard
