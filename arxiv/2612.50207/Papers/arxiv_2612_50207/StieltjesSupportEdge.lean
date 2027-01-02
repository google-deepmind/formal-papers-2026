/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Tactic

/-! # The right endpoint of a positive measure and its Stieltjes transform -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter MeasureTheory FormalMultilinearSeries
open scoped Topology ENNReal

private noncomputable def inverseMoment (μ : Measure ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, ((a-x)⁻¹)^n * (a-x)⁻¹ ∂μ

private theorem stieltjes_series (μ : Measure ℝ) [IsFiniteMeasure μ] {r a : ℝ}
    (hs : ∀ᵐ x ∂μ, x ≤ r) (ha : r < a) :
    HasFPowerSeriesAt (fun t : ℝ ↦ ∫ x, (-t-x)⁻¹ ∂μ)
      (ofScalars ℝ (inverseMoment μ a)) (-a) := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr ha)] with z hz
  have hz' : |z| < a-r := by simpa [Real.dist_eq] using hz
  let A := (a-r)⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr ha)
  have hratio : |z| * A < 1 := by
    simpa [A, ← div_eq_mul_inv, div_lt_one (sub_pos.mpr ha)] using hz'
  let F (n : ℕ) (x : ℝ) := (z * (a-x)⁻¹)^n * (a-x)⁻¹
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (fun n _ ↦ (|z| * A)^n*A) (fun n ↦ by dsimp [F]; fun_prop) (fun n ↦ ?_)
    (.of_forall fun _ ↦ (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg _) hA.le)
      hratio).mul_right A) (integrable_const _) (f := fun x ↦ (a-x-z)⁻¹) ?_
  · convert h using 1
    · funext n
      simp only [coeff_ofScalars, smul_eq_mul, inverseMoment, ← integral_const_mul, F]
      apply integral_congr_ae
      filter_upwards with x
      ring
    · congr 1
      funext x
      congr 1
      ring
  · filter_upwards [hs] with x hx
    have hxpos : 0 < a-x := by linarith
    have hxle : (a-x)⁻¹ ≤ A := inv_anti₀ (sub_pos.mpr ha) (by linarith)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hxpos)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hxle (abs_nonneg _)) n) hxle (inv_nonneg.mpr hxpos.le)
      (by positivity)
  · filter_upwards [hs] with x hx
    have hxpos : 0 < a-x := by linarith
    have hzax : |z * (a-x)⁻¹| < 1 := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hxpos), ← div_eq_mul_inv, div_lt_one hxpos]
      linarith
    have hden : a-x-z ≠ 0 := by linarith [le_abs_self z]
    convert (hasSum_geometric_of_abs_lt_one hzax).mul_right ((a-x)⁻¹) using 1
    field_simp

private theorem inverseMoment_lower (μ : Measure ℝ) [IsFiniteMeasure μ] {r d : ℝ}
    (hs : ∀ᵐ x ∂μ, x≤r) (hd : 0<d) (n : ℕ) :
    μ.real (Ioi (r-d)) * (2*d)⁻¹ ≤ (2*d)^n * inverseMoment μ (r+d) n := by
  let a := r+d
  let T (x : ℝ) := ((2*d) * (a-x)⁻¹)^n * (a-x)⁻¹
  have hi : Integrable T μ := by
    apply (integrable_const (((2*d) * d⁻¹)^n*d⁻¹)).mono' (by dsimp [T]; fun_prop)
    filter_upwards [hs] with x hx
    have hxpos : 0 < a-x := by dsimp [a]; linarith
    have hle : (a-x)⁻¹ ≤ d⁻¹ := inv_anti₀ hd (by dsimp [a]; linarith)
    change ‖((2*d) * (a-x)⁻¹)^n * (a-x)⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  have hlow : ∀ᵐ x ∂μ, (Ioi (r-d)).indicator (fun _ ↦ (2*d)⁻¹) x ≤ T x := by
    filter_upwards [hs] with x hx
    have hxpos : 0 < a-x := by dsimp [a]; linarith
    dsimp only [T]
    by_cases h : x ∈ Ioi (r-d)
    · rw [indicator_of_mem h]
      have hle : a-x ≤ 2*d := by dsimp [a]; change r-d<x at h; linarith
      have h₁ : 1 ≤ (2*d)*(a-x)⁻¹ := (one_le_div hxpos).mpr hle
      have h₂ : 1 ≤ ((2*d)*(a-x)⁻¹)^n := one_le_pow₀ h₁
      calc _ ≤ (a-x)⁻¹ := inv_anti₀ hxpos hle
           _ ≤ _ := le_mul_of_one_le_left (inv_nonneg.mpr hxpos.le) h₂
    · rw [indicator_of_notMem h]
      positivity
  have h := integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) hi hlow
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at h
  refine h.trans_eq ?_
  rw [inverseMoment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [T,a,mul_pow]
  ring

/-- A real analytic continuation of the exterior Stieltjes transform of a positive
finite measure cannot cross its rightmost support point. Only equality for large
real shifts is required. The support can be unbounded on the left. -/
theorem stieltjes_endpoint_le_of_analytic {f : ℝ → ℝ} {r e : ℝ} (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ≤ r) (hm : ∀ d > 0, 0 < μ (Ioi (r-d)))
    (ha : AnalyticOnNhd ℝ f (Ioi e))
    (hmatch : ∀ s > max 1 r, f s = ∫ x, (s-x)⁻¹ ∂μ) : r ≤ e := by
  by_contra! her
  let F (t : ℝ) := f (-t)
  let G (t : ℝ) := ∫ x, (-t-x)⁻¹ ∂μ
  have hF {s : ℝ} (hs' : e < -s) : AnalyticAt ℝ F s :=
    (ha _ hs').comp (f := fun v : ℝ ↦ -v) analyticAt_id.neg
  have hG : AnalyticOnNhd ℝ G (Iio (-r)) := by
    intro s hs'
    have h := (stieltjes_series μ hs (show r < -s by change s < -r at hs'; linarith)).analyticAt
    simpa only [neg_neg] using h
  let c := -(max 1 r)-1
  have hc : c < -r := by dsimp [c]; linarith [le_max_right (1:ℝ) r]
  have hFG : EqOn F G (Iio (-r)) := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := c) (U := Iio (-r))
      (fun s (hs' : s < -r) ↦ hF (by linarith)) hG isPreconnected_Iio hc
    filter_upwards [gt_mem_nhds (show c < -(max 1 r) by dsimp [c]; linarith)] with s hs'
    exact hmatch (-s) (by linarith)
  obtain ⟨p,R,hp⟩ := hF (s := -r) (by simpa using her)
  obtain ⟨B,hB,hBR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let d : ℝ := (B:ℝ)/4
  have hBpos : 0 < (B:ℝ) := by exact_mod_cast hB
  have hd : 0 < d := by dsimp [d]; positivity
  have hlen : ((‖2*d‖₊ : ℝ≥0∞)+(‖-d‖₊ : ℝ≥0∞)) < R := by
    apply lt_trans _ hBR
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add]
    simp only [coe_nnNorm,Real.norm_eq_abs,abs_neg,abs_of_pos hd,abs_of_pos (mul_pos zero_lt_two hd)]
    dsimp [d]
    linarith
  have hshift : (‖-d‖₊ : ℝ≥0∞) < R := lt_of_le_of_lt (le_add_left le_rfl) hlen
  have hP := hp.changeOrigin hshift
  let a := r+d
  have har : r<a := by dsimp [a]; linarith
  rw [show -r + -d = -a by dsimp [a]; ring] at hP
  have hcoef := hP.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (stieltjes_series μ hs har) ((gt_mem_nhds (neg_lt_neg har)).mono (fun s hs' ↦ hFG hs'))
  have hz : 2*d ∈ Metric.eball (0 : ℝ) (R-(‖-d‖₊ : ℝ≥0∞)) := by
    rw [mem_eball_zero_iff, lt_tsub_iff_right]
    exact hlen
  have hzsum := (hP.hasSum hz).summable.tendsto_atTop_zero
  simp only [hcoef,apply_eq_pow_smul_coeff,coeff_ofScalars,smul_eq_mul] at hzsum
  have hpositive : 0 < μ.real (Ioi (r-d)) * (2*d)⁻¹ :=
    mul_pos (ENNReal.toReal_pos (hm d hd).ne' (measure_ne_top _ _)) (by positivity)
  exact (not_le_of_gt hpositive) (ge_of_tendsto hzsum
    (.of_forall (fun n ↦ inverseMoment_lower μ hs hd n)))

/-- A finite positive measure on the noise-root interval whose Stieltjes transform
has the exterior continuation assigns zero integral to the positive part above e. -/
theorem stieltjes_cutoff_integral_eq_zero {f : ℝ → ℝ} {e : ℝ}
    (ν : Measure (Icc (-1 : ℝ) 1)) [IsFiniteMeasure ν] (ha : AnalyticOnNhd ℝ f (Ioi e))
    (hmatch : ∀ s > 1, (∫ d, (s-(d:ℝ))⁻¹ ∂ν) = f s) :
    ∫ d, max ((d:ℝ)-e) 0 ∂ν = 0 := by
  by_cases hν : ν = 0
  · simp [hν]
  have : (ae ν).NeBot := ae_neBot.mpr hν
  let X : Icc (-1:ℝ) 1 → ℝ := Subtype.val
  let r := essSup X ν
  have hc : IsCoboundedUnder (· ≤ ·) (ae ν) X :=
    isCoboundedUnder_le_of_le (ae ν) (fun x ↦ x.property.1)
  have hbound : IsBoundedUnder (· ≤ ·) (ae ν) X := by
    refine ⟨1, ?_⟩
    change ∀ᵐ x ∂ν, X x ≤ 1
    exact Eventually.of_forall fun x ↦ x.property.2
  have hu : ∀ᵐ x ∂ν, X x ≤ r := ae_le_essSup hbound
  let μ := ν.map (Subtype.val : Icc (-1:ℝ) 1 → ℝ)
  have hs : ∀ᵐ x ∂μ, x ≤ r := by
    apply (ae_map_iff measurable_subtypeVal.aemeasurable measurableSet_Iic).mpr
    exact hu
  have hm (d : ℝ) (hd : 0 < d) : 0 < μ (Ioi (r-d)) := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_subtypeVal measurableSet_Ioi]
    by_contra! h
    have hd' : ∀ᵐ x ∂ν, X x ≤ r-d := by
      rw [ae_iff]
      simpa only [not_le, X, Set.preimage, mem_Ioi] using (nonpos_iff_eq_zero.mp h)
    exact (not_le_of_gt (sub_lt_self r hd)) (essSup_le_of_ae_le _ hd' hc)
  have hr := stieltjes_endpoint_le_of_analytic μ hs hm ha (by
    intro s h
    dsimp only [μ]
    rw [integral_map measurable_subtypeVal.aemeasurable (by fun_prop)]
    exact (hmatch s ((le_max_left _ _).trans_lt h)).symm)
  apply integral_eq_zero_of_ae
  filter_upwards [hu] with d hd
  exact max_eq_right (sub_nonpos.mpr (hd.trans hr))

end Papers.arxiv_2612_50207.SphericalDesign
