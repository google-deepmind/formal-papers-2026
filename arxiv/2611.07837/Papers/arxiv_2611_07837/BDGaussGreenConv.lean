/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_07837.BDGaussGreenStrip

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Section 5.5 (Part 3): Convolution Identities, Cutoff Multiplication, & Interior Case

Provides exact differentiation formulas for `shiftMollFn`, smooth global cutoff multiplication
`smoothSMul` preserving `W^{1,1}_0(Ω)` and `HasDistTD2L1`, and `interior_cutoff_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Exact Convolution Identities for `shiftMollFn` -/

lemma hasCompactSupport_partialDeriv {g : R2 → ℝ} (hgc : HasCompactSupport g) (k : Fin 2) :
    HasCompactSupport (partialDeriv k g) :=
  (hgc.fderiv ℝ).comp_left
    (map_zero (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))))

lemma hasCompactSupport_partialDeriv2 {g : R2 → ℝ} (hgc : HasCompactSupport g) (j k : Fin 2) :
    HasCompactSupport (partialDeriv2 j k g) :=
  hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hgc k) j

/-- Exact integral formula for `shiftMollFn` as a convolution against `u` on `Ω`. -/
lemma shiftMollFn_eq_setIntegral {Ω : Opens R2} (u : W1p volume Ω 1)
    (hu : u ∈ w1p0Submodule volume Ω 1) (v : R2) (δ : ℝ) (hδ : 0 < δ) (x : R2) :
    shiftMollFn u hu v δ hδ x =
      ∫ y in (Ω : Set R2), (stdBump δ hδ).normed volume (x + v - y) * W1p.value u y := by
  let u0 : W1p0 volume Ω 1 := ⟨u, hu⟩
  let uext : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  have hval_ext : W1p.value uext =ᵐ[volume]
      (Ω : Set R2).indicator (W1p.value u) := by
    have h1 := W1p0.value_extendByZeroL (le_top : Ω ≤ ⊤) u0
    have h2 := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (subset_univ (Ω : Set R2)) (W1p.value u)
    rw [show W1p.value uext = _ from h1]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h2
  rw [shiftMollFn_def]
  rw [show (∫ q : R2, (stdBump δ hδ).normed volume q * W1p.value uext (x - q + v)) =
      ∫ y : R2, (stdBump δ hδ).normed volume (x + v - y) * W1p.value uext y by
    rw [← integral_sub_left_eq_self
      (fun y : R2 ↦ (stdBump δ hδ).normed volume (x + v - y) * W1p.value uext y) volume (x + v)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [show x + v - (x + v - q) = q by abel, show x + v - q = x - q + v by abel]]
  rw [← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [hval_ext] with y hy
  rw [hy]
  by_cases hmem : y ∈ (Ω : Set R2)
  · simp [indicator_of_mem hmem]
  · simp [indicator_of_notMem hmem]

/-- Helper: differentiate `p ↦ ∫ y in Ω, g (p + v - y) * f y` in coordinate `i` when
`g ∈ C^∞_c(ℝ²)` and `f ∈ L¹(Ω)`. -/
private lemma partialDeriv_setIntegral_conv {Ω : Opens R2} {g : R2 → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    {f : R2 → ℝ} (hf : IntegrableOn f (Ω : Set R2) volume) (v x : R2) (i : Fin 2) :
    partialDeriv i (fun p : R2 ↦ ∫ y in (Ω : Set R2), g (p + v - y) * f y) x =
      ∫ y in (Ω : Set R2), partialDeriv i g (x + v - y) * f y := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  obtain ⟨M0, hM0⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous
    (hg1.fderiv_right (m := 0) (by norm_num)).continuous
  set M : ℝ := max M0 0
  have hM : ∀ z : R2, ‖fderiv ℝ g z‖ ≤ M := fun z ↦ (hM0 z).trans (le_max_left _ _)
  obtain ⟨Mg, hMg⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hF_meas : ∀ p : R2, AEStronglyMeasurable (fun y : R2 ↦ g (p + v - y) * f y)
      (volume.restrict (Ω : Set R2)) := fun p ↦
    (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hF_int : Integrable (fun y : R2 ↦ g (x + v - y) * f y) (volume.restrict (Ω : Set R2)) :=
    (hf.norm.const_mul (max Mg 0)).mono' (hF_meas x) (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hMg (x + v - y)).trans (le_max_left _ _)) (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable
      (fun y : R2 ↦ f y • fderiv ℝ g (x + v - y)) (volume.restrict (Ω : Set R2)) :=
    hf.aestronglyMeasurable.smul
      ((hg1.fderiv_right (m := 0) (by norm_num)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hres : HasFDerivAt (fun p : R2 ↦ ∫ y in (Ω : Set R2), g (p + v - y) * f y)
      (∫ y in (Ω : Set R2), f y • fderiv ℝ g (x + v - y)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun y p _ ↦ by
        rw [norm_smul (f y) (fderiv ℝ g (p + v - y)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
      (hf.norm.const_mul M)
      (ae_of_all _ fun y p _ ↦ by
        have hlin : HasFDerivAt (fun q : R2 ↦ q + v - y) (ContinuousLinearMap.id ℝ R2) p := by
          simpa using ((hasFDerivAt_id p).add_const v).sub_const y
        have hcomp := (hg1.differentiable one_ne_zero _).hasFDerivAt.comp p hlin
        have hmul := hcomp.mul_const (f y)
        exact hmul.congr_fderiv (by ext w; simp))
  rw [partialDeriv, hres.fderiv]
  have hint_f : Integrable (fun y : R2 ↦ f y • fderiv ℝ g (x + v - y))
      (volume.restrict (Ω : Set R2)) :=
    (hf.norm.const_mul M).mono' hF'_meas (ae_of_all _ fun y ↦ by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  rw [ContinuousLinearMap.integral_apply hint_f (EuclideanSpace.single i (1 : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [partialDeriv, smul_eq_mul, mul_comm]

/-- Exact formula for `partialDeriv i (shiftMollFn u hu v δ hδ) x` using the weak gradient. -/
lemma partialDeriv_shiftMollFn {Ω : Opens R2} (u : W1p volume Ω 1)
    (hu : u ∈ w1p0Submodule volume Ω 1) (v : R2) (δ : ℝ) (hδ : 0 < δ) (x : R2) (i : Fin 2) :
    partialDeriv i (shiftMollFn u hu v δ hδ) x =
      ∫ y in (Ω : Set R2), (stdBump δ hδ).normed volume (x + v - y) * W1p.gradient u y i := by
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (stdBump δ hδ).contDiff_normed (μ := volume)
  have hρ_c : HasCompactSupport ρ := (stdBump δ hδ).hasCompactSupport_normed
  have hfun : shiftMollFn u hu v δ hδ =
      fun p : R2 ↦ ∫ y in (Ω : Set R2), ρ (p + v - y) * W1p.value u y :=
    funext (shiftMollFn_eq_setIntegral u hu v δ hδ)
  rw [hfun, partialDeriv_setIntegral_conv hρ_cd hρ_c (L1.integrable_coeFn (W1p.value u)) v x i]
  let u0 : W1p0 volume Ω 1 := ⟨u, hu⟩
  let uext : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  have hgrad_ext : W1p.gradient uext =ᵐ[volume]
      (Ω : Set R2).indicator (W1p.gradient u) := by
    have h1 := W1p0.gradient_extendByZeroL (le_top : Ω ≤ ⊤) u0
    have h2 := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (subset_univ (Ω : Set R2)) (W1p.gradient u)
    rw [show W1p.gradient uext = _ from h1]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h2
  have hval_ext : W1p.value uext =ᵐ[volume]
      (Ω : Set R2).indicator (W1p.value u) := by
    have h1 := W1p0.value_extendByZeroL (le_top : Ω ≤ ⊤) u0
    have h2 := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (subset_univ (Ω : Set R2)) (W1p.value u)
    rw [show W1p.value uext = _ from h1]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h2
  let ψ : 𝓓((⊤ : Opens R2), ℝ) :=
    ⟨fun y ↦ ρ (x + v - y),
      hρ_cd.comp (contDiff_const.sub contDiff_id),
      hρ_c.comp_homeomorph (Homeomorph.subLeft (x + v)),
      Set.subset_univ _⟩
  have hweak := ((W1p.hasWeakFDerivOn uext).hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ)))
    |>.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hld : ∀ y : R2,
      lineDeriv ℝ (ψ : R2 → ℝ) y (EuclideanSpace.single i (1 : ℝ)) =
        -partialDeriv i ρ (x + v - y) := fun y ↦ by
    have hlin : HasFDerivAt (fun z : R2 ↦ x + v - z) (-ContinuousLinearMap.id ℝ R2) y := by
      simpa only [zero_sub, id_eq] using ((hasFDerivAt_id y).const_sub (x + v))
    have hcomp := ((hρ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero _).hasFDerivAt.comp y hlin
    change lineDeriv ℝ (ρ ∘ fun z : R2 ↦ x + v - z) y (EuclideanSpace.single i (1 : ℝ)) = _
    rw [(hcomp.hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))).lineDeriv]
    simp [partialDeriv]
  have hlhs : ∫ y in (Ω : Set R2), partialDeriv i ρ (x + v - y) * W1p.value u y =
      -∫ y : R2, lineDeriv ℝ (ψ : R2 → ℝ) y (EuclideanSpace.single i (1 : ℝ)) •
        W1p.value uext y := by
    rw [← integral_neg, ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hval_ext] with y hy
    rw [hy, hld y, smul_eq_mul]
    by_cases hmem : y ∈ (Ω : Set R2)
    · simp [indicator_of_mem hmem]
    · simp [indicator_of_notMem hmem]
  have hrhs : -∫ y : R2, ψ y • innerSL ℝ (W1p.gradient uext y) (EuclideanSpace.single i (1 : ℝ)) =
      -∫ y in (Ω : Set R2), ρ (x + v - y) * W1p.gradient u y i := by
    congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ext] with y hy
    rw [hy, smul_eq_mul]
    by_cases hmem : y ∈ (Ω : Set R2)
    · simp only [indicator_of_mem hmem, innerSL_apply_apply, EuclideanSpace.inner_single_right,
        one_mul, starRingEnd_apply, star_trivial]; rfl
    · simp [indicator_of_notMem hmem]
  rw [hlhs, hweak, neg_neg]
  rw [← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [hgrad_ext] with y hy
  rw [hy, smul_eq_mul]
  by_cases hmem : y ∈ (Ω : Set R2)
  · simp only [indicator_of_mem hmem, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      one_mul, starRingEnd_apply, star_trivial]; rfl
  · simp [indicator_of_notMem hmem]

/-- Exact convolution formula for `perpGradFn (shiftMollFn u hu v δ hδ) x`. -/
lemma perpGradFn_shiftMollFn {Ω : Opens R2} (u : W1p volume Ω 1)
    (hu : u ∈ w1p0Submodule volume Ω 1) (v : R2) (δ : ℝ) (hδ : 0 < δ) (x : R2) :
    perpGradFn (shiftMollFn u hu v δ hδ) x =
      ((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Ω : Set R2).indicator (perpGrad Ω u) (y + v))) x := by
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hρ_c : HasCompactSupport ρ := (stdBump δ hδ).hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (stdBump δ hδ).contDiff_normed (μ := volume)
  have hconv_eq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun y : R2 ↦ (Ω : Set R2).indicator (perpGrad Ω u) (y + v))) x =
      ∫ y in (Ω : Set R2), ρ (x + v - y) • perpGrad Ω u y := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [show (∫ q : R2, ρ q • (Ω : Set R2).indicator (perpGrad Ω u) (x - q + v)) =
        ∫ y : R2, ρ (x + v - y) • (Ω : Set R2).indicator (perpGrad Ω u) y by
      rw [← integral_sub_left_eq_self
        (fun y : R2 ↦ ρ (x + v - y) • (Ω : Set R2).indicator (perpGrad Ω u) y) volume (x + v)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [show x + v - (x + v - q) = q by abel, show x + v - q = x - q + v by abel]]
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hmem : y ∈ (Ω : Set R2)
    · simp [indicator_of_mem hmem]
    · simp [indicator_of_notMem hmem]
  rw [hconv_eq]
  have hint : Integrable (fun y : R2 ↦ ρ (x + v - y) • perpGrad Ω u y)
      (volume.restrict (Ω : Set R2)) := by
    obtain ⟨M, hM⟩ := hρ_c.exists_bound_of_continuous hρ_cd.continuous
    refine ((integrableOn_perpGrad Ω u).norm.const_mul (max M 0)).mono' ?_ ?_
    · exact (hρ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        (integrableOn_perpGrad Ω u).aestronglyMeasurable
    · exact ae_of_all _ fun y ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
  ext i
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint
  rw [show (∫ y in (Ω : Set R2), ρ (x + v - y) • perpGrad Ω u y) i =
      ∫ y in (Ω : Set R2), ρ (x + v - y) * perpGrad Ω u y i by
    simpa [smul_eq_mul] using hproj.symm]
  fin_cases i
  · change (perpGradFn (shiftMollFn u hu v δ hδ) x) 0 = _
    rw [perpGradFn_def, mkR2_apply_zero, partialDeriv_shiftMollFn]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      change (stdBump δ hδ).normed volume (x + v - y) * W1p.gradient u y 1 =
        ρ (x + v - y) * (perpGrad Ω u y) 0
      rw [perpGrad_def, perpVec_apply_zero])
  · change (perpGradFn (shiftMollFn u hu v δ hδ) x) 1 = _
    rw [perpGradFn_def, mkR2_apply_one, partialDeriv_shiftMollFn, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      change -((stdBump δ hδ).normed volume (x + v - y) * W1p.gradient u y 0) =
        ρ (x + v - y) * (perpGrad Ω u y) 1
      rw [perpGrad_def, perpVec_apply_one]; ring)

/-- `tsupport (fun y ↦ (stdBump δ hδ).normed volume (c - y)) = closedBall c δ`. -/
lemma tsupport_stdBump_sub_left (δ : ℝ) (hδ : 0 < δ) (c : R2) :
    tsupport (fun y : R2 ↦ (stdBump δ hδ).normed volume (c - y)) = Metric.closedBall c δ := by
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hts : tsupport ρ = Metric.closedBall 0 δ := by
    simpa only [rOut_stdBump] using (stdBump δ hδ).tsupport_normed_eq (μ := volume)
  ext y
  constructor
  · intro hy
    have hmem : c - y ∈ tsupport ρ := by
      rw [tsupport, _root_.mem_closure_iff] at hy ⊢
      intro U hU hmemU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU _ hmemU
      obtain ⟨z, hz, hne⟩ := hy (Metric.ball y r) Metric.isOpen_ball (mem_ball_self hr)
      refine ⟨c - z, hsub ?_, hne⟩
      rw [mem_ball, dist_eq_norm, show (c - z) - (c - y) = y - z by abel, norm_sub_rev]
      exact mem_ball.mp hz
    rw [hts, mem_closedBall, dist_zero_right] at hmem
    rw [mem_closedBall, dist_eq_norm]
    rwa [norm_sub_rev] at hmem
  · intro hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hmem : c - y ∈ tsupport ρ := by
      rw [hts, mem_closedBall, dist_zero_right, norm_sub_rev]; exact hy
    rw [tsupport, _root_.mem_closure_iff] at hmem ⊢
    intro U hU hmemU
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU _ hmemU
    obtain ⟨w, hw, hne⟩ := hmem (Metric.ball (c - y) r) Metric.isOpen_ball (mem_ball_self hr)
    refine ⟨c - w, hsub ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show (c - w) - y = (c - y) - w by abel, norm_sub_rev]
      exact mem_ball.mp hw
    · change (stdBump δ hδ).normed volume (c - (c - w)) ≠ 0
      rw [sub_sub_cancel]
      exact Function.mem_support.mp hne

/-- Exact convolution formula for `td2Classical (shiftMollFn u hu v δ hδ) x` whenever
`closedBall (x + v) δ ⊆ Ω`. -/
lemma td2Classical_shiftMollFn_of_ball_subset {Ω : Opens R2} (u : W1p volume Ω 1)
    (hu : u ∈ w1p0Submodule volume Ω 1)
    {G : Lp R2 1 (volume.restrict (Ω : Set R2))} (hG : HasDistTD2L1 Ω u G)
    (v : R2) (δ : ℝ) (hδ : 0 < δ) {x : R2}
    (hball : Metric.closedBall (x + v) δ ⊆ (Ω : Set R2)) :
    td2Classical (shiftMollFn u hu v δ hδ) x =
      ((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + v))) x := by
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := (stdBump δ hδ).contDiff_normed (μ := volume)
  have hρ_c : HasCompactSupport ρ := (stdBump δ hδ).hasCompactSupport_normed
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨fun y ↦ ρ (x + v - y),
      hρ_cd.comp (contDiff_const.sub contDiff_id),
      hρ_c.comp_homeomorph (Homeomorph.subLeft (x + v)),
      by rw [tsupport_stdBump_sub_left]; exact hball⟩
  have hfun : shiftMollFn u hu v δ hδ =
      fun p : R2 ↦ ∫ y in (Ω : Set R2), ρ (p + v - y) * W1p.value u y :=
    funext (shiftMollFn_eq_setIntegral u hu v δ hδ)
  have hp2 : ∀ j k : Fin 2, partialDeriv2 j k (shiftMollFn u hu v δ hδ) x =
      ∫ y in (Ω : Set R2), partialDeriv2 j k ρ (x + v - y) * W1p.value u y := fun j k ↦ by
    have hp1 : partialDeriv k (shiftMollFn u hu v δ hδ) =
        fun p : R2 ↦ ∫ y in (Ω : Set R2), partialDeriv k ρ (p + v - y) * W1p.value u y :=
      funext fun p ↦ by
        rw [hfun]
        exact partialDeriv_setIntegral_conv hρ_cd hρ_c (L1.integrable_coeFn (W1p.value u)) v p k
    change partialDeriv j (partialDeriv k (shiftMollFn u hu v δ hδ)) x = _
    rw [hp1]
    exact partialDeriv_setIntegral_conv (contDiff_partialDeriv hρ_cd k)
      (hasCompactSupport_partialDeriv hρ_c k) (L1.integrable_coeFn (W1p.value u)) v x j
  have hld2 : ∀ (j k : Fin 2) (y : R2),
      lineDeriv ℝ (fun z : R2 ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single k 1))
        y (EuclideanSpace.single j 1) = partialDeriv2 j k ρ (x + v - y) := fun j k y ↦ by
    have h1 : (fun z : R2 ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single k 1)) =
        fun z : R2 ↦ -partialDeriv k ρ (x + v - z) := funext fun z ↦ by
      have hlin : HasFDerivAt (fun w : R2 ↦ x + v - w) (-ContinuousLinearMap.id ℝ R2) z := by
        simpa only [zero_sub, id_eq] using ((hasFDerivAt_id z).const_sub (x + v))
      have hcomp := ((hρ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
        one_ne_zero _).hasFDerivAt.comp z hlin
      change lineDeriv ℝ (ρ ∘ fun w : R2 ↦ x + v - w) z (EuclideanSpace.single k (1 : ℝ)) = _
      rw [(hcomp.hasLineDerivAt (EuclideanSpace.single k (1 : ℝ))).lineDeriv]
      simp [partialDeriv]
    rw [h1]
    have hlin : HasFDerivAt (fun w : R2 ↦ x + v - w) (-ContinuousLinearMap.id ℝ R2) y := by
      simpa only [zero_sub, id_eq] using ((hasFDerivAt_id y).const_sub (x + v))
    have hcomp := (((contDiff_partialDeriv hρ_cd k).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero _).hasFDerivAt.comp y hlin
    change lineDeriv ℝ (-(partialDeriv k ρ ∘ fun w : R2 ↦ x + v - w)) y
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [(hcomp.neg.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))).lineDeriv]
    simp [partialDeriv2]
  have hconv_eq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + v))) x =
      ∫ y in (Ω : Set R2), ρ (x + v - y) • G y := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [show (∫ q : R2, ρ q • (Ω : Set R2).indicator (G : R2 → R2) (x - q + v)) =
        ∫ y : R2, ρ (x + v - y) • (Ω : Set R2).indicator (G : R2 → R2) y by
      rw [← integral_sub_left_eq_self
        (fun y : R2 ↦ ρ (x + v - y) • (Ω : Set R2).indicator (G : R2 → R2) y) volume (x + v)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [show x + v - (x + v - q) = q by abel, show x + v - q = x - q + v by abel]]
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hmem : y ∈ (Ω : Set R2)
    · simp [indicator_of_mem hmem]
    · simp [indicator_of_notMem hmem]
  rw [hconv_eq]
  have hint_G : Integrable (fun y : R2 ↦ ρ (x + v - y) • G y)
      (volume.restrict (Ω : Set R2)) := by
    obtain ⟨M, hM⟩ := hρ_c.exists_bound_of_continuous hρ_cd.continuous
    refine ((L1.integrable_coeFn G).norm.const_mul (max M 0)).mono' ?_ ?_
    · exact (hρ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        (L1.integrable_coeFn G).aestronglyMeasurable
    · exact ae_of_all _ fun y ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
  ext i
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint_G
  rw [show (∫ y in (Ω : Set R2), ρ (x + v - y) • G y) i =
      ∫ y in (Ω : Set R2), ψ y * (G y i) by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ y in (Ω : Set R2), ρ (x + v - y) • G y) = _
    rw [← hproj]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [map_smul, smul_eq_mul]; rfl)]
  have hi_pd : ∀ j k : Fin 2, IntegrableOn (fun y : R2 ↦ partialDeriv2 j k ρ (x + v - y) *
      W1p.value u y) (Ω : Set R2) volume := fun j k ↦ by
    obtain ⟨M, hM⟩ := (hasCompactSupport_partialDeriv2 hρ_c j k).exists_bound_of_continuous
      (contDiff_partialDeriv2 hρ_cd j k).continuous
    refine ((L1.integrable_coeFn (W1p.value u)).norm.const_mul (max M 0)).mono' ?_ ?_
    · exact ((contDiff_partialDeriv2 hρ_cd j k).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (L1.integrable_coeFn (W1p.value u)).aestronglyMeasurable
    · exact ae_of_all _ fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
  fin_cases i
  · change (td2Classical (shiftMollFn u hu v δ hδ) x) 0 =
      ∫ y in (Ω : Set R2), ψ y * G y 0
    rw [td2Classical, mkR2_apply_zero, hp2 0 1, ← hG.1 ψ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [td2Test0, hld2 0 1 y]; ring
  · change (td2Classical (shiftMollFn u hu v δ hδ) x) 1 =
      ∫ y in (Ω : Set R2), ψ y * G y 1
    rw [td2Classical, mkR2_apply_one, hp2 0 0, hp2 1 1, ← hG.2 ψ,
      ← integral_sub (hi_pd 0 0) (hi_pd 1 1)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [td2Test1, hld2 0 0 y, hld2 1 1 y]; ring

/-! ### 2. Smooth Global Cutoff Multiplication `smoothSMul` -/

/-- Multiply `u ∈ W^{1,1}(Ω)` by a smooth compactly supported global test function `χ ∈ 𝓓(⊤, ℝ)`. -/
def smoothSMul {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ)) (u : W1p volume Ω 1) : W1p volume Ω 1 :=
  let h := exists_testFunction_bound χ
  W1p.contDiffSMul (χ : R2 → ℝ) χ.contDiff h.choose_spec.1
    (fun x _ ↦ h.choose_spec.2.1 x) (fun x _ ↦ h.choose_spec.2.2 x) u

lemma value_smoothSMul_ae {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ)) (u : W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2), W1p.value (smoothSMul χ u) x = χ x * W1p.value u x := by
  have := W1p.value_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 1)
    χ.contDiff (exists_testFunction_bound χ).choose_spec.1
    (fun x _ ↦ (exists_testFunction_bound χ).choose_spec.2.1 x)
    (fun x _ ↦ (exists_testFunction_bound χ).choose_spec.2.2 x) u
  simpa only [smoothSMul, smul_eq_mul] using this

lemma gradient_smoothSMul_ae {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ)) (u : W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      W1p.gradient (smoothSMul χ u) x =
        χ x • W1p.gradient u x + W1p.value u x • ∇ (χ : R2 → ℝ) x :=
  W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 1)
    χ.contDiff (exists_testFunction_bound χ).choose_spec.1
    (fun x _ ↦ (exists_testFunction_bound χ).choose_spec.2.1 x)
    (fun x _ ↦ (exists_testFunction_bound χ).choose_spec.2.2 x) u

/-- `smoothSMul χ` preserves `W^{1,1}_0(Ω)`. -/
lemma smoothSMul_mem_w1p0 {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ))
    {u : W1p volume Ω 1} (hu : u ∈ w1p0Submodule volume Ω 1) :
    smoothSMul χ u ∈ w1p0Submodule volume Ω 1 :=
  W1p.contDiffSMul_mem_w1p0Submodule χ.contDiff (exists_testFunction_bound χ).choose_spec.1
    (fun x _ ↦ (exists_testFunction_bound χ).choose_spec.2.1 x)
    (fun x _ ↦ (exists_testFunction_bound χ).choose_spec.2.2 x) hu

/-- `TD²`-remainder of multiplying `u ∈ W^{1,1}(Ω)` by a smooth cutoff `χ ∈ 𝓓(⊤, ℝ)`. -/
@[expose]
def td2RemTop {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ)) (u : W1p volume Ω 1) (x : R2) : R2 :=
  mkR2
    (2 * partialDeriv 0 (χ : R2 → ℝ) x * W1p.gradient u x 1 +
      2 * partialDeriv 1 (χ : R2 → ℝ) x * W1p.gradient u x 0 +
      2 * partialDeriv2 0 1 (χ : R2 → ℝ) x * W1p.value u x)
    (2 * partialDeriv 0 (χ : R2 → ℝ) x * W1p.gradient u x 0 -
      2 * partialDeriv 1 (χ : R2 → ℝ) x * W1p.gradient u x 1 +
      (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x) * W1p.value u x)

/-- Product rule for distributional `TD²` against a global smooth cutoff `χ ∈ 𝓓(⊤, ℝ)`. -/
lemma exists_hasDistTD2L1_smoothSMul {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ))
    {u : W1p volume Ω 1} {G : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hG : HasDistTD2L1 Ω u G) :
    ∃ Gu : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω (smoothSMul χ u) Gu ∧
      (Gu : R2 → R2) =ᵐ[volume.restrict (Ω : Set R2)]
        fun x ↦ χ x • G x + td2RemTop χ u x := by
  obtain ⟨Mχ, hMχnn, hMχ, _⟩ := exists_testFunction_bound χ
  obtain ⟨M0, hM0nn, hM0⟩ := partialDeriv_bounded_test χ 0
  obtain ⟨M1, hM1nn, hM1⟩ := partialDeriv_bounded_test χ 1
  obtain ⟨M01, hM01nn, hM01⟩ := partialDeriv2_bounded_test χ 0 1
  obtain ⟨M00, hM00nn, hM00⟩ := partialDeriv2_bounded_test χ 0 0
  obtain ⟨M11, hM11nn, hM11⟩ := partialDeriv2_bounded_test χ 1 1
  let gu_fn : R2 → R2 := fun x ↦ χ x • G x + td2RemTop χ u x
  have hgu_int : IntegrableOn gu_fn (Ω : Set R2) volume := by
    have h1 : IntegrableOn (fun x ↦ χ x • G x) (Ω : Set R2) volume :=
      ((L1.integrable_coeFn G).norm.const_mul Mχ).mono'
        (χ.continuous.aestronglyMeasurable.smul (L1.integrable_coeFn G).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMχ x) (norm_nonneg _))
    have hpd_c : ∀ i : Fin 2, Continuous (partialDeriv i (χ : R2 → ℝ)) := fun i ↦
      (contDiff_partialDeriv χ.contDiff i).continuous
    have hpd2_c : ∀ i j : Fin 2, Continuous (partialDeriv2 i j (χ : R2 → ℝ)) := fun i j ↦
      (contDiff_partialDeriv2 χ.contDiff i j).continuous
    have hcoord_i : ∀ i : Fin 2, IntegrableOn (fun x ↦ W1p.gradient u x i) (Ω : Set R2) volume :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (L1.integrable_coeFn (W1p.gradient u))
    have hmul_c : ∀ {a b : R2 → ℝ} {Ma : ℝ}, Continuous a → 0 ≤ Ma → (∀ x, |a x| ≤ Ma) →
        IntegrableOn b (Ω : Set R2) volume → IntegrableOn (fun x ↦ a x * b x) (Ω : Set R2) volume :=
      fun {a b Ma} ha _ hMa hb ↦ (hb.norm.const_mul Ma).mono'
        (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _))
    have hu_i : IntegrableOn (W1p.value u) (Ω : Set R2) volume := L1.integrable_coeFn (W1p.value u)
    have hr0 : IntegrableOn (fun x ↦ td2RemTop χ u x 0) (Ω : Set R2) volume := by
      have ha := (hmul_c (hpd_c 0) hM0nn hM0 (hcoord_i 1)).const_mul 2
      have hb := (hmul_c (hpd_c 1) hM1nn hM1 (hcoord_i 0)).const_mul 2
      have hc := (hmul_c (hpd2_c 0 1) hM01nn hM01 hu_i).const_mul 2
      exact ((ha.add hb).add hc).congr (ae_of_all _ fun x ↦ by simp [td2RemTop]; ring)
    have hr1 : IntegrableOn (fun x ↦ td2RemTop χ u x 1) (Ω : Set R2) volume := by
      have ha := (hmul_c (hpd_c 0) hM0nn hM0 (hcoord_i 0)).const_mul 2
      have hb := (hmul_c (hpd_c 1) hM1nn hM1 (hcoord_i 1)).const_mul 2
      have hc := hmul_c ((hpd2_c 0 0).sub (hpd2_c 1 1)) (add_nonneg hM00nn hM11nn)
        (fun x ↦ (abs_sub _ _).trans (add_le_add (hM00 x) (hM11 x))) hu_i
      exact ((ha.sub hb).add hc).congr (ae_of_all _ fun x ↦ by simp [td2RemTop]; ring)
    have h2 : IntegrableOn (td2RemTop χ u) (Ω : Set R2) volume := by
      have heq : td2RemTop χ u = fun x ↦
          td2RemTop χ u x 0 • EuclideanSpace.single 0 (1 : ℝ) +
          td2RemTop χ u x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
        funext x; ext i; fin_cases i <;> simp
      rw [heq]
      exact (hr0.smul_const _).add (hr1.smul_const _)
    exact h1.add h2
  have hgu_lp : MemLp gu_fn 1 (volume.restrict (Ω : Set R2)) := memLp_one_iff_integrable.mpr hgu_int
  let Gu : Lp R2 1 (volume.restrict (Ω : Set R2)) := hgu_lp.toLp gu_fn
  refine ⟨Gu, ?_, hgu_lp.coeFn_toLp⟩
  -- Helper: weak derivative IBP `∫_Ω u * ∂_i η = -∫_Ω η * (∇u)_i` for `η ∈ 𝓓(Ω, ℝ)`
  have hweak_i : ∀ (η : 𝓓(Ω, ℝ)) (i : Fin 2),
      ∫ x in (Ω : Set R2), W1p.value u x * partialDeriv i (η : R2 → ℝ) x =
        -∫ x in (Ω : Set R2), η x * W1p.gradient u x i := fun η i ↦ by
    have hw := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ)))
      |>.integral_lineDeriv_smul_eq_neg_integral_smul η
    have hl : ∫ x in (Ω : Set R2), W1p.value u x * partialDeriv i (η : R2 → ℝ) x =
        ∫ x : R2, lineDeriv ℝ (η : R2 → ℝ) x (EuclideanSpace.single i (1 : ℝ)) •
          W1p.value u x := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hld_x : lineDeriv ℝ (η : R2 → ℝ) x (EuclideanSpace.single i (1 : ℝ)) =
          partialDeriv i (η : R2 → ℝ) x := by
        rw [((η.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero x).lineDeriv_eq_fderiv]; rfl
      by_cases hx : x ∈ (Ω : Set R2)
      · simp [indicator_of_mem hx, hld_x, smul_eq_mul, mul_comm]
      · have hnot : x ∉ tsupport (η : R2 → ℝ) := fun ht ↦ hx (η.tsupport_subset ht)
        have hev : (η : R2 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have h0 : partialDeriv i (η : R2 → ℝ) x = 0 := by simp [partialDeriv, hev.fderiv_eq]
        simp [indicator_of_notMem hx, hld_x, h0]
    rw [hl, hw]
    congr 1
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set R2)
    · simp [indicator_of_mem hx, smul_eq_mul, innerSL_apply_apply,
        EuclideanSpace.inner_single_right]
    · have hnot : x ∉ tsupport (η : R2 → ℝ) := fun ht ↦ hx (η.tsupport_subset ht)
      simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot]
  have htest_prod : ∀ (θ : 𝓓(Ω, ℝ)), ∃ χθ : 𝓓(Ω, ℝ), ∀ x, χθ x = χ x * θ x := fun θ ↦
    ⟨⟨fun x ↦ χ x * θ x, χ.contDiff.mul θ.contDiff, θ.hasCompactSupport.mul_left,
      (tsupport_mul_subset_right (f := (χ : R2 → ℝ)) (g := (θ : R2 → ℝ))).trans θ.tsupport_subset⟩,
      fun _ ↦ rfl⟩
  have htest_pd : ∀ (θ : 𝓓(Ω, ℝ)) (k : Fin 2), ∃ η : 𝓓(Ω, ℝ),
      ∀ x, η x = θ x * partialDeriv k (χ : R2 → ℝ) x := fun θ k ↦
    ⟨⟨fun x ↦ θ x * partialDeriv k (χ : R2 → ℝ) x,
      θ.contDiff.mul (contDiff_partialDeriv χ.contDiff k),
      θ.hasCompactSupport.mul_right,
      (tsupport_mul_subset_left (f := (θ : R2 → ℝ))
        (g := partialDeriv k (χ : R2 → ℝ))).trans θ.tsupport_subset⟩,
      fun _ ↦ rfl⟩
  have hld_eq : ∀ (f : 𝓓(Ω, ℝ)) (j k : Fin 2) (x : R2),
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (f : R2 → ℝ) y (EuclideanSpace.single k 1))
        x (EuclideanSpace.single j 1) = partialDeriv2 j k (f : R2 → ℝ) x := fun f j k x ↦ by
    have h1 : (fun y ↦ lineDeriv ℝ (f : R2 → ℝ) y (EuclideanSpace.single k 1)) =
        partialDeriv k (f : R2 → ℝ) := funext fun y ↦ by
      rw [((f.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
        one_ne_zero y).lineDeriv_eq_fderiv]; rfl
    rw [h1, (((contDiff_partialDeriv f.contDiff k).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero x).lineDeriv_eq_fderiv]; rfl
  have hpd_mul : ∀ (a b : R2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) a → ContDiff ℝ (⊤ : ℕ∞) b →
      ∀ (k : Fin 2) (x : R2),
      partialDeriv k (fun y ↦ a y * b y) x =
        partialDeriv k a x * b x + a x * partialDeriv k b x := fun a b ha hb k x ↦ by
    have hda := (ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
    have hdb := (hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
    change fderiv ℝ (a * b) x (EuclideanSpace.single k 1) = _
    rw [(hda.hasFDerivAt.mul hdb.hasFDerivAt).fderiv]
    simp only [partialDeriv, add_apply, smul_apply, smul_eq_mul]; ring
  have hpd2_mul : ∀ (a b : R2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) a → ContDiff ℝ (⊤ : ℕ∞) b →
      ∀ (j k : Fin 2) (x : R2),
      partialDeriv2 j k (fun y ↦ a y * b y) x =
        partialDeriv2 j k a x * b x + partialDeriv k a x * partialDeriv j b x +
        partialDeriv j a x * partialDeriv k b x + a x * partialDeriv2 j k b x :=
    fun a b ha hb j k x ↦ by
      have h1 : partialDeriv k (fun y ↦ a y * b y) =
          fun y ↦ partialDeriv k a y * b y + a y * partialDeriv k b y :=
        funext (hpd_mul a b ha hb k)
      have hda := ((contDiff_partialDeriv ha k).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
      have hdb := (hb.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
      have hda' := (ha.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
      have hdb' := ((contDiff_partialDeriv hb k).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
      have hadd := ((hda.hasFDerivAt.mul hdb.hasFDerivAt).add
        (hda'.hasFDerivAt.mul hdb'.hasFDerivAt)).fderiv
      change fderiv ℝ (partialDeriv k (fun y ↦ a y * b y)) x (EuclideanSpace.single j 1) = _
      rw [h1]
      change fderiv ℝ (partialDeriv k a * b + a * partialDeriv k b) x
        (EuclideanSpace.single j 1) = _
      rw [hadd]
      simp only [partialDeriv, partialDeriv2, add_apply, smul_apply, smul_eq_mul]
      ring
  have hint_u_c : ∀ {a : R2 → ℝ}, Continuous a → HasCompactSupport a →
      IntegrableOn (fun x ↦ W1p.value u x * a x) (Ω : Set R2) volume := fun ha hac ↦ by
    obtain ⟨M, hM⟩ := hac.exists_bound_of_continuous ha
    exact ((L1.integrable_coeFn (W1p.value u)).norm.const_mul (max M 0)).mono'
      ((L1.integrable_coeFn (W1p.value u)).aestronglyMeasurable.mul ha.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
  have hint_g_c : ∀ {a : R2 → ℝ} (i : Fin 2), Continuous a → HasCompactSupport a →
      IntegrableOn (fun x ↦ a x * W1p.gradient u x i) (Ω : Set R2) volume := fun i ha hac ↦ by
    obtain ⟨M, hM⟩ := hac.exists_bound_of_continuous ha
    have hgi : IntegrableOn (fun x ↦ W1p.gradient u x i) (Ω : Set R2) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn (W1p.gradient u))
    exact (hgi.norm.const_mul (max M 0)).mono'
      (ha.aestronglyMeasurable.mul hgi.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
  have hint_G_c : ∀ {a : R2 → ℝ} (i : Fin 2), Continuous a → HasCompactSupport a →
      IntegrableOn (fun x ↦ a x * G x i) (Ω : Set R2) volume := fun i ha hac ↦ by
    obtain ⟨M, hM⟩ := hac.exists_bound_of_continuous ha
    have hGi : IntegrableOn (fun x ↦ G x i) (Ω : Set R2) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn G)
    exact (hGi.norm.const_mul (max M 0)).mono'
      (ha.aestronglyMeasurable.mul hGi.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
  constructor
  · intro θ
    obtain ⟨χθ, hχθ⟩ := htest_prod θ
    obtain ⟨η0, hη0⟩ := htest_pd θ 0
    obtain ⟨η1, hη1⟩ := htest_pd θ 1
    have h_l : ∫ x in (Ω : Set R2), W1p.value (smoothSMul χ u) x * td2Test0 Ω θ x =
        ∫ x in (Ω : Set R2), W1p.value u x * (χ x * (2 * partialDeriv2 0 1 (θ : R2 → ℝ) x)) := by
      refine integral_congr_ae ?_
      filter_upwards [value_smoothSMul_ae χ u] with x hx
      rw [hx]; simp only [td2Test0, hld_eq θ 0 1 x]; ring
    have h_id : ∀ x : R2, χ x * (2 * partialDeriv2 0 1 (θ : R2 → ℝ) x) =
        2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x -
        2 * partialDeriv 1 (η0 : R2 → ℝ) x -
        2 * partialDeriv 0 (η1 : R2 → ℝ) x +
        2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x) := fun x ↦ by
      have h1 : (χθ : R2 → ℝ) = fun y ↦ χ y * θ y := funext hχθ
      have h2 : (η0 : R2 → ℝ) = fun y ↦ θ y * partialDeriv 0 (χ : R2 → ℝ) y := funext hη0
      have h3 : (η1 : R2 → ℝ) = fun y ↦ θ y * partialDeriv 1 (χ : R2 → ℝ) y := funext hη1
      rw [h1, h2, h3, hpd2_mul _ _ χ.contDiff θ.contDiff 0 1 x,
        hpd_mul _ _ θ.contDiff (contDiff_partialDeriv χ.contDiff 0) 1 x,
        hpd_mul _ _ θ.contDiff (contDiff_partialDeriv χ.contDiff 1) 0 x]
      have hsym : partialDeriv2 1 0 (χ : R2 → ℝ) x = partialDeriv2 0 1 (χ : R2 → ℝ) x := by
        have hχ2 : ContDiffAt ℝ (2 : ℕ∞ω) (χ : R2 → ℝ) x :=
          (χ.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
        have hs := ContDiffAt.isSymmSndFDerivAt hχ2
          (by simp [minSmoothness_of_isRCLikeNormedField])
        have hfd : DifferentiableAt ℝ (fderiv ℝ (χ : R2 → ℝ)) x :=
          ((χ.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right
            (m := 1) (by norm_num)).differentiable one_ne_zero x
        have hc : ∀ a b : Fin 2, partialDeriv2 a b (χ : R2 → ℝ) x =
            fderiv ℝ (fderiv ℝ (χ : R2 → ℝ)) x (EuclideanSpace.single a 1)
              (EuclideanSpace.single b 1) := fun a b ↦ by
          have := ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt).comp x hfd.hasFDerivAt
          have hf_eq : partialDeriv b (χ : R2 → ℝ) =
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘
                fderiv ℝ (χ : R2 → ℝ) := rfl
          change fderiv ℝ (partialDeriv b (χ : R2 → ℝ)) x (EuclideanSpace.single a 1) = _
          rw [hf_eq, this.fderiv]; rfl
        rw [hc 1 0, hc 0 1]; exact hs.eq _ _
      rw [show partialDeriv 0 (partialDeriv 1 (χ : R2 → ℝ)) x =
        partialDeriv2 0 1 (χ : R2 → ℝ) x from rfl,
        show partialDeriv 1 (partialDeriv 0 (χ : R2 → ℝ)) x =
          partialDeriv2 1 0 (χ : R2 → ℝ) x from rfl, hsym]
      ring
    have hA : ∫ x in (Ω : Set R2), W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x) =
        ∫ x in (Ω : Set R2), θ x * (χ x * G x 0) := by
      have h1 := hG.1 χθ
      have h1l : ∫ x in (Ω : Set R2), W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x) =
          ∫ x in (Ω : Set R2), W1p.value u x * td2Test0 Ω χθ x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by simp only [td2Test0, hld_eq χθ 0 1 x])
      rw [h1l, h1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hχθ x]; ring)
    have hB := hweak_i η0 1
    have hC := hweak_i η1 0
    have h_r : ∫ x in (Ω : Set R2), θ x * Gu x 0 =
        ∫ x in (Ω : Set R2), θ x * (χ x * G x 0 + td2RemTop χ u x 0) := by
      refine integral_congr_ae ?_
      filter_upwards [hgu_lp.coeFn_toLp] with x hx
      rw [hx]; rfl
    have hIA := hint_u_c (continuous_const.mul (contDiff_partialDeriv2 χθ.contDiff 0 1).continuous)
      (hasCompactSupport_partialDeriv2 χθ.hasCompactSupport 0 1 |>.comp_left (mul_zero 2))
    have hIB := hint_u_c (continuous_const.mul (contDiff_partialDeriv η0.contDiff 1).continuous)
      (hasCompactSupport_partialDeriv η0.hasCompactSupport 1 |>.comp_left (mul_zero 2))
    have hIC := hint_u_c (continuous_const.mul (contDiff_partialDeriv η1.contDiff 0).continuous)
      (hasCompactSupport_partialDeriv η1.hasCompactSupport 0 |>.comp_left (mul_zero 2))
    have hID := hint_u_c (continuous_const.mul
      (θ.continuous.mul (contDiff_partialDeriv2 χ.contDiff 0 1).continuous))
      ((θ.hasCompactSupport.mul_right).comp_left (mul_zero 2))
    have hI0 := hint_G_c 0 (θ.continuous.mul χ.continuous) θ.hasCompactSupport.mul_right
    have hI1 := hint_g_c 1 (continuous_const.mul (θ.continuous.mul
      (contDiff_partialDeriv χ.contDiff 0).continuous))
      ((θ.hasCompactSupport.mul_right).comp_left (mul_zero 2))
    have hI2 := hint_g_c 0 (continuous_const.mul (θ.continuous.mul
      (contDiff_partialDeriv χ.contDiff 1).continuous))
      ((θ.hasCompactSupport.mul_right).comp_left (mul_zero 2))
    have hI3 := hint_u_c (continuous_const.mul
      (θ.continuous.mul (contDiff_partialDeriv2 χ.contDiff 0 1).continuous))
      ((θ.hasCompactSupport.mul_right).comp_left (mul_zero 2))
    rw [h_l, h_r]
    have hl_split : ∫ x in (Ω : Set R2), W1p.value u x *
          (χ x * (2 * partialDeriv2 0 1 (θ : R2 → ℝ) x)) =
        (∫ x in (Ω : Set R2), W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x)) -
        2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 1 (η0 : R2 → ℝ) x) -
        2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 0 (η1 : R2 → ℝ) x) +
        (∫ x in (Ω : Set R2), W1p.value u x *
          (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) := by
      have hsub1 : (∫ x in (Ω : Set R2), W1p.value u x *
            (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x - 2 * partialDeriv 1 (η0 : R2 → ℝ) x -
              2 * partialDeriv 0 (η1 : R2 → ℝ) x +
              2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) =
          (∫ x in (Ω : Set R2), W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x)) -
          2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 1 (η0 : R2 → ℝ) x) -
          2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 0 (η1 : R2 → ℝ) x) +
          (∫ x in (Ω : Set R2), W1p.value u x *
            (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) := by
        rw [show (fun x ↦ W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x -
              2 * partialDeriv 1 (η0 : R2 → ℝ) x - 2 * partialDeriv 0 (η1 : R2 → ℝ) x +
              2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) =
            fun x ↦ ((W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 1 (η0 : R2 → ℝ) x)) -
              W1p.value u x * (2 * partialDeriv 0 (η1 : R2 → ℝ) x)) +
              W1p.value u x * (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x)) by
          funext x; ring]
        have hIA' : IntegrableOn (fun x ↦ W1p.value u x *
            (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x)) (Ω : Set R2) volume := hIA
        have hIB' : IntegrableOn (fun x ↦ W1p.value u x *
            (2 * partialDeriv 1 (η0 : R2 → ℝ) x)) (Ω : Set R2) volume := hIB
        have hIC' : IntegrableOn (fun x ↦ W1p.value u x *
            (2 * partialDeriv 0 (η1 : R2 → ℝ) x)) (Ω : Set R2) volume := hIC
        have hID' : IntegrableOn (fun x ↦ W1p.value u x *
            (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) (Ω : Set R2) volume := hID
        rw [integral_add (f := fun x ↦ W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 1 (η0 : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 0 (η1 : R2 → ℝ) x))
            (g := fun x ↦ W1p.value u x * (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x)))
            ((hIA'.sub hIB').sub hIC') hID']
        rw [integral_sub (f := fun x ↦ W1p.value u x * (2 * partialDeriv2 0 1 (χθ : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 1 (η0 : R2 → ℝ) x))
            (g := fun x ↦ W1p.value u x * (2 * partialDeriv 0 (η1 : R2 → ℝ) x))
            (hIA'.sub hIB') hIC']
        rw [integral_sub hIA' hIB']
        congr 1
        · congr 1
          · congr 1
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          · rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      exact (integral_congr_ae (ae_of_all _ fun x ↦ by rw [h_id x])).trans hsub1
    have hr_split : ∫ x in (Ω : Set R2), θ x * (χ x * G x 0 + td2RemTop χ u x 0) =
        (∫ x in (Ω : Set R2), θ x * (χ x * G x 0)) +
        2 * (∫ x in (Ω : Set R2), η0 x * W1p.gradient u x 1) +
        2 * (∫ x in (Ω : Set R2), η1 x * W1p.gradient u x 0) +
        (∫ x in (Ω : Set R2), W1p.value u x *
          (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) := by
      rw [show (fun x ↦ θ x * (χ x * G x 0 + td2RemTop χ u x 0)) =
          fun x ↦ (((θ x * χ x) * G x 0 +
            (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) * W1p.gradient u x 1) +
            (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) * W1p.gradient u x 0) +
            W1p.value u x * (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x)) by
        funext x; simp only [td2RemTop, mkR2_apply_zero]; ring]
      have hIa : IntegrableOn (fun x ↦ (θ x * χ x) * G x 0) (Ω : Set R2) volume := hI0
      have hIb : IntegrableOn (fun x ↦ (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) *
          W1p.gradient u x 1) (Ω : Set R2) volume := hI1
      have hIc : IntegrableOn (fun x ↦ (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) *
          W1p.gradient u x 0) (Ω : Set R2) volume := hI2
      have hId : IntegrableOn (fun x ↦ W1p.value u x *
          (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x))) (Ω : Set R2) volume := hI3
      rw [integral_add (f := fun x ↦ (θ x * χ x) * G x 0 +
            (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) * W1p.gradient u x 1 +
            (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) * W1p.gradient u x 0)
          (g := fun x ↦ W1p.value u x *
            (2 * (θ x * partialDeriv2 0 1 (χ : R2 → ℝ) x)))
          ((hIa.add hIb).add hIc) hId]
      rw [integral_add (f := fun x ↦ (θ x * χ x) * G x 0 +
            (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) * W1p.gradient u x 1)
          (g := fun x ↦ (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) * W1p.gradient u x 0)
          (hIa.add hIb) hIc]
      rw [integral_add hIa hIb]
      congr 1
      · congr 1
        · congr 1
          · exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          · rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hη0 x]; ring)
        · rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hη1 x]; ring)
    rw [hl_split, hr_split, hA, hB, hC]; ring
  · intro θ
    obtain ⟨χθ, hχθ⟩ := htest_prod θ
    obtain ⟨η0, hη0⟩ := htest_pd θ 0
    obtain ⟨η1, hη1⟩ := htest_pd θ 1
    have h_l : ∫ x in (Ω : Set R2), W1p.value (smoothSMul χ u) x * td2Test1 Ω θ x =
        ∫ x in (Ω : Set R2), W1p.value u x *
          (χ x * (partialDeriv2 0 0 (θ : R2 → ℝ) x - partialDeriv2 1 1 (θ : R2 → ℝ) x)) := by
      refine integral_congr_ae ?_
      filter_upwards [value_smoothSMul_ae χ u] with x hx
      rw [hx]; simp only [td2Test1, hld_eq θ 0 0 x, hld_eq θ 1 1 x]; ring
    have h_id : ∀ x : R2,
        χ x * (partialDeriv2 0 0 (θ : R2 → ℝ) x - partialDeriv2 1 1 (θ : R2 → ℝ) x) =
        (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) -
        2 * partialDeriv 0 (η0 : R2 → ℝ) x +
        2 * partialDeriv 1 (η1 : R2 → ℝ) x +
        θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x) := fun x ↦ by
      have h1 : (χθ : R2 → ℝ) = fun y ↦ χ y * θ y := funext hχθ
      have h2 : (η0 : R2 → ℝ) = fun y ↦ θ y * partialDeriv 0 (χ : R2 → ℝ) y := funext hη0
      have h3 : (η1 : R2 → ℝ) = fun y ↦ θ y * partialDeriv 1 (χ : R2 → ℝ) y := funext hη1
      rw [h1, h2, h3, hpd2_mul _ _ χ.contDiff θ.contDiff 0 0 x,
        hpd2_mul _ _ χ.contDiff θ.contDiff 1 1 x,
        hpd_mul _ _ θ.contDiff (contDiff_partialDeriv χ.contDiff 0) 0 x,
        hpd_mul _ _ θ.contDiff (contDiff_partialDeriv χ.contDiff 1) 1 x]
      simp only [partialDeriv2, partialDeriv]; ring
    have hA : ∫ x in (Ω : Set R2), W1p.value u x *
          (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) =
        ∫ x in (Ω : Set R2), θ x * (χ x * G x 1) := by
      have h1 := hG.2 χθ
      have h1l : ∫ x in (Ω : Set R2), W1p.value u x *
            (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) =
          ∫ x in (Ω : Set R2), W1p.value u x * td2Test1 Ω χθ x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [td2Test1, hld_eq χθ 0 0 x, hld_eq χθ 1 1 x])
      rw [h1l, h1]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hχθ x]; ring)
    have hB := hweak_i η0 0
    have hC := hweak_i η1 1
    have h_r : ∫ x in (Ω : Set R2), θ x * Gu x 1 =
        ∫ x in (Ω : Set R2), θ x * (χ x * G x 1 + td2RemTop χ u x 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hgu_lp.coeFn_toLp] with x hx
      rw [hx]; rfl
    have hIA := hint_u_c ((contDiff_partialDeriv2 χθ.contDiff 0 0).continuous.sub
      (contDiff_partialDeriv2 χθ.contDiff 1 1).continuous)
      ((hasCompactSupport_partialDeriv2 χθ.hasCompactSupport 0 0).sub
        (hasCompactSupport_partialDeriv2 χθ.hasCompactSupport 1 1))
    have hIB := hint_u_c (continuous_const.mul (contDiff_partialDeriv η0.contDiff 0).continuous)
      (hasCompactSupport_partialDeriv η0.hasCompactSupport 0 |>.comp_left (mul_zero 2))
    have hIC := hint_u_c (continuous_const.mul (contDiff_partialDeriv η1.contDiff 1).continuous)
      (hasCompactSupport_partialDeriv η1.hasCompactSupport 1 |>.comp_left (mul_zero 2))
    have hID := hint_u_c (θ.continuous.mul ((contDiff_partialDeriv2 χ.contDiff 0 0).continuous.sub
      (contDiff_partialDeriv2 χ.contDiff 1 1).continuous))
      (θ.hasCompactSupport.mul_right)
    have hI0 := hint_G_c 1 (θ.continuous.mul χ.continuous) θ.hasCompactSupport.mul_right
    have hI1 := hint_g_c 0 (continuous_const.mul (θ.continuous.mul
      (contDiff_partialDeriv χ.contDiff 0).continuous))
      ((θ.hasCompactSupport.mul_right).comp_left (mul_zero 2))
    have hI2 := hint_g_c 1 (continuous_const.mul (θ.continuous.mul
      (contDiff_partialDeriv χ.contDiff 1).continuous))
      ((θ.hasCompactSupport.mul_right).comp_left (mul_zero 2))
    rw [h_l, h_r]
    have hl_split : ∫ x in (Ω : Set R2), W1p.value u x *
          (χ x * (partialDeriv2 0 0 (θ : R2 → ℝ) x - partialDeriv2 1 1 (θ : R2 → ℝ) x)) =
        (∫ x in (Ω : Set R2), W1p.value u x *
          (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x)) -
        2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 0 (η0 : R2 → ℝ) x) +
        2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 1 (η1 : R2 → ℝ) x) +
        (∫ x in (Ω : Set R2), W1p.value u x *
          (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x))) := by
      have hsub1 : (∫ x in (Ω : Set R2), W1p.value u x *
            ((partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) -
              2 * partialDeriv 0 (η0 : R2 → ℝ) x + 2 * partialDeriv 1 (η1 : R2 → ℝ) x +
              θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x))) =
          (∫ x in (Ω : Set R2), W1p.value u x *
            (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x)) -
          2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 0 (η0 : R2 → ℝ) x) +
          2 * (∫ x in (Ω : Set R2), W1p.value u x * partialDeriv 1 (η1 : R2 → ℝ) x) +
          (∫ x in (Ω : Set R2), W1p.value u x *
            (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x))) := by
        rw [show (fun x ↦ W1p.value u x *
              ((partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) -
                2 * partialDeriv 0 (η0 : R2 → ℝ) x + 2 * partialDeriv 1 (η1 : R2 → ℝ) x +
                θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x))) =
            fun x ↦ ((W1p.value u x *
              (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 0 (η0 : R2 → ℝ) x)) +
              W1p.value u x * (2 * partialDeriv 1 (η1 : R2 → ℝ) x)) +
              W1p.value u x *
                (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x)) by
          funext x; ring]
        have hIA' : IntegrableOn (fun x ↦ W1p.value u x *
            (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x))
            (Ω : Set R2) volume := hIA
        have hIB' : IntegrableOn (fun x ↦ W1p.value u x *
            (2 * partialDeriv 0 (η0 : R2 → ℝ) x)) (Ω : Set R2) volume := hIB
        have hIC' : IntegrableOn (fun x ↦ W1p.value u x *
            (2 * partialDeriv 1 (η1 : R2 → ℝ) x)) (Ω : Set R2) volume := hIC
        have hID' : IntegrableOn (fun x ↦ W1p.value u x *
            (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x)))
            (Ω : Set R2) volume := hID
        rw [integral_add (f := fun x ↦ (W1p.value u x *
              (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 0 (η0 : R2 → ℝ) x)) +
              W1p.value u x * (2 * partialDeriv 1 (η1 : R2 → ℝ) x))
            (g := fun x ↦ W1p.value u x *
              (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x)))
            ((hIA'.sub hIB').add hIC') hID']
        rw [integral_add (f := fun x ↦ W1p.value u x *
              (partialDeriv2 0 0 (χθ : R2 → ℝ) x - partialDeriv2 1 1 (χθ : R2 → ℝ) x) -
              W1p.value u x * (2 * partialDeriv 0 (η0 : R2 → ℝ) x))
            (g := fun x ↦ W1p.value u x * (2 * partialDeriv 1 (η1 : R2 → ℝ) x))
            (hIA'.sub hIB') hIC']
        rw [integral_sub hIA' hIB']
        congr 1
        · congr 1
          · congr 1
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          · rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      exact (integral_congr_ae (ae_of_all _ fun x ↦ by rw [h_id x])).trans hsub1
    have hr_split : ∫ x in (Ω : Set R2), θ x * (χ x * G x 1 + td2RemTop χ u x 1) =
        (∫ x in (Ω : Set R2), θ x * (χ x * G x 1)) +
        2 * (∫ x in (Ω : Set R2), η0 x * W1p.gradient u x 0) -
        2 * (∫ x in (Ω : Set R2), η1 x * W1p.gradient u x 1) +
        (∫ x in (Ω : Set R2), W1p.value u x *
          (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x))) := by
      rw [show (fun x ↦ θ x * (χ x * G x 1 + td2RemTop χ u x 1)) =
          fun x ↦ (((θ x * χ x) * G x 1 +
            (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) * W1p.gradient u x 0) -
            (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) * W1p.gradient u x 1) +
            W1p.value u x *
              (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x)) by
        funext x; simp only [td2RemTop, mkR2_apply_one]; ring]
      have hIa : IntegrableOn (fun x ↦ (θ x * χ x) * G x 1) (Ω : Set R2) volume := hI0
      have hIb : IntegrableOn (fun x ↦ (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) *
          W1p.gradient u x 0) (Ω : Set R2) volume := hI1
      have hIc : IntegrableOn (fun x ↦ (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) *
          W1p.gradient u x 1) (Ω : Set R2) volume := hI2
      have hId : IntegrableOn (fun x ↦ W1p.value u x *
          (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x)))
          (Ω : Set R2) volume := hID
      rw [integral_add (f := fun x ↦ (θ x * χ x) * G x 1 +
            (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) * W1p.gradient u x 0 -
            (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) * W1p.gradient u x 1)
          (g := fun x ↦ W1p.value u x *
            (θ x * (partialDeriv2 0 0 (χ : R2 → ℝ) x - partialDeriv2 1 1 (χ : R2 → ℝ) x)))
          ((hIa.add hIb).sub hIc) hId]
      rw [integral_sub (f := fun x ↦ (θ x * χ x) * G x 1 +
            (2 * (θ x * partialDeriv 0 (χ : R2 → ℝ) x)) * W1p.gradient u x 0)
          (g := fun x ↦ (2 * (θ x * partialDeriv 1 (χ : R2 → ℝ) x)) * W1p.gradient u x 1)
          (hIa.add hIb) hIc]
      rw [integral_add hIa hIb]
      congr 1
      · congr 1
        · congr 1
          · exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          · rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hη0 x]; ring)
        · rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hη1 x]; ring)
    rw [hl_split, hr_split, hA, hB, hC]; ring

/-! ### 3. Interior Cutoff Orthogonality -/

/-- If `u = ψ₀ • h` with `ψ₀ ∈ 𝓓(Ω, ℝ)` and `HasDistTD2L1 Ω u G`, then `∫_Ω ⟪Z, G⟫ = 0`. -/
theorem interior_cutoff_eq_zero {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U)
    (hpde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0)
    (ψ₀ : 𝓓(Ω, ℝ)) (h : W1p volume Ω 1)
    {G : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hG : HasDistTD2L1 Ω (testFunctionSMul ψ₀ h) G) :
    ∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ = 0 := by
  let u := testFunctionSMul ψ₀ h
  have hu : u ∈ w1p0Submodule volume Ω 1 := testFunctionSMul_mem_w1p0 ψ₀ h
  have hbd : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hbd_c : IsCompact (closure (Ω : Set R2)) := hbd.isCompact_closure
  obtain ⟨MZ, hMZ⟩ := hbd_c.exists_bound_of_continuousOn (hZ.continuousOn.mono hsub)
  obtain ⟨MD, hMD⟩ := hbd_c.exists_bound_of_continuousOn
    ((contDiffOn_divS hU hZ).continuousOn.mono hsub)
  have hcomp_ne : (Ω : Set R2)ᶜ.Nonempty := compl_nonempty_of_isBounded hbd
  have hdist_pos : ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ x ∈ tsupport (ψ₀ : R2 → ℝ), r₀ ≤ Metric.infDist x (Ω : Set R2)ᶜ := by
    by_cases hne : (tsupport (ψ₀ : R2 → ℝ)).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := ψ₀.hasCompactSupport.exists_isMinOn hne
        (Metric.continuous_infDist_pt (Ω : Set R2)ᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ (Ω : Set R2)ᶜ :=
        ((isClosed_compl_iff.mpr Ω.isOpen).notMem_iff_infDist_pos hcomp_ne).mp
          (not_not.mpr (ψ₀.tsupport_subset hx₀))
      exact ⟨Metric.infDist x₀ (Ω : Set R2)ᶜ, hpos, fun x hx ↦ hmin hx⟩
    · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨r₀, hr₀, hinf⟩ := hdist_pos
  have hδ_pos : ∀ t : ℝ, 0 < t → 0 < t := fun _ ht ↦ ht
  let Gext_fn : R2 → R2 := (Ω : Set R2).indicator (G : R2 → R2)
  have hGext_mem : MemLp Gext_fn 1 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp G)
  let Gext : Lp R2 1 volume := hGext_mem.toLp Gext_fn
  let Wext_fn : R2 → R2 := (Ω : Set R2).indicator (perpGrad Ω u)
  have hWext_mem : MemLp Wext_fn 1 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
      (memLp_one_iff_integrable.mpr (integrableOn_perpGrad Ω u))
  let Wext : Lp R2 1 volume := hWext_mem.toLp Wext_fn
  have hG_tend := tendsto_l1_normedBump_shift Gext 0 hδ_pos
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hW_tend := tendsto_l1_normedBump_shift Wext 0 hδ_pos
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hmp_sub : ∀ x : R2, MeasurePreserving (fun q : R2 ↦ x - q) volume volume := fun x ↦ by
    have h1 := (MeasureTheory.measurePreserving_add_left volume x).comp
      (Measure.measurePreserving_neg volume)
    simpa only [Function.comp_def, sub_eq_add_neg] using h1
  have hconv_eq_G : ∀ (t : ℝ) (ht : 0 < t) (x : R2),
      ((stdBump t ht).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Gext : R2 → R2) (y + t • (0 : R2)))) x =
      ((stdBump t ht).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + 0))) x := fun t ht x ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_zero, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [(hmp_sub x).quasiMeasurePreserving.ae hGext_mem.coeFn_toLp] with q hq
    exact congrArg ((stdBump t ht).normed volume q • ·) hq
  have hconv_eq_W : ∀ (t : ℝ) (ht : 0 < t) (x : R2),
      ((stdBump t ht).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Wext : R2 → R2) (y + t • (0 : R2)))) x =
      ((stdBump t ht).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Ω : Set R2).indicator (perpGrad Ω u) (y + 0))) x := fun t ht x ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_zero, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [(hmp_sub x).quasiMeasurePreserving.ae hWext_mem.coeFn_toLp] with q hq
    exact congrArg ((stdBump t ht).normed volume q • ·) hq
  have hval_zero_out : ∀ (t : ℝ) (ht : 0 < t), t < r₀ / 4 → ∀ (p : R2),
      Metric.infDist p (Ω : Set R2)ᶜ < r₀ / 2 → shiftMollFn u hu 0 t ht p = 0 :=
    fun t ht htl p hp ↦ by
      rw [shiftMollFn_eq_setIntegral u hu 0 t ht p, add_zero]
      refine (integral_congr_ae ?_).trans (integral_zero R2 ℝ)
      filter_upwards [value_testFunctionSMul_ae ψ₀ h] with z hz
      rw [hz]
      by_cases hzt : z ∈ tsupport (ψ₀ : R2 → ℝ)
      · have hge : r₀ ≤ Metric.infDist z (Ω : Set R2)ᶜ := hinf z hzt
        have hlip : Metric.infDist z (Ω : Set R2)ᶜ ≤ Metric.infDist p (Ω : Set R2)ᶜ + dist z p :=
          Metric.infDist_le_infDist_add_dist
        have hgt : t < dist p z := by rw [dist_comm]; linarith
        have hnot : z ∉ tsupport (fun y : R2 ↦ (stdBump t ht).normed volume (p - y)) := by
          rw [tsupport_stdBump_sub_left, mem_closedBall, dist_comm]
          linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hzt, zero_mul, mul_zero]
  have htd2_eq_out : ∀ (t : ℝ) (ht : 0 < t), t < r₀ / 4 → ∀ (x : R2),
      x ∈ (Ω : Set R2) → td2Classical (shiftMollFn u hu 0 t ht) x =
        ((stdBump t ht).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + 0))) x :=
    fun t ht htl x hxΩ ↦ by
      by_cases hfar : t < Metric.infDist x (Ω : Set R2)ᶜ
      · refine td2Classical_shiftMollFn_of_ball_subset u hu hG 0 t ht ?_
        intro y hy
        rw [add_zero, mem_closedBall] at hy
        by_contra hnot
        have hle := Metric.infDist_le_dist_of_mem (x := x) (Set.mem_compl hnot)
        rw [dist_comm] at hle; linarith
      · push Not at hfar
        have hzero_nhd : shiftMollFn u hu 0 t ht =ᶠ[𝓝 x] 0 := by
          refine Filter.eventually_of_mem
            (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < r₀ / 4))
            fun p hp ↦ hval_zero_out t ht htl p ?_
          have hlip := Metric.infDist_le_infDist_add_dist (x := p) (y := x) (s := (Ω : Set R2)ᶜ)
          have hdp : dist p x < r₀ / 4 := mem_ball.mp hp
          linarith
        have h0_l : td2Classical (shiftMollFn u hu 0 t ht) x = 0 := by
          have hp1 : ∀ k : Fin 2, partialDeriv k (shiftMollFn u hu 0 t ht) =ᶠ[𝓝 x] 0 := fun k ↦ by
            refine Filter.eventually_of_mem
              (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < r₀ / 4)) fun p hp ↦ ?_
            have hev : shiftMollFn u hu 0 t ht =ᶠ[𝓝 p] 0 :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦
                hval_zero_out t ht htl q (by
                  have := Metric.infDist_le_infDist_add_dist (x := q) (y := x) (s := (Ω : Set R2)ᶜ)
                  linarith [mem_ball.mp hq])
            simp [partialDeriv, hev.fderiv_eq]
          ext i; fin_cases i <;>
            simp [td2Classical, partialDeriv2, (hp1 0).fderiv_eq, (hp1 1).fderiv_eq]
        have h0_r : ((stdBump t ht).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + 0))) x = 0 := by
          have hG_zero_out : ∀ᵐ y ∂volume.restrict (Ω : Set R2),
              y ∉ tsupport (ψ₀ : R2 → ℝ) → G y = 0 := by
            let V : Set R2 := (Ω : Set R2) \ tsupport (ψ₀ : R2 → ℝ)
            have hV : IsOpen V := Ω.isOpen.sdiff (isClosed_tsupport _)
            have hGi_zero : ∀ k : Fin 2, ∀ᵐ y ∂volume.restrict V, G y k = 0 := fun k ↦ by
              have hGk : IntegrableOn (fun y : R2 ↦ G y k) (Ω : Set R2) volume :=
                (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (L1.integrable_coeFn G)
              have hloc : LocallyIntegrableOn (fun y : R2 ↦ G y k) V volume :=
                (hGk.mono_set Set.sdiff_subset).locallyIntegrableOn
              rw [ae_restrict_iff' hV.measurableSet]
              refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφs ↦ ?_
              let θ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs.trans Set.sdiff_subset⟩
              have h0_t : ∫ y in (Ω : Set R2), W1p.value u y *
                  (if k = 0 then td2Test0 Ω θ y else td2Test1 Ω θ y) = 0 := by
                refine (integral_congr_ae ?_).trans (integral_zero R2 ℝ)
                filter_upwards [value_testFunctionSMul_ae ψ₀ h] with y hy
                rw [hy]
                by_cases hyt : y ∈ tsupport (ψ₀ : R2 → ℝ)
                · have hnot : y ∉ tsupport φ := fun hm ↦ (hφs hm).2 hyt
                  have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
                  have hld1 : ∀ j : Fin 2, (fun z ↦ lineDeriv ℝ φ z
                      (EuclideanSpace.single j 1)) =ᶠ[𝓝 y] 0 := fun j ↦ by
                    filter_upwards [eventually_eventually_nhds.mpr hev] with z hz
                    have hfz : fderiv ℝ φ z = 0 := by
                      simpa using Filter.EventuallyEq.fderiv_eq hz
                    rw [((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
                      one_ne_zero z).lineDeriv_eq_fderiv, hfz]
                    simp
                  have htd0 : td2Test0 Ω θ y = 0 := by
                    have h0c : HasFDerivAt (fun _ : R2 ↦ (0 : ℝ)) (0 : R2 →L[ℝ] ℝ) y :=
                      hasFDerivAt_const (0 : ℝ) y
                    have h := ((h0c.congr_of_eventuallyEq (hld1 1)).hasLineDerivAt
                      (EuclideanSpace.single 0 (1 : ℝ))).lineDeriv
                    have h0eq : (fun z : R2 ↦ lineDeriv ℝ (θ : R2 → ℝ) z
                        (EuclideanSpace.single 1 (1 : ℝ))) =
                        fun z : R2 ↦ lineDeriv ℝ φ z (EuclideanSpace.single 1 (1 : ℝ)) := rfl
                    simp only [td2Test0, h0eq, h]; simp
                  have htd1 : td2Test1 Ω θ y = 0 := by
                    have h0c : HasFDerivAt (fun _ : R2 ↦ (0 : ℝ)) (0 : R2 →L[ℝ] ℝ) y :=
                      hasFDerivAt_const (0 : ℝ) y
                    have h0' := ((h0c.congr_of_eventuallyEq (hld1 0)).hasLineDerivAt
                      (EuclideanSpace.single 0 (1 : ℝ))).lineDeriv
                    have h1' := ((h0c.congr_of_eventuallyEq (hld1 1)).hasLineDerivAt
                      (EuclideanSpace.single 1 (1 : ℝ))).lineDeriv
                    have h0eq : (fun z : R2 ↦ lineDeriv ℝ (θ : R2 → ℝ) z
                        (EuclideanSpace.single 0 (1 : ℝ))) =
                        fun z : R2 ↦ lineDeriv ℝ φ z (EuclideanSpace.single 0 (1 : ℝ)) := rfl
                    have h1eq : (fun z : R2 ↦ lineDeriv ℝ (θ : R2 → ℝ) z
                        (EuclideanSpace.single 1 (1 : ℝ))) =
                        fun z : R2 ↦ lineDeriv ℝ φ z (EuclideanSpace.single 1 (1 : ℝ)) := rfl
                    simp only [td2Test1, h0eq, h1eq, h0', h1']; simp
                  fin_cases k <;> simp [htd0, htd1]
                · rw [image_eq_zero_of_notMem_tsupport hyt, zero_mul, zero_mul]
              have hG_eq : ∫ y : R2, φ y • G y k ∂volume =
                  ∫ y in (Ω : Set R2), θ y * G y k := by
                rw [← integral_indicator Ω.isOpen.measurableSet]
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                by_cases hmem : y ∈ (Ω : Set R2)
                · simp [θ, indicator_of_mem hmem, smul_eq_mul]
                · have hnot : y ∉ tsupport φ := fun hm ↦ hmem (hφs hm).1
                  simp [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport hnot]
              rw [hG_eq]
              fin_cases k
              · change ∫ y in (Ω : Set R2), θ y * G y 0 = 0
                rw [← hG.1 θ]; simpa using h0_t
              · change ∫ y in (Ω : Set R2), θ y * G y 1 = 0
                rw [← hG.2 θ]; simpa using h0_t
            have hae : ∀ᵐ y ∂volume.restrict V, G y = 0 := by
              filter_upwards [hGi_zero 0, hGi_zero 1] with y h0 h1
              ext k; fin_cases k <;> assumption
            rw [ae_restrict_iff' hV.measurableSet] at hae
            rw [ae_restrict_iff' Ω.isOpen.measurableSet]
            filter_upwards [hae] with y hy hyΩ hnot
            exact hy ⟨hyΩ, hnot⟩
          simp only [convolution_def, ContinuousLinearMap.lsmul_apply, add_zero]
          have hG0_all : ∀ᵐ y : R2 ∂volume, y ∉ tsupport (ψ₀ : R2 → ℝ) →
              (Ω : Set R2).indicator (G : R2 → R2) y = 0 := by
            rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hG_zero_out
            filter_upwards [hG_zero_out] with y hy hnot
            by_cases hmem : y ∈ (Ω : Set R2)
            · simp [indicator_of_mem hmem, hy hmem hnot]
            · simp [indicator_of_notMem hmem]
          refine (integral_congr_ae ?_).trans (integral_zero R2 R2)
          filter_upwards [(hmp_sub x).quasiMeasurePreserving.ae hG0_all] with q hq
          by_cases hmem : x - q ∈ tsupport (ψ₀ : R2 → ℝ)
          · have hge : r₀ ≤ Metric.infDist (x - q) (Ω : Set R2)ᶜ := hinf _ hmem
            have hlip :=
              Metric.infDist_le_infDist_add_dist (x := x - q) (y := x) (s := (Ω : Set R2)ᶜ)
            have hq_gt : t < ‖q‖ := by
              have : dist (x - q) x = ‖q‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              linarith
            have hnot : q ∉ tsupport ((stdBump t ht).normed volume) := by
              rw [(stdBump t ht).tsupport_normed_eq (μ := volume), rOut_stdBump,
                mem_closedBall, dist_zero_right]
              linarith
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
          · rw [hq hmem, smul_zero]
        rw [h0_l, h0_r]
  have hLHS : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪Z x, td2Classical (shiftMollFn u hu 0 t ht) x⟫_ℝ
      else 0) (𝓝[>] 0) (𝓝 (∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hG_tend.const_mul (max MZ 0))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₀ / 4)] with t ht
    rw [dite_eq_left ht.1, dite_eq_left ht.1, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    have hZ_i : IntegrableOn (fun x ↦ ⟪Z x, G x⟫_ℝ) (Ω : Set R2) volume := by
      refine ((L1.integrable_coeFn G).norm.const_mul (max MZ 0)).mono'
        (((hZ.continuousOn.mono hsub).mono subset_closure).aestronglyMeasurable
          Ω.isOpen.measurableSet |>.inner (L1.integrable_coeFn G).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hMZ x (subset_closure hx)).trans (le_max_left _ _))
          (norm_nonneg _))
    have hZt_i : IntegrableOn (fun x ↦ ⟪Z x, td2Classical (shiftMollFn u hu 0 t ht.1) x⟫_ℝ)
        (Ω : Set R2) volume :=
      (((hZ.continuousOn.mono hsub).inner
        (continuous_td2Classical_of_two ((contDiff_shiftMollFn u hu 0 t ht.1).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))).continuousOn).integrableOn_compact
        hbd_c).mono_set subset_closure
    rw [← integral_sub hZt_i hZ_i]
    calc |∫ x in (Ω : Set R2),
            (⟪Z x, td2Classical (shiftMollFn u hu 0 t ht.1) x⟫_ℝ - ⟪Z x, G x⟫_ℝ)|
        ≤ ∫ x in (Ω : Set R2),
            |⟪Z x, td2Classical (shiftMollFn u hu 0 t ht.1) x - G x⟫_ℝ| := by
          refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← inner_sub_right])
      _ ≤ ∫ x in (Ω : Set R2), max MZ 0 * ‖((stdBump t ht.1).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ (Gext : R2 → R2) (y + t • 0))) x -
            Gext x‖ := by
          have hint_r : IntegrableOn (fun x : R2 ↦
              ‖((stdBump t ht.1).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (fun y ↦ (Gext : R2 → R2) (y + t • 0))) x - Gext x‖) (Ω : Set R2) volume :=
            ((((stdBump t ht.1).integrable_normed.integrable_convolution
              (ContinuousLinearMap.lsmul ℝ ℝ)
              ((L1.integrable_coeFn Gext).comp_add_right _)).sub
              (L1.integrable_coeFn Gext)).norm).integrableOn
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hint_r.const_mul (max MZ 0)) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
            ae_restrict_of_ae hGext_mem.coeFn_toLp] with x hx hgx
          rw [htd2_eq_out t ht.1 ht.2 x hx, ← hconv_eq_G t ht.1 x, hgx]
          simp only [Gext_fn, indicator_of_mem hx]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMZ x (subset_closure hx)).trans (le_max_left _ _))
              (norm_nonneg _))
      _ ≤ max MZ 0 * ∫ x : R2, ‖((stdBump t ht.1).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ (Gext : R2 → R2) (y + t • 0))) x -
            Gext x‖ := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          exact setIntegral_le_integral
            ((((stdBump t ht.1).integrable_normed.integrable_convolution
              (ContinuousLinearMap.lsmul ℝ ℝ)
              ((L1.integrable_coeFn Gext).comp_add_right _)).sub
              (L1.integrable_coeFn Gext)).norm)
            (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hRHS : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        -∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht) x⟫_ℝ
      else 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 := integral_inner_divS_perpGrad_eq_zero hΩ hU hsub hZ hpde hu
    have hto : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht) x⟫_ℝ
      else 0) (𝓝[>] 0) (𝓝 (∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω u x⟫_ℝ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hW_tend.const_mul (max MD 0))
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [dite_eq_left ht', dite_eq_left ht', Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      have hD_i : IntegrableOn (fun x ↦ ⟪divS Z x, perpGrad Ω u x⟫_ℝ) (Ω : Set R2) volume := by
        refine ((integrableOn_perpGrad Ω u).norm.const_mul (max MD 0)).mono'
          ((((contDiffOn_divS hU hZ).continuousOn.mono hsub).mono subset_closure)
            |>.aestronglyMeasurable Ω.isOpen.measurableSet
            |>.inner (integrableOn_perpGrad Ω u).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMD x (subset_closure hx)).trans (le_max_left _ _))
            (norm_nonneg _))
      have hDt_i : IntegrableOn (fun x ↦ ⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht') x⟫_ℝ)
          (Ω : Set R2) volume :=
        (((contDiffOn_divS hU hZ).continuousOn.mono hsub).inner
          (continuous_perpGradFn_of_two ((contDiff_shiftMollFn u hu 0 t ht').of_le
            (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))).continuousOn).integrableOn_compact
          hbd_c |>.mono_set subset_closure
      rw [← integral_sub hDt_i hD_i]
      calc |∫ x in (Ω : Set R2),
              (⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht') x⟫_ℝ -
                ⟪divS Z x, perpGrad Ω u x⟫_ℝ)|
          ≤ ∫ x in (Ω : Set R2),
              |⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht') x - perpGrad Ω u x⟫_ℝ| := by
            refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← inner_sub_right])
        _ ≤ ∫ x in (Ω : Set R2), max MD 0 * ‖((stdBump t ht').normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ (Wext : R2 → R2) (y + t • 0))) x -
              Wext x‖ := by
            have hint_r : IntegrableOn (fun x : R2 ↦
                ‖((stdBump t ht').normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  (fun y ↦ (Wext : R2 → R2) (y + t • 0))) x - Wext x‖) (Ω : Set R2) volume :=
              ((((stdBump t ht').integrable_normed.integrable_convolution
                (ContinuousLinearMap.lsmul ℝ ℝ)
                ((L1.integrable_coeFn Wext).comp_add_right _)).sub
                (L1.integrable_coeFn Wext)).norm).integrableOn
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (hint_r.const_mul (max MD 0)) ?_
            filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
              ae_restrict_of_ae hWext_mem.coeFn_toLp] with x hx hwx
            rw [perpGradFn_shiftMollFn u hu 0 t ht' x, ← hconv_eq_W t ht' x, hwx]
            simp only [Wext_fn, indicator_of_mem hx]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right ((hMD x (subset_closure hx)).trans (le_max_left _ _))
                (norm_nonneg _))
        _ ≤ max MD 0 * ∫ x : R2, ‖((stdBump t ht').normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ (Wext : R2 → R2) (y + t • 0))) x -
              Wext x‖ := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
            exact setIntegral_le_integral
              ((((stdBump t ht').integrable_normed.integrable_convolution
                (ContinuousLinearMap.lsmul ℝ ℝ)
                ((L1.integrable_coeFn Wext).comp_add_right _)).sub
                (L1.integrable_coeFn Wext)).norm)
              (ae_of_all _ fun _ ↦ norm_nonneg _)
    rw [h0] at hto
    simpa only [neg_zero] using hto.neg.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp [dite_eq_left ht'])
  have hev_eq : (fun t : ℝ ↦ if ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪Z x, td2Classical (shiftMollFn u hu 0 t ht) x⟫_ℝ
      else 0) =ᶠ[𝓝[>] 0] (fun t : ℝ ↦ if ht : 0 < t then
        -∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht) x⟫_ℝ
      else 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r₀ / 4)] with t ht
    rw [dite_eq_left ht.1, dite_eq_left ht.1]
    have hgg := smooth_inner_td2_eq_surface_sub_divS hΩ hU hsub hZ
      ((contDiff_shiftMollFn u hu 0 t ht.1).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    have hbd_zero : ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
        ⟪stressNormal Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y),
          perpGradFn (shiftMollFn u hu 0 t ht.1) y⟫_ℝ ∂(μHE[1] : Measure R2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnotΩ : y ∉ (Ω : Set R2) := fun hm ↦
        (TauCeti.reducedBoundary_subset_frontier hy).2 (by rwa [Ω.isOpen.interior_eq])
      have hpg0 : perpGradFn (shiftMollFn u hu 0 t ht.1) y = 0 := by
        have hev : shiftMollFn u hu 0 t ht.1 =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds y (by positivity : (0 : ℝ) < r₀ / 4))
            fun p hp ↦ hval_zero_out t ht.1 ht.2 p (by
              have h1 := Metric.infDist_le_infDist_add_dist (x := p) (y := y) (s := (Ω : Set R2)ᶜ)
              have h2 := Metric.infDist_zero_of_mem (Set.mem_compl hnotΩ)
              have h3 := mem_ball.mp hp
              linarith)
        ext i; fin_cases i <;> simp [perpGradFn_def, partialDeriv, hev.fderiv_eq]
      simp [hpg0]
    linarith
  have hLHS' : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        -∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (shiftMollFn u hu 0 t ht) x⟫_ℝ
      else 0) (𝓝[>] 0) (𝓝 (∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ)) := hLHS.congr' hev_eq
  exact tendsto_nhds_unique hLHS' hRHS

end Papers.arxiv_2611_07837
