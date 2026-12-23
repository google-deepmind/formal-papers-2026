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

public import Papers.arxiv_2611_07837.BDGaussGreenChart

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure

/-!
# Section 5.5 (Part 4b): `BD(Ω)` Gauss–Green Orthogonality on Bounded Lipschitz Domains

Proves:
* `chart_cutoff_eq_zero`: orthogonality for a cutoff supported inside a shortened Lipschitz
  boundary chart cylinder, combining `oblique_trace_l1_le` with the pushforward surface measure
  `μS` and Radon–Nikodym differentiation.
* `integral_inner_td2_eq_zero_of_smooth_BC`: global orthogonality
  `∫ x in Ω, ⟪Z x, G x⟫_ℝ = 0` for any `Z ∈ C²(U; ℝ²)` (`U ⊇ closure Ω`) solving
  `smoothELOp Z = 0` on `Ω` and `smoothBC Z ν = 0` `μHE[1]`-a.e. on `∂*Ω`, assembled via a smooth
  partition of unity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Real
  Topology

namespace Papers.arxiv_2611_07837

private lemma chart_moll_volume_tendsto {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U) (hpde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0)
    {L : ℝ≥0} {Φ : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {φ : ℝ → ℝ} {a b : ℝ}
    (hchart : (Ω : Set R2).IsLipschitzChartWith L Φ φ a b)
    (_hab : 2 * (L : ℝ) * b < a)
    {a' b' b'' : ℝ} (ha'_pos : 0 < a') (ha'_lt : a' < a - 2 * (L : ℝ) * b)
    (hb'_pos : 0 < b') (hb'_lt : b' < b'') (hb''_lt : b'' < b)
    (χ : 𝓓((⊤ : Opens R2), ℝ))
    (hχ_in : tsupport (χ : R2 → ℝ) ⊆ Φ ⁻¹' TauCeti.normalCylinder a' b')
    {u : W1p volume Ω 1} (hu : u ∈ w1p0Submodule volume Ω 1)
    {G : Lp R2 1 (volume.restrict (Ω : Set R2))} (hG : HasDistTD2L1 Ω (smoothSMul χ u) G) :
    let e_in : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))
    let δ : ℝ → ℝ := fun t ↦ t / (32 * ((L : ℝ) + 1))
    let hδ_pos : ∀ t > 0, 0 < δ t := fun t ht ↦ div_pos ht (by positivity)
    let uχ := smoothSMul χ u
    let huχ : uχ ∈ w1p0Submodule volume Ω 1 := smoothSMul_mem_w1p0 χ hu
    let u_fn : ℝ → R2 → ℝ := fun t ↦
      if ht : 0 < t then shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht) else 0
    let t₀ : ℝ := min (min ((a - 2 * (L : ℝ) * b - a') / 4) ((b'' - b') / 4))
      (min ((a - 2 * (L : ℝ) * b) / 4) (1 : ℝ))
    (∀ (t : ℝ) (_ht : 0 < t), t < t₀ → ∀ (p : R2),
      ¬ (|(Φ p).fst| < a' + t + δ t ∧ |(Φ p).snd| < b' + δ t) →
      u_fn t p = 0) ∧
    (∀ t : ℝ, ContDiff ℝ 2 (u_fn t)) ∧
    Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t) x - G x‖ else 0) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖ else 0) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪Z x, td2Classical (u_fn t) x⟫_ℝ else 0)
      (𝓝[>] 0) (𝓝 (∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ)) ∧
    Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (u_fn t) x⟫_ℝ else 0) (𝓝[>] 0) (𝓝 0) := by
  intro e_in δ hδ_pos uχ huχ u_fn t₀
  have hbd : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hbd_c : IsCompact (closure (Ω : Set R2)) := hbd.isCompact_closure
  obtain ⟨MZ, hMZ⟩ := hbd_c.exists_bound_of_continuousOn (hZ.continuousOn.mono hsub)
  obtain ⟨MD, hMD⟩ := hbd_c.exists_bound_of_continuousOn
    ((contDiffOn_divS hU hZ).continuousOn.mono hsub)
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hLb_nn : 0 ≤ (L : ℝ) * b := mul_nonneg hL_nn (by linarith)
  have hgap : 0 < a - 2 * (L : ℝ) * b := by linarith
  have hb_pos : 0 < b := hchart.toIsLipschitzChart.radius_pos
  have hΦ_shift : ∀ (x : R2) (t : ℝ),
      Φ (x + t • e_in) = WithLp.toLp 2 ((Φ x).fst + t, (Φ x).snd) := fun x t ↦ by
    have hmap : Φ (x + t • e_in) = t • Φ.linearIsometryEquiv e_in +ᵥ Φ x := by
      simpa only [vadd_eq_add, add_comm, map_smul] using Φ.map_vadd x (t • e_in)
    rw [hmap]
    apply WithLp.ofLp_injective 2
    ext1 <;> simp [e_in]
    ring
  have hδ_tend : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous δ := continuous_id.div_const (32 * ((L : ℝ) + 1))
    have ht0 : Tendsto δ (𝓝[>] 0) (𝓝 (δ 0)) :=
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [δ, zero_div] using ht0
  have ht₀_pos : 0 < t₀ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) one_pos)
  have hG_zero_out : ∀ᵐ y ∂volume.restrict (Ω : Set R2), y ∉ tsupport (χ : R2 → ℝ) → G y = 0 :=
    ae_td2_eq_zero_outside_tsupport χ hG
  have hG0_all : ∀ᵐ y : R2 ∂volume, y ∉ tsupport (χ : R2 → ℝ) →
      (Ω : Set R2).indicator (G : R2 → R2) y = 0 := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hG_zero_out
    filter_upwards [hG_zero_out] with y hy hnot
    by_cases hmem : y ∈ (Ω : Set R2)
    · simp [indicator_of_mem hmem, hy hmem hnot]
    · simp [indicator_of_notMem hmem]
  have hδ_le_t : ∀ t > 0, δ t ≤ t / 32 := fun t ht ↦
    div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
  have hLδ_lt : ∀ t > 0, ((L : ℝ) + 1) * δ t < t := fun t ht ↦ by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hmp_sub : ∀ x : R2, MeasurePreserving (fun q : R2 ↦ x - q) volume volume := fun x ↦ by
    have h1 := (MeasureTheory.measurePreserving_add_left volume x).comp
      (Measure.measurePreserving_neg volume)
    simpa only [Function.comp_def, sub_eq_add_neg] using h1
  have hval_zero_far : ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ (p : R2),
      ¬ (|(Φ p).fst| < a' + t + δ t ∧ |(Φ p).snd| < b' + δ t) →
      shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht) p = 0 := fun t ht _ p hfar ↦ by
    rw [shiftMollFn_eq_setIntegral uχ huχ (t • e_in) (δ t) (hδ_pos t ht) p]
    refine (integral_congr_ae ?_).trans (integral_zero R2 ℝ)
    filter_upwards [value_smoothSMul_ae χ u] with z hz
    rw [hz]
    by_cases hzt : z ∈ tsupport (χ : R2 → ℝ)
    · have hc := TauCeti.mem_normalCylinder.mp (hχ_in hzt)
      have hnot : z ∉ tsupport (fun y : R2 ↦
          (stdBump (δ t) (hδ_pos t ht)).normed volume (p + t • e_in - y)) := by
        rw [tsupport_stdBump_sub_left, mem_closedBall, dist_eq_norm]
        intro hle
        have hdist : ‖Φ (p + t • e_in) - Φ z‖ ≤ δ t := by
          rw [← dist_eq_norm, Φ.dist_map, dist_comm, dist_eq_norm]; exact hle
        have h1 : |(Φ p).fst + t - (Φ z).fst| ≤ δ t := by
          have := (abs_fst_le_norm_lp (Φ (p + t • e_in) - Φ z)).trans hdist
          simpa [hΦ_shift] using this
        have h2 : |(Φ p).snd - (Φ z).snd| ≤ δ t := by
          have := (abs_snd_le_norm_lp (Φ (p + t • e_in) - Φ z)).trans hdist
          simpa [hΦ_shift] using this
        have hz1 : |(Φ z).fst| < a' := abs_lt.mpr ⟨hc.1, hc.2.1⟩
        have hz2 : |(Φ z).snd| < b' := by simpa only [Real.norm_eq_abs] using hc.2.2
        have h1' := abs_le.mp h1
        have hz1' := abs_lt.mp hz1
        have h2' := abs_le.mp h2
        have hz2' := abs_lt.mp hz2
        exact hfar ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
          abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hzt, zero_mul, mul_zero]
  have hball_in_Ω : ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ x ∈ (Ω : Set R2),
      |(Φ x).fst| < a' + 2 * t + 2 * δ t → |(Φ x).snd| < b' + 2 * δ t →
      Metric.closedBall (x + t • e_in) (δ t) ⊆ (Ω : Set R2) := by
    intro t ht htl x hxΩ hx1 hx2 y hy
    have htl1 : t < (a - 2 * (L : ℝ) * b - a') / 4 :=
      lt_of_lt_of_le htl ((min_le_left _ _).trans (min_le_left _ _))
    have htl2 : t < (b'' - b') / 4 :=
      lt_of_lt_of_le htl ((min_le_left _ _).trans (min_le_right _ _))
    have hδl : δ t ≤ t / 32 := hδ_le_t t ht
    have hdist : ‖Φ y - Φ (x + t • e_in)‖ ≤ δ t := by
      have h := mem_closedBall.mp hy
      rwa [← Φ.dist_map, dist_eq_norm] at h
    have hy1 : |(Φ y).fst - ((Φ x).fst + t)| ≤ δ t := by
      have := (abs_fst_le_norm_lp (Φ y - Φ (x + t • e_in))).trans hdist
      simpa [hΦ_shift] using this
    have hy2 : |(Φ y).snd - (Φ x).snd| ≤ δ t := by
      have := (abs_snd_le_norm_lp (Φ y - Φ (x + t • e_in))).trans hdist
      simpa [hΦ_shift] using this
    have h1 := abs_lt.mp hx1
    have h2 := abs_lt.mp hx2
    have h1' := abs_le.mp hy1
    have h2' := abs_le.mp hy2
    have hxC : Φ x ∈ TauCeti.normalCylinder a b := by
      rw [TauCeti.mem_normalCylinder]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hyC : Φ y ∈ TauCeti.normalCylinder a b := by
      rw [TauCeti.mem_normalCylinder]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hx_above : φ (Φ x).snd < (Φ x).fst := (hchart.toIsLipschitzChart.mem_iff hxC).mp hxΩ
    rw [hchart.toIsLipschitzChart.mem_iff hyC]
    have hlip : |φ (Φ y).snd - φ (Φ x).snd| ≤ (L : ℝ) * |(Φ y).snd - (Φ x).snd| := by
      have := hchart.toIsLipschitzChart.lipschitzWith.dist_le_mul (Φ y).snd (Φ x).snd
      simpa [Real.dist_eq] using this
    have hlip' : φ (Φ y).snd ≤ φ (Φ x).snd + (L : ℝ) * δ t := by
      linarith [(abs_le.mp hlip).2, mul_le_mul_of_nonneg_left hy2 hL_nn]
    linarith [h1'.1, hLδ_lt t ht]
  have htd2_eq_conv : ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ x ∈ (Ω : Set R2),
      td2Classical (shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht)) x =
        ((stdBump (δ t) (hδ_pos t ht)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + t • e_in))) x := by
    intro t ht htl x hxΩ
    by_cases hnear : |(Φ x).fst| < a' + 2 * t + 2 * δ t ∧ |(Φ x).snd| < b' + 2 * δ t
    · exact td2Classical_shiftMollFn_of_ball_subset uχ huχ hG (t • e_in) (δ t) (hδ_pos t ht)
        (hball_in_Ω t ht htl x hxΩ hnear.1 hnear.2)
    · have hzero_nhd : ∀ k : Fin 2,
          partialDeriv k (shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht)) =ᶠ[𝓝 x] 0 := fun k ↦ by
        have hmin_pos : 0 < min t (δ t) / 2 := div_pos (lt_min ht (hδ_pos t ht)) two_pos
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hmin_pos) fun p hp ↦ ?_
        have hev : shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht) =ᶠ[𝓝 p] 0 := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds p hmin_pos) fun q hq ↦
            hval_zero_far t ht htl q fun hqin ↦ ?_
          have hd : ‖Φ q - Φ x‖ < min t (δ t) := by
            rw [← dist_eq_norm, Φ.dist_map]
            linarith [dist_triangle q p x, mem_ball.mp hp, mem_ball.mp hq]
          have h1 : |(Φ x).fst - (Φ q).fst| < t := by
            have := (abs_fst_le_norm_lp (Φ q - Φ x)).trans_lt (hd.trans_le (min_le_left _ _))
            rwa [show (Φ q - Φ x).fst = (Φ q).fst - (Φ x).fst from rfl, abs_sub_comm] at this
          have h2 : |(Φ x).snd - (Φ q).snd| < δ t := by
            have := (abs_snd_le_norm_lp (Φ q - Φ x)).trans_lt (hd.trans_le (min_le_right _ _))
            rwa [show (Φ q - Φ x).snd = (Φ q).snd - (Φ x).snd from rfl, abs_sub_comm] at this
          have h1' := abs_lt.mp h1
          have h2' := abs_lt.mp h2
          have hq1 := abs_lt.mp hqin.1
          have hq2 := abs_lt.mp hqin.2
          exact hnear ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
            abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        simp [partialDeriv, hev.fderiv_eq]
      have h0_l : td2Classical (shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht)) x = 0 := by
        ext i; fin_cases i <;>
          simp [td2Classical, partialDeriv2, (hzero_nhd 0).fderiv_eq, (hzero_nhd 1).fderiv_eq]
      have h0_r : ((stdBump (δ t) (hδ_pos t ht)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + t • e_in))) x = 0 := by
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
        refine (integral_congr_ae ?_).trans (integral_zero R2 R2)
        have hmp : MeasurePreserving (fun q : R2 ↦ x - q + t • e_in) volume volume := by
          have h1 := (MeasureTheory.measurePreserving_add_right volume (t • e_in)).comp (hmp_sub x)
          simpa only [Function.comp_def] using h1
        filter_upwards [hmp.quasiMeasurePreserving.ae hG0_all] with q hq
        by_cases hmem : x - q + t • e_in ∈ tsupport (χ : R2 → ℝ)
        · have hc := TauCeti.mem_normalCylinder.mp (hχ_in hmem)
          have hnot : q ∉ tsupport ((stdBump (δ t) (hδ_pos t ht)).normed volume) := by
            rw [(stdBump (δ t) (hδ_pos t ht)).tsupport_normed_eq (μ := volume), rOut_stdBump,
              mem_closedBall, dist_zero_right]
            intro hle
            have hdist : ‖Φ (x - q + t • e_in) - Φ (x + t • e_in)‖ ≤ δ t := by
              rw [← dist_eq_norm, Φ.dist_map, dist_eq_norm]
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, norm_neg] using hle
            have h1 : |(Φ x).fst + t - (Φ (x - q + t • e_in)).fst| ≤ δ t := by
              have := (abs_fst_le_norm_lp (Φ (x - q + t • e_in) - Φ (x + t • e_in))).trans hdist
              rw [show (Φ (x - q + t • e_in) - Φ (x + t • e_in)).fst =
                  (Φ (x - q + t • e_in)).fst - (Φ (x + t • e_in)).fst from rfl,
                abs_sub_comm] at this
              simpa [hΦ_shift] using this
            have h2 : |(Φ x).snd - (Φ (x - q + t • e_in)).snd| ≤ δ t := by
              have := (abs_snd_le_norm_lp (Φ (x - q + t • e_in) - Φ (x + t • e_in))).trans hdist
              rw [show (Φ (x - q + t • e_in) - Φ (x + t • e_in)).snd =
                  (Φ (x - q + t • e_in)).snd - (Φ (x + t • e_in)).snd from rfl,
                abs_sub_comm] at this
              simpa [hΦ_shift] using this
            have h1' := abs_le.mp h1
            have h2' := abs_le.mp h2
            have hz2' : |(Φ (x - q + t • e_in)).snd| < b' := by
              simpa only [Real.norm_eq_abs] using hc.2.2
            have hz2 := abs_lt.mp hz2'
            exact hnear ⟨abs_lt.mpr ⟨by linarith [hc.1], by linarith [hc.2.1]⟩,
              abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
        · rw [hq hmem, smul_zero]
      rw [h0_l, h0_r]
  let Gext_fn : R2 → R2 := (Ω : Set R2).indicator (G : R2 → R2)
  have hGext_mem : MemLp Gext_fn 1 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp G)
  let Gext : Lp R2 1 volume := hGext_mem.toLp Gext_fn
  let Wext_fn : R2 → R2 := (Ω : Set R2).indicator (perpGrad Ω uχ)
  have hWext_mem : MemLp Wext_fn 1 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
      (memLp_one_iff_integrable.mpr (integrableOn_perpGrad Ω uχ))
  let Wext : Lp R2 1 volume := hWext_mem.toLp Wext_fn
  have hG_tend := tendsto_l1_normedBump_shift Gext e_in hδ_pos hδ_tend
  have hW_tend := tendsto_l1_normedBump_shift Wext e_in hδ_pos hδ_tend
  have hconv_eq_G : ∀ (t : ℝ) (ht : 0 < t) (x : R2),
      ((stdBump (δ t) (hδ_pos t ht)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Gext : R2 → R2) (y + t • e_in))) x =
      ((stdBump (δ t) (hδ_pos t ht)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Ω : Set R2).indicator (G : R2 → R2) (y + t • e_in))) x := fun t ht x ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    refine integral_congr_ae ?_
    have hmp : MeasurePreserving (fun q : R2 ↦ x - q + t • e_in) volume volume := by
      have h1 := (MeasureTheory.measurePreserving_add_right volume (t • e_in)).comp (hmp_sub x)
      simpa only [Function.comp_def] using h1
    filter_upwards [hmp.quasiMeasurePreserving.ae hGext_mem.coeFn_toLp] with q hq
    exact congrArg ((stdBump (δ t) (hδ_pos t ht)).normed volume q • ·) hq
  have hconv_eq_W : ∀ (t : ℝ) (ht : 0 < t) (x : R2),
      ((stdBump (δ t) (hδ_pos t ht)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Wext : R2 → R2) (y + t • e_in))) x =
      ((stdBump (δ t) (hδ_pos t ht)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : R2 ↦ (Ω : Set R2).indicator (perpGrad Ω uχ) (y + t • e_in))) x := fun t ht x ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    refine integral_congr_ae ?_
    have hmp : MeasurePreserving (fun q : R2 ↦ x - q + t • e_in) volume volume := by
      have h1 := (MeasureTheory.measurePreserving_add_right volume (t • e_in)).comp (hmp_sub x)
      simpa only [Function.comp_def] using h1
    filter_upwards [hmp.quasiMeasurePreserving.ae hWext_mem.coeFn_toLp] with q hq
    exact congrArg ((stdBump (δ t) (hδ_pos t ht)).normed volume q • ·) hq
  have hu_cd : ∀ t : ℝ, ContDiff ℝ 2 (u_fn t) := fun t ↦ by
    by_cases ht : 0 < t
    · simp only [u_fn, dite_eq_left ht]
      exact (contDiff_shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    · simp only [u_fn, dite_eq_right ht]; exact contDiff_const
  have hG_L1 : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t) x - G x‖ else 0) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hG_tend
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    rw [dite_eq_left ht.1, dite_eq_left ht.1,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_r : Integrable (fun x : R2 ↦
        ‖((stdBump (δ t) (hδ_pos t ht.1)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ (Gext : R2 → R2) (y + t • e_in))) x - Gext x‖) volume :=
      ((((stdBump (δ t) (hδ_pos t ht.1)).integrable_normed.integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ)
        ((L1.integrable_coeFn Gext).comp_add_right _)).sub
        (L1.integrable_coeFn Gext)).norm)
    calc ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t) x - G x‖
        = ∫ x in (Ω : Set R2),
            ‖((stdBump (δ t) (hδ_pos t ht.1)).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y ↦ (Gext : R2 → R2) (y + t • e_in))) x - Gext x‖ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
            ae_restrict_of_ae hGext_mem.coeFn_toLp] with x hx hgx
          simp only [u_fn, dite_eq_left ht.1]
          rw [htd2_eq_conv t ht.1 ht.2 x hx, ← hconv_eq_G t ht.1 x, hgx]
          simp [Gext_fn, indicator_of_mem hx]
      _ ≤ _ := setIntegral_le_integral hint_r (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hW_L1 : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖ else 0) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hW_tend
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [dite_eq_left ht', dite_eq_left ht',
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_r : Integrable (fun x : R2 ↦
        ‖((stdBump (δ t) (hδ_pos t ht')).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ (Wext : R2 → R2) (y + t • e_in))) x - Wext x‖) volume :=
      ((((stdBump (δ t) (hδ_pos t ht')).integrable_normed.integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ)
        ((L1.integrable_coeFn Wext).comp_add_right _)).sub
        (L1.integrable_coeFn Wext)).norm)
    calc ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖
        = ∫ x in (Ω : Set R2),
            ‖((stdBump (δ t) (hδ_pos t ht')).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y ↦ (Wext : R2 → R2) (y + t • e_in))) x - Wext x‖ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
            ae_restrict_of_ae hWext_mem.coeFn_toLp] with x hx hwx
          simp only [u_fn, dite_eq_left ht']
          rw [perpGradFn_shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht') x,
            ← hconv_eq_W t ht' x, hwx]
          simp [Wext_fn, indicator_of_mem hx]
      _ ≤ _ := setIntegral_le_integral hint_r (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hLHS : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪Z x, td2Classical (u_fn t) x⟫_ℝ else 0)
      (𝓝[>] 0) (𝓝 (∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hG_L1.const_mul (max MZ 0))
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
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
    have hZt_i : IntegrableOn (fun x ↦ ⟪Z x, td2Classical (u_fn t) x⟫_ℝ) (Ω : Set R2) volume :=
      (((hZ.continuousOn.mono hsub).inner
        (continuous_td2Classical_of_two (hu_cd t)).continuousOn).integrableOn_compact
        hbd_c).mono_set subset_closure
    have hdiff_i : IntegrableOn (fun x ↦ ‖td2Classical (u_fn t) x - G x‖) (Ω : Set R2) volume :=
      ((((continuous_td2Classical_of_two (hu_cd t)).continuousOn.integrableOn_compact
        hbd_c).mono_set subset_closure).sub (L1.integrable_coeFn G)).norm
    rw [← integral_sub hZt_i hZ_i, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hdiff_i.const_mul _) ?_)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hMZ x (subset_closure hx)).trans (le_max_left _ _))
        (norm_nonneg _))
  have hDiv_tend : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (u_fn t) x⟫_ℝ else 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 := integral_inner_divS_perpGrad_eq_zero hΩ hU hsub hZ hpde huχ
    have ht_lim : Tendsto (fun t : ℝ ↦ max MD 0 *
        (if _ht : 0 < t then
          ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖ else 0))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hW_L1.const_mul (max MD 0)
    have hgoal : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (u_fn t) x⟫_ℝ else 0)
        (𝓝[>] 0) (𝓝 (∫ x in (Ω : Set R2), ⟪divS Z x, perpGrad Ω uχ x⟫_ℝ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ ht_lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [dite_eq_left ht', dite_eq_left ht', Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      have hD_i : IntegrableOn (fun x ↦ ⟪divS Z x, perpGrad Ω uχ x⟫_ℝ) (Ω : Set R2) volume := by
        refine ((integrableOn_perpGrad Ω uχ).norm.const_mul (max MD 0)).mono'
          ((((contDiffOn_divS hU hZ).continuousOn.mono hsub).mono subset_closure)
            |>.aestronglyMeasurable Ω.isOpen.measurableSet
            |>.inner (integrableOn_perpGrad Ω uχ).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMD x (subset_closure hx)).trans (le_max_left _ _))
            (norm_nonneg _))
      have hDt_i : IntegrableOn (fun x ↦ ⟪divS Z x, perpGradFn (u_fn t) x⟫_ℝ) (Ω : Set R2) volume :=
        (((contDiffOn_divS hU hZ).continuousOn.mono hsub).inner
          (continuous_perpGradFn_of_two (hu_cd t)).continuousOn).integrableOn_compact
          hbd_c |>.mono_set subset_closure
      have hdiff_i : IntegrableOn (fun x ↦ ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖)
          (Ω : Set R2) volume :=
        ((((continuous_perpGradFn_of_two (hu_cd t)).continuousOn.integrableOn_compact
          hbd_c).mono_set subset_closure).sub (integrableOn_perpGrad Ω uχ)).norm
      rw [← integral_sub hDt_i hD_i, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hdiff_i.const_mul _) ?_)
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hMD x (subset_closure hx)).trans (le_max_left _ _))
          (norm_nonneg _))
    exact by rwa [h0] at hgoal
  exact ⟨fun t ht htl p hfar ↦ by
      simp only [u_fn, dite_eq_left ht]; exact hval_zero_far t ht htl p hfar,
    hu_cd, hG_L1, hW_L1, hLHS, hDiv_tend⟩

private lemma chart_surface_measure_props {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {L : ℝ≥0} {Φ : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {φ : ℝ → ℝ} {a b : ℝ}
    (hchart : (Ω : Set R2).IsLipschitzChartWith L Φ φ a b) (I : Set ℝ) :
    let γ : ℝ → R2 := fun y ↦ Φ.symm (TauCeti.normalGraphEmbedding φ y)
    let R_bd : Set R2 :=
      TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2) ∩
        Φ ⁻¹' TauCeti.normalCylinder a b
    let μS : Measure ℝ := ((μHE[1] : Measure R2).restrict R_bd).map (fun x ↦ (Φ x).snd)
    let ν : R2 → R2 := TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2)
    Continuous γ ∧ MeasurableSet R_bd ∧ μS ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) • volume ∧
    μS ≪ volume ∧ IsFiniteMeasure μS ∧
    μS.restrict I ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) • (volume.restrict I) ∧
    μS.restrict I ≪ (volume.restrict I) ∧
    (∀ x ∈ R_bd, γ ((Φ x).snd) = x) ∧ (∀ᵐ y ∂μS, ‖ν (γ y)‖ ≤ 1) := by
  intro γ R_bd μS ν
  let P_bd : Set R2 := frontier (Ω : Set R2) ∩ Φ ⁻¹' TauCeti.normalCylinder a b
  have hγ_cont : Continuous γ := by
    have heq : γ = fun y ↦ Φ.symm (WithLp.toLp 2 (φ y, y)) := by
      funext y; dsimp only [γ]; rw [TauCeti.normalGraphEmbedding_apply]
    rw [heq]
    exact Φ.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (hchart.toIsLipschitzChart.lipschitzWith.continuous.prodMk continuous_id))
  have hR_meas : MeasurableSet R_bd :=
    TauCeti.measurableSet_reducedBoundary.inter
      ((TauCeti.isOpen_normalCylinder a b).preimage Φ.continuous).measurableSet
  have hR_sub_P : R_bd ⊆ P_bd := fun _ hx ↦ ⟨TauCeti.reducedBoundary_subset_frontier hx.1, hx.2⟩
  have hμS_le : μS ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) • volume := by
    have h1 := hchart.map_snd_euclideanHausdorffMeasure_frontier_inter_le
    rw [Module.finrank_self, pow_one] at h1
    exact (Measure.map_mono (Measure.restrict_mono hR_sub_P le_rfl) Φ.measurable_snd_apply).trans h1
  have hμS_ac : μS ≪ volume :=
    (Measure.absolutelyContinuous_of_le hμS_le).trans
      (Measure.absolutelyContinuous_of_le_smul le_rfl)
  have hμS_fin : IsFiniteMeasure μS := ⟨by
    have hfin := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    have heq := TauCeti.PDE.euclideanSurfaceMeasure_restrict_reducedBoundary (Ω : Set R2)
    have hR_sub : R_bd ⊆ TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2) :=
      inter_subset_left
    calc μS univ = μHE[1] R_bd := by
          rw [Measure.map_apply Φ.measurable_snd_apply MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ]
      _ = ((μHE[1] : Measure R2).restrict
            (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2))) R_bd := by
          rw [Measure.restrict_apply hR_meas, inter_eq_self_of_subset_left hR_sub]
      _ = ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set R2)).restrict
            (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2))) R_bd := by rw [heq]
      _ ≤ TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set R2) (frontier (Ω : Set R2)) := by
          rw [Measure.restrict_apply hR_meas]
          exact measure_mono ((inter_subset_left.trans hR_sub_P).trans inter_subset_left)
      _ < ⊤ := hfin⟩
  have hμ_r : μS.restrict I ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) • (volume.restrict I) :=
    (Measure.restrict_mono subset_rfl hμS_le).trans_eq (Measure.restrict_smul _ _ _)
  have hμ_r_ac : μS.restrict I ≪ (volume.restrict I) :=
    (Measure.absolutelyContinuous_of_le hμ_r).trans (Measure.absolutelyContinuous_of_le_smul le_rfl)
  have hγ_of_Rbd : ∀ x ∈ R_bd, γ ((Φ x).snd) = x := fun x hx ↦ by
    apply Φ.injective; dsimp only [γ]
    rw [AffineIsometryEquiv.apply_symm_apply, TauCeti.normalGraphEmbedding_apply]
    apply WithLp.ofLp_injective 2
    ext1
    · exact (hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier
        (TauCeti.reducedBoundary_subset_frontier hx.1) hx.2).symm
    · rfl
  have hν_norm_μS : ∀ᵐ y ∂μS, ‖ν (γ y)‖ ≤ 1 := by
    change ∀ᵐ y ∂(((μHE[1] : Measure R2).restrict R_bd).map (fun x ↦ (Φ x).snd)),
      (fun y : ℝ ↦ ‖ν (γ y)‖ ≤ 1) y
    rw [ae_map_iff (p := fun y : ℝ ↦ ‖ν (γ y)‖ ≤ 1) Φ.measurable_snd_apply.aemeasurable
      (measurableSet_le (continuous_norm.measurable.comp
        (TauCeti.measurable_outerNormal.comp hγ_cont.measurable)) measurable_const)]
    filter_upwards [ae_restrict_mem hR_meas] with x hx
    rw [hγ_of_Rbd x hx, TauCeti.norm_outerNormal hx.1]
  exact ⟨hγ_cont, hR_meas, hμS_le, hμS_ac, hμS_fin, hμ_r, hμ_r_ac, hγ_of_Rbd, hν_norm_μS⟩

private lemma chart_boundary_flux_zero {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {L : ℝ≥0} {Φ : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {φ : ℝ → ℝ} {a b : ℝ}
    (hchart : (Ω : Set R2).IsLipschitzChartWith L Φ φ a b)
    (hab : 2 * (L : ℝ) * b < a)
    {b'' : ℝ} (hb''_pos : 0 < b'') (hb''_lt : b'' < b)
    {uχ : W1p volume Ω 1} (huχ : uχ ∈ w1p0Submodule volume Ω 1)
    {G : Lp R2 1 (volume.restrict (Ω : Set R2))}
    {u_fn : ℝ → R2 → ℝ} (hu_cd : ∀ t : ℝ, ContDiff ℝ 2 (u_fn t))
    (hG_L1 : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t) x - G x‖ else 0) (𝓝[>] 0) (𝓝 0))
    (hW_L1 : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖ else 0) (𝓝[>] 0) (𝓝 0))
    {t₀ : ℝ} (_ht₀_pos : 0 < t₀) :
    let γ : ℝ → R2 := fun y ↦ Φ.symm (TauCeti.normalGraphEmbedding φ y)
    let I : Set ℝ := Ioo (-b'') b''
    let R_bd : Set R2 :=
      TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2) ∩
        Φ ⁻¹' TauCeti.normalCylinder a b
    let μS : Measure ℝ := ((μHE[1] : Measure R2).restrict R_bd).map (fun x ↦ (Φ x).snd)
    let ν : R2 → R2 := TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2)
    ∃ tr_w : Lp R2 1 (volume.restrict I),
      Tendsto (fun t : ℝ ↦ ∫ y in I, ‖perpGradFn (u_fn t) (γ y) - tr_w y‖ ∂μS)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ᵐ y ∂(volume.restrict I), (μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ = 0) := by
  intro γ I R_bd μS ν
  have hbd : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hbd_c : IsCompact (closure (Ω : Set R2)) := hbd.isCompact_closure
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hgap : 0 < a - 2 * (L : ℝ) * b := by linarith
  have hb_pos : 0 < b := hchart.toIsLipschitzChart.radius_pos
  have hLb_nn : 0 ≤ (L : ℝ) * b := mul_nonneg hL_nn hb_pos.le
  let ε₀ : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  let ρ : ℝ := min ((a - 2 * (L : ℝ) * b) / 4) ((b - b'') / (2 * ε₀))
  have hρ_pos : 0 < ρ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hγ_cont : Continuous γ := by
    have heq : γ = fun y ↦ Φ.symm (WithLp.toLp 2 (φ y, y)) := by
      funext y; dsimp only [γ]; rw [TauCeti.normalGraphEmbedding_apply]
    rw [heq]
    exact Φ.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (hchart.toIsLipschitzChart.lipschitzWith.continuous.prodMk continuous_id))
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  let μI : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μI := ⟨by simp [μI, I]⟩
  have hw_mem : ∀ t : ℝ, MemLp (fun y ↦ perpGradFn (u_fn t) (γ y)) 1 μI := fun t ↦
    memLp_one_iff_integrable.mpr
      ((((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self)
  let w_trace : ℝ → Lp R2 1 μI := fun t ↦ (hw_mem t).toLp _
  have hCauchy : ∀ ε > 0, ∃ η > 0, ∀ t₁ ∈ Ioo (0 : ℝ) η, ∀ t₂ ∈ Ioo (0 : ℝ) η,
      ‖w_trace t₁ - w_trace t₂‖ < ε := by
    intro ε hε
    let A : ℝ := 4 * (1 + 1 / ε₀) * ((1 / ρ) * (1 + ε₀))
    let B : ℝ := 4 * (1 + 1 / ε₀) * ((1 + ε₀ ^ 2) / 2)
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    obtain ⟨η₁, hη₁, hW₁⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hW_L1) (ε / (4 * A)) (by positivity)
    obtain ⟨η₂, hη₂, hG₂⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hG_L1) (ε / (4 * B)) (by positivity)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hnorm : ‖w_trace t₁ - w_trace t₂‖ =
        ∫ y in I, ‖perpGradFn (u_fn t₁ - u_fn t₂) (γ y)‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (w_trace t₁) (w_trace t₂),
        (hw_mem t₁).coeFn_toLp, (hw_mem t₂).coeFn_toLp] with y hy h1 h2
      rw [hy, Pi.sub_apply, h1, h2]
      congr 1
      have hd1 := (hu_cd t₁).differentiable (by norm_num) (γ y)
      have hd2 := (hu_cd t₂).differentiable (by norm_num) (γ y)
      ext i; fin_cases i <;>
        simp [perpGradFn_def, partialDeriv, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
      ring
    rw [hnorm]
    have hest := oblique_trace_l1_le hbd hchart hab hb''_pos hb''_lt ((hu_cd t₁).sub (hu_cd t₂))
    have hW_tri : ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁ - u_fn t₂) x‖ ≤
        (∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁) x - perpGrad Ω uχ x‖) +
        (∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₂) x - perpGrad Ω uχ x‖) := by
      have hi : ∀ t : ℝ, IntegrableOn (fun x ↦ ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖)
          (Ω : Set R2) volume := fun t ↦
        ((((continuous_perpGradFn_of_two (hu_cd t)).continuousOn.integrableOn_compact
          hbd_c).mono_set subset_closure).sub (integrableOn_perpGrad Ω uχ)).norm
      rw [← integral_add (hi t₁) (hi t₂)]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ((hi t₁).add (hi t₂))
        (ae_of_all _ fun x ↦ ?_)
      have hpg_s : perpGradFn (u_fn t₁ - u_fn t₂) x =
          perpGradFn (u_fn t₁) x - perpGradFn (u_fn t₂) x := by
        have hd1 := (hu_cd t₁).differentiable (by norm_num) x
        have hd2 := (hu_cd t₂).differentiable (by norm_num) x
        ext i; fin_cases i <;>
          simp [perpGradFn_def, partialDeriv, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
        ring
      dsimp only; rw [hpg_s]
      exact (congrArg norm (by abel : perpGradFn (u_fn t₁) x - perpGradFn (u_fn t₂) x =
        (perpGradFn (u_fn t₁) x - perpGrad Ω uχ x) -
        (perpGradFn (u_fn t₂) x - perpGrad Ω uχ x))).trans_le (norm_sub_le _ _)
    have hG_tri : ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁ - u_fn t₂) x‖ ≤
        (∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁) x - G x‖) +
        (∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₂) x - G x‖) := by
      have hi : ∀ t : ℝ, IntegrableOn (fun x ↦ ‖td2Classical (u_fn t) x - G x‖)
          (Ω : Set R2) volume := fun t ↦
        ((((continuous_td2Classical_of_two (hu_cd t)).continuousOn.integrableOn_compact
          hbd_c).mono_set subset_closure).sub (L1.integrable_coeFn G)).norm
      rw [← integral_add (hi t₁) (hi t₂)]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ((hi t₁).add (hi t₂))
        (ae_of_all _ fun x ↦ ?_)
      have htd_s : td2Classical (u_fn t₁ - u_fn t₂) x =
          td2Classical (u_fn t₁) x - td2Classical (u_fn t₂) x := by
        have hp1 : ∀ k : Fin 2, partialDeriv k (u_fn t₁ - u_fn t₂) =
            fun p ↦ partialDeriv k (u_fn t₁) p - partialDeriv k (u_fn t₂) p := fun k ↦
          funext fun p ↦ by
            have hd1 := (hu_cd t₁).differentiable (by norm_num) p
            have hd2 := (hu_cd t₂).differentiable (by norm_num) p
            simp [partialDeriv, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
        have hp2 : ∀ j k : Fin 2, partialDeriv2 j k (u_fn t₁ - u_fn t₂) x =
            partialDeriv2 j k (u_fn t₁) x - partialDeriv2 j k (u_fn t₂) x := fun j k ↦ by
          have hd1 := (contDiff_one_partialDeriv_of_two (hu_cd t₁) k).differentiable one_ne_zero x
          have hd2 := (contDiff_one_partialDeriv_of_two (hu_cd t₂) k).differentiable one_ne_zero x
          change fderiv ℝ (partialDeriv k (u_fn t₁ - u_fn t₂)) x (EuclideanSpace.single j 1) = _
          rw [hp1 k]
          change fderiv ℝ (partialDeriv k (u_fn t₁) - partialDeriv k (u_fn t₂)) x
            (EuclideanSpace.single j 1) = _
          rw [(hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
          simp [partialDeriv2]
        ext i; fin_cases i <;> simp [td2Classical, hp2] <;> ring
      dsimp only; rw [htd_s]
      exact (congrArg norm (by abel : td2Classical (u_fn t₁) x - td2Classical (u_fn t₂) x =
        (td2Classical (u_fn t₁) x - G x) - (td2Classical (u_fn t₂) x - G x))).trans_le
        (norm_sub_le _ _)
    have h1W : ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁) x - perpGrad Ω uχ x‖ < ε / (4 * A) := by
      have hnn : 0 ≤ ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁) x - perpGrad Ω uχ x‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have := hW₁ ht₁.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁.1]
        exact lt_of_lt_of_le ht₁.2 (min_le_left _ _))
      simpa [Real.dist_eq, dite_eq_left ht₁.1, abs_of_nonneg hnn] using this
    have h2W : ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₂) x - perpGrad Ω uχ x‖ < ε / (4 * A) := by
      have hnn : 0 ≤ ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₂) x - perpGrad Ω uχ x‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have := hW₁ ht₂.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₂.1]
        exact lt_of_lt_of_le ht₂.2 (min_le_left _ _))
      simpa [Real.dist_eq, dite_eq_left ht₂.1, abs_of_nonneg hnn] using this
    have h1G : ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁) x - G x‖ < ε / (4 * B) := by
      have hnn : 0 ≤ ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁) x - G x‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have := hG₂ ht₁.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁.1]
        exact lt_of_lt_of_le ht₁.2 (min_le_right _ _))
      simpa [Real.dist_eq, dite_eq_left ht₁.1, abs_of_nonneg hnn] using this
    have h2G : ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₂) x - G x‖ < ε / (4 * B) := by
      have hnn : 0 ≤ ∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₂) x - G x‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have := hG₂ ht₂.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₂.1]
        exact lt_of_lt_of_le ht₂.2 (min_le_right _ _))
      simpa [Real.dist_eq, dite_eq_left ht₂.1, abs_of_nonneg hnn] using this
    have hest' : ∫ y in I, ‖perpGradFn (u_fn t₁ - u_fn t₂) (γ y)‖ ≤
        A * (∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁ - u_fn t₂) x‖) +
        B * (∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁ - u_fn t₂) x‖) :=
      calc ∫ y in I, ‖perpGradFn (u_fn t₁ - u_fn t₂) (γ y)‖
          ≤ 4 * (1 + 1 / ε₀) * ((1 / ρ) * (1 + ε₀) *
              (∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁ - u_fn t₂) x‖) +
              ((1 + ε₀ ^ 2) / 2) *
              (∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁ - u_fn t₂) x‖)) := hest
        _ = _ := by simp only [A, B]; ring
    have hA_bd : A * (∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁ - u_fn t₂) x‖) < ε / 2 := by
      calc A * (∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t₁ - u_fn t₂) x‖)
          < A * (ε / (4 * A) + ε / (4 * A)) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_lt hW_tri (add_lt_add h1W h2W)) hA
        _ = ε / 2 := by field_simp; ring
    have hB_bd : B * (∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁ - u_fn t₂) x‖) < ε / 2 := by
      calc B * (∫ x in (Ω : Set R2), ‖td2Classical (u_fn t₁ - u_fn t₂) x‖)
          < B * (ε / (4 * B) + ε / (4 * B)) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_lt hG_tri (add_lt_add h1G h2G)) hB
        _ = ε / 2 := by field_simp; ring
    linarith
  obtain ⟨tr_w, htr_tend⟩ : ∃ tr_w : Lp R2 1 μI, Tendsto w_trace (𝓝[>] 0) (𝓝 tr_w) := by
    have hC : Cauchy (Filter.map w_trace (𝓝[>] 0)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨η, hη, hηs⟩ := hCauchy ε hε
      refine ⟨w_trace '' Ioo (0 : ℝ) η, Filter.image_mem_map (Ioo_mem_nhdsGT hη), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [dist_eq_norm]; exact hηs t₁ ht₁ t₂ ht₂
    exact CompleteSpace.complete hC
  obtain ⟨_, hR_meas, _, hμS_ac, _, hμ_r, hμ_r_ac, hγ_of_Rbd, hν_norm_μS⟩ :=
    chart_surface_measure_props hΩ hchart I
  have htr_μS_tend : Tendsto (fun t : ℝ ↦
      ∫ y in I, ‖perpGradFn (u_fn t) (γ y) - tr_w y‖ ∂μS) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp htr_tend).const_mul
        ((L : ℝ) + 1))
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), L1.norm_eq_integral_norm]
    have hnorm_ae : ∫ y in I, ‖perpGradFn (u_fn t) (γ y) - tr_w y‖ ∂μS =
        ∫ y in I, ‖(w_trace t - tr_w) y‖ ∂μS := by
      refine integral_congr_ae ?_
      have hae_I : (fun y ↦ ‖perpGradFn (u_fn t) (γ y) - tr_w y‖) =ᵐ[μI]
          (fun y ↦ ‖(w_trace t - tr_w) y‖) := by
        filter_upwards [Lp.coeFn_sub (w_trace t) tr_w, (hw_mem t).coeFn_toLp] with y hsy h1y
        exact congrArg norm (by rw [hsy, Pi.sub_apply, h1y])
      exact hμ_r_ac.ae_eq hae_I
    rw [hnorm_ae]
    have hle_l : ∫⁻ y in I, ENNReal.ofReal ‖(w_trace t - tr_w) y‖ ∂μS ≤
        ENNReal.ofReal (((L : ℝ) + 1) * ∫ y in I, ‖(w_trace t - tr_w) y‖) := by
      calc ∫⁻ y in I, ENNReal.ofReal ‖(w_trace t - tr_w) y‖ ∂μS
          ≤ ∫⁻ y, ENNReal.ofReal ‖(w_trace t - tr_w) y‖
              ∂(((L + 1 : ℝ≥0) : ℝ≥0∞) • μI) := lintegral_mono' hμ_r le_rfl
        _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal ‖(w_trace t - tr_w) y‖ ∂μI := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ = ENNReal.ofReal (((L : ℝ) + 1) * ∫ y in I, ‖(w_trace t - tr_w) y‖) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn (w_trace t - tr_w)).norm
                (ae_of_all _ fun _ ↦ norm_nonneg _),
              show ((L + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((L : ℝ) + 1) by
                rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; norm_cast,
              ← ENNReal.ofReal_mul (by positivity)]
    have hi_S : IntegrableOn (fun y ↦ ‖(w_trace t - tr_w) y‖) I μS :=
      ((L1.integrable_coeFn (w_trace t - tr_w)).norm.smul_measure ENNReal.coe_ne_top).mono_measure
        hμ_r
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ norm_nonneg _))]
    rwa [ofReal_integral_eq_lintegral_ofReal hi_S (ae_of_all _ fun _ ↦ norm_nonneg _)]
  have hν_meas : Measurable ν := TauCeti.measurable_outerNormal
  have hΦ_euc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : R2 ↦ euclid2ToProd.symm (Φ p)) := by
    have heq : (fun p : R2 ↦ euclid2ToProd.symm (Φ p)) = fun p ↦
        (Φ.linearIsometryEquiv.trans euclid2ToProd.symm) p + euclid2ToProd.symm (Φ 0) := by
      funext p
      have hm := Φ.map_vadd 0 p
      simp only [vadd_eq_add, add_zero] at hm
      rw [hm, map_add]; rfl
    rw [heq]
    exact (Φ.linearIsometryEquiv.trans euclid2ToProd.symm).toContinuousLinearMap.contDiff.add
      contDiff_const
  have hfst_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : R2 ↦ (Φ p).fst) := by
    have heq : (fun p : R2 ↦ (Φ p).fst) =
        fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (euclid2ToProd.symm (Φ p)) :=
      funext fun p ↦ (euclid2ToProd_symm_zero (Φ p)).symm
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hΦ_euc_cd
  have hsnd_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : R2 ↦ (Φ p).snd) := by
    have heq : (fun p : R2 ↦ (Φ p).snd) =
        fun p ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (euclid2ToProd.symm (Φ p)) :=
      funext fun p ↦ (euclid2ToProd_symm_one (Φ p)).symm
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hΦ_euc_cd
  have hρS_flux_zero : ∀ᵐ y ∂μI, (μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ = 0 := by
    have htr_μS : IntegrableOn (fun y ↦ ⟪tr_w y, ν (γ y)⟫_ℝ) I μS := by
      refine (((L1.integrable_coeFn tr_w).norm.smul_measure ENNReal.coe_ne_top).mono_measure
        hμ_r).mono'
        (((L1.integrable_coeFn tr_w).aestronglyMeasurable.mono_ac hμ_r_ac).inner
          (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae hν_norm_μS] with y hy
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
    have hloc : LocallyIntegrableOn
        (fun y ↦ (μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ) I volume := by
      have hi_ind : Integrable (I.indicator fun y ↦ ⟪tr_w y, ν (γ y)⟫_ℝ) μS :=
        (integrable_indicator_iff hI_meas).mpr htr_μS
      have hi_vol : Integrable
          (fun y ↦ (μS.rnDeriv volume y).toReal *
            I.indicator (fun z ↦ ⟪tr_w z, ν (γ z)⟫_ℝ) y) volume :=
        (integrable_toReal_rnDeriv_mul_iff hμS_ac).mpr hi_ind
      have hi_on : IntegrableOn
          (fun y ↦ (μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ) I volume :=
        hi_vol.integrableOn.congr_fun
          (fun y hy ↦ by simp [indicator_of_mem hy]) hI_meas
      exact hi_on.locallyIntegrableOn
    rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ϕ hϕ hϕc hϕs ↦ ?_
    have hLb'' : (L : ℝ) * b'' ≤ (L : ℝ) * b := mul_le_mul_of_nonneg_left hb''_lt.le hL_nn
    obtain ⟨χ₁, hχ₁_cd, hχ₁_c, hχ₁_one, hχ₁_sub⟩ :=
      exists_smooth_1d_cutoff (a := a) (r := (L : ℝ) * b'' + (a - 2 * (L : ℝ) * b) / 4)
        (add_nonneg (mul_nonneg hL_nn hb''_pos.le) (by linarith [hgap]))
        (by linarith [hLb'', hLb_nn, hgap, hab])
    let η : R2 → ℝ := fun p ↦ χ₁ (Φ p).fst * ϕ (Φ p).snd
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := (hχ₁_cd.comp hfst_cd).mul (hϕ.comp hsnd_cd)
    have hη_c : HasCompactSupport η := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((hχ₁_c.prod hϕc).image (Φ.symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ ℝ)))
        fun p hp ↦ ?_
      simp only [Function.mem_support, η, mul_ne_zero_iff] at hp
      refine ⟨((Φ p).fst, (Φ p).snd), ⟨subset_tsupport _ hp.1, subset_tsupport _ hp.2⟩, ?_⟩
      change Φ.symm (WithLp.toLp 2 ((Φ p).fst, (Φ p).snd)) = p
      have heqp : WithLp.toLp 2 ((Φ p).fst, (Φ p).snd) = Φ p :=
        WithLp.ofLp_injective 2 rfl
      rw [heqp, Φ.symm_apply_apply]
    obtain ⟨Mϕ, hMϕ⟩ := hϕc.exists_bound_of_continuous hϕ.continuous
    have hbd_η : ∀ (t : ℝ),
        ∫ y in I, ϕ y * ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ ∂μS =
        ∫ x in (Ω : Set R2), ⟪∇ η x, perpGradFn (u_fn t) x⟫_ℝ := by
      intro t
      have hη1 : ContDiff ℝ 1 η := hη_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      have hdiv := hΩ.integral_trace_fderiv_eq_integral_inner_outerNormal
        isOpen_univ (subset_univ _)
        (φ := fun p ↦ η p • perpGradFn (u_fn t) p)
        ((hη1.smul (contDiff_one_perpGradFn_of_two (hu_cd t))).contDiffOn)
      rw [← integral_congr_ae (ae_of_all _ fun x ↦
        trace_fderiv_smul_perpGradFn (hu_cd t) hη1 x), hdiv]
      have heq_s : ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
            ⟪η x • perpGradFn (u_fn t) x, ν x⟫_ℝ ∂(μHE[1] : Measure R2) =
          ∫ x in R_bd, η x * ⟪perpGradFn (u_fn t) x, ν x⟫_ℝ ∂(μHE[1] : Measure R2) := by
        calc _ = ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
                R_bd.indicator (fun x ↦ η x * ⟪perpGradFn (u_fn t) x, ν x⟫_ℝ) x
                ∂(μHE[1] : Measure R2) := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary] with x hx
              by_cases hxR : x ∈ R_bd
              · simp [indicator_of_mem hxR, inner_smul_left]
              · have hη0 : η x = 0 := by
                  by_contra hne
                  simp only [η, mul_ne_zero_iff] at hne
                  have h1 := hχ₁_sub (subset_tsupport _ hne.1)
                  have h2 := hϕs (subset_tsupport _ hne.2)
                  refine hxR ⟨hx, ?_⟩
                  rw [Set.mem_preimage, TauCeti.mem_normalCylinder]
                  refine ⟨h1.1, h1.2, ?_⟩
                  rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
                simp [indicator_of_notMem hxR, hη0]
          _ = _ := by
              rw [setIntegral_indicator hR_meas, inter_eq_self_of_subset_right inter_subset_left]
      rw [heq_s]
      have hmeas_ind : AEStronglyMeasurable (I.indicator fun y ↦
          ϕ y * ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ) μS := by
        rw [aestronglyMeasurable_indicator_iff hI_meas]
        exact hϕ.continuous.aestronglyMeasurable.mul
          (((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).aestronglyMeasurable.inner
            (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable)
      have hmap_eq : ∫ y in I, ϕ y * ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ ∂μS =
          ∫ x in R_bd, ϕ (Φ x).snd * ⟪perpGradFn (u_fn t) x, ν x⟫_ℝ ∂(μHE[1] : Measure R2) := by
        rw [← integral_indicator hI_meas,
          integral_map Φ.measurable_snd_apply.aemeasurable hmeas_ind]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hR_meas] with x hx
        by_cases hxI : (Φ x).snd ∈ I
        · have hγx : γ (Φ x).snd = x := hγ_of_Rbd x hx
          simp [indicator_of_mem hxI, hγx]
        · have hϕ0 : ϕ (Φ x).snd = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hxI (hϕs hm)
          simp [indicator_of_notMem hxI, hϕ0]
      rw [hmap_eq]
      refine setIntegral_congr_fun hR_meas fun x hx ↦ ?_
      by_cases hxI : (Φ x).snd ∈ I
      · have hφx : |(Φ x).fst| ≤ (L : ℝ) * b'' + (a - 2 * (L : ℝ) * b) / 4 := by
          have hf := hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier
            (TauCeti.reducedBoundary_subset_frontier hx.1) hx.2
          have hl := hchart.toIsLipschitzChart.lipschitzWith.dist_le_mul (Φ x).snd 0
          rw [hchart.apply_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hl
          rw [hf]
          exact hl.trans (by linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr hxI).le hL_nn])
        simp [η, hχ₁_one _ hφx]
      · have hϕ0 : ϕ (Φ x).snd = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxI (hϕs hm)
        simp [η, hϕ0]
    have hRHS_0 : Tendsto (fun t : ℝ ↦
        ∫ x in (Ω : Set R2), ⟪∇ η x, perpGradFn (u_fn t) x⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
      have h0 := integral_inner_grad_perpGrad_eq_zero hΩ hη_cd hη_c huχ
      obtain ⟨Mη, hMη⟩ := (hη_c.fderiv ℝ).exists_bound_of_continuous
        ((hη_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right (m := 0)
          (by norm_num)).continuous
      have ht_lim : Tendsto (fun t : ℝ ↦ max Mη 0 *
          (if _ht : 0 < t then
            ∫ x in (Ω : Set R2), ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖ else 0))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using hW_L1.const_mul (max Mη 0)
      have hgoal : Tendsto (fun t : ℝ ↦
          ∫ x in (Ω : Set R2), ⟪∇ η x, perpGradFn (u_fn t) x⟫_ℝ) (𝓝[>] 0)
          (𝓝 (∫ x in (Ω : Set R2), ⟪∇ η x, perpGrad Ω uχ x⟫_ℝ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' ?_ ht_lim
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        rw [dite_eq_left ht', Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
        have hg_bd : ∀ x : R2, ‖∇ η x‖ ≤ max Mη 0 := fun x ↦ by
          rw [show ‖∇ η x‖ = ‖fderiv ℝ η x‖ from (InnerProductSpace.toDual ℝ R2).symm.norm_map _]
          exact (hMη x).trans (le_max_left _ _)
        have hg_c : Continuous (∇ η) := (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
          ((hη_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right (m := 0)
            (by norm_num)).continuous
        have hi1 : IntegrableOn (fun x ↦ ⟪∇ η x, perpGradFn (u_fn t) x⟫_ℝ) (Ω : Set R2) volume :=
          ((hg_c.inner (continuous_perpGradFn_of_two (hu_cd t))).continuousOn.integrableOn_compact
            hbd_c).mono_set subset_closure
        have hi2 : IntegrableOn (fun x ↦ ⟪∇ η x, perpGrad Ω uχ x⟫_ℝ) (Ω : Set R2) volume :=
          ((integrableOn_perpGrad Ω uχ).norm.const_mul (max Mη 0)).mono'
            (hg_c.aestronglyMeasurable.inner (integrableOn_perpGrad Ω uχ).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hg_bd x) (norm_nonneg _)))
        have hdiff_i : IntegrableOn (fun x ↦ ‖perpGradFn (u_fn t) x - perpGrad Ω uχ x‖)
            (Ω : Set R2) volume :=
          ((((continuous_perpGradFn_of_two (hu_cd t)).continuousOn.integrableOn_compact
            hbd_c).mono_set subset_closure).sub (integrableOn_perpGrad Ω uχ)).norm
        rw [← integral_sub hi1 hi2, ← integral_const_mul]
        refine abs_integral_le_integral_abs.trans
          (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hdiff_i.const_mul _)
            (ae_of_all _ fun x ↦ by
              dsimp only; rw [← inner_sub_right]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hg_bd x) (norm_nonneg _))))
      exact by rwa [h0] at hgoal
    have hLHS_lim : Tendsto (fun t : ℝ ↦
        ∫ y in I, ϕ y * ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ ∂μS) (𝓝[>] 0)
        (𝓝 (∫ y in I, ϕ y * ⟪tr_w y, ν (γ y)⟫_ℝ ∂μS)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using htr_μS_tend.const_mul (max Mϕ 0))
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      have hpg_i : IntegrableOn (fun y ↦ perpGradFn (u_fn t) (γ y)) I μS :=
        (((((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self).smul_measure ENNReal.coe_ne_top).mono_measure
          hμ_r
      have htr_i : IntegrableOn (tr_w : ℝ → R2) I μS :=
        ((L1.integrable_coeFn tr_w).smul_measure ENNReal.coe_ne_top).mono_measure hμ_r
      have hdiff_i : IntegrableOn (fun y ↦ ‖perpGradFn (u_fn t) (γ y) - tr_w y‖) I μS :=
        (hpg_i.sub htr_i).norm
      have hi1 : IntegrableOn (fun y ↦ ϕ y * ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ) I μS := by
        refine (hpg_i.norm.const_mul (max Mϕ 0)).mono'
          (hϕ.continuous.aestronglyMeasurable.mul
            (((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).aestronglyMeasurable.inner
              (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_of_ae hν_norm_μS] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMϕ y).trans (le_max_left _ _))
          ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
          (abs_nonneg _) (le_max_right _ _)
      have hi2 : IntegrableOn (fun y ↦ ϕ y * ⟪tr_w y, ν (γ y)⟫_ℝ) I μS := by
        refine (htr_i.norm.const_mul (max Mϕ 0)).mono'
          (hϕ.continuous.aestronglyMeasurable.mul
            (((L1.integrable_coeFn tr_w).aestronglyMeasurable.mono_ac hμ_r_ac).inner
              (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_of_ae hν_norm_μS] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMϕ y).trans (le_max_left _ _))
          ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
          (abs_nonneg _) (le_max_right _ _)
      rw [← integral_sub hi1 hi2, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hdiff_i.const_mul _) ?_)
      filter_upwards [ae_restrict_of_ae hν_norm_μS] with y hy
      rw [← mul_sub, ← inner_sub_left, abs_mul]
      exact mul_le_mul ((hMϕ y).trans (le_max_left _ _))
        ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
        (abs_nonneg _) (le_max_right _ _)
    have hzero_S : ∫ y in I, ϕ y * ⟪tr_w y, ν (γ y)⟫_ℝ ∂μS = 0 :=
      tendsto_nhds_unique (hLHS_lim.congr fun t ↦ hbd_η t) hRHS_0
    have hto_vol : ∫ y : ℝ, ϕ y • ((μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ) =
        ∫ y in I, ϕ y * ⟪tr_w y, ν (γ y)⟫_ℝ ∂μS := by
      have h1 : ∫ y : ℝ, ϕ y • ((μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ) =
          ∫ y in I, (μS.rnDeriv volume y).toReal * (ϕ y * ⟪tr_w y, ν (γ y)⟫_ℝ) := by
        rw [← integral_indicator hI_meas]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hyI : y ∈ I
        · simp only [indicator_of_mem hyI, smul_eq_mul]; ring
        · simp [indicator_of_notMem hyI, image_eq_zero_of_notMem_tsupport fun hm ↦ hyI (hϕs hm)]
      rw [h1, setIntegral_toReal_rnDeriv_mul hμS_ac hI_meas]
    rw [hto_vol, hzero_S]
  exact ⟨tr_w, htr_μS_tend, hρS_flux_zero⟩

/-- For a bounded Lipschitz domain `Ω` and a cutoff `χ ∈ 𝓓(⊤, ℝ)` supported inside a shortened
Lipschitz boundary chart cylinder, `∫_Ω ⟪Z, TD²(χ u)⟫ = 0`. -/
theorem chart_cutoff_eq_zero {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U)
    (hpde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0)
    (hbc : ∀ᵐ y ∂(μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)),
      smoothBC Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y) = 0)
    {L : ℝ≥0} {Φ : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {φ : ℝ → ℝ} {a b : ℝ}
    (hchart : (Ω : Set R2).IsLipschitzChartWith L Φ φ a b)
    (hab : 2 * (L : ℝ) * b < a)
    (χ : 𝓓((⊤ : Opens R2), ℝ))
    (hχ_sub : tsupport (χ : R2 → ℝ) ⊆ Φ ⁻¹' TauCeti.normalCylinder (a - 2 * (L : ℝ) * b) b)
    {u : W1p volume Ω 1} (hu : u ∈ w1p0Submodule volume Ω 1)
    {G : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hG : HasDistTD2L1 Ω (smoothSMul χ u) G) :
    ∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ = 0 := by
  let uχ := smoothSMul χ u
  have huχ : uχ ∈ w1p0Submodule volume Ω 1 := smoothSMul_mem_w1p0 χ hu
  have hbd : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hbd_c : IsCompact (closure (Ω : Set R2)) := hbd.isCompact_closure
  obtain ⟨MZ, hMZ⟩ := hbd_c.exists_bound_of_continuousOn (hZ.continuousOn.mono hsub)
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hgap : 0 < a - 2 * (L : ℝ) * b := by linarith
  have hb_pos : 0 < b := hchart.toIsLipschitzChart.radius_pos
  have hLb_nn : 0 ≤ (L : ℝ) * b := mul_nonneg hL_nn hb_pos.le
  obtain ⟨a', b', ha'_pos, ha'_lt, hb'_pos, hb'_lt, hχ_in⟩ :=
    exists_inner_cylinder_of_compact χ.hasCompactSupport hgap hb_pos hχ_sub
  let b'' : ℝ := (b' + b) / 2
  have hb''_gt : b' < b'' := by dsimp only [b'']; linarith
  have hb''_lt : b'' < b := by dsimp only [b'']; linarith
  have hb''_pos : 0 < b'' := by dsimp only [b'']; linarith
  let e_in : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))
  let δ : ℝ → ℝ := fun t ↦ t / (32 * ((L : ℝ) + 1))
  have hδ_pos : ∀ t > 0, 0 < δ t := fun t ht ↦ div_pos ht (by positivity)
  have hδ_le_t : ∀ t > 0, δ t ≤ t / 32 := fun t ht ↦
    div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
  let u_fn : ℝ → R2 → ℝ := fun t ↦
    if ht : 0 < t then shiftMollFn uχ huχ (t • e_in) (δ t) (hδ_pos t ht) else 0
  let t₀ : ℝ := min (min ((a - 2 * (L : ℝ) * b - a') / 4) ((b'' - b') / 4))
    (min ((a - 2 * (L : ℝ) * b) / 4) (1 : ℝ))
  have ht₀_pos : 0 < t₀ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) one_pos)
  obtain ⟨hval_zero_far, hu_cd, hG_L1, hW_L1, hLHS, hDiv_tend⟩ :=
    chart_moll_volume_tendsto hΩ hU hsub hZ hpde hchart hab ha'_pos ha'_lt hb'_pos hb''_gt
      hb''_lt χ hχ_in hu hG
  obtain ⟨tr_w, htr_μS_tend, hρS_flux_zero⟩ :=
    chart_boundary_flux_zero hΩ hchart hab hb''_pos hb''_lt huχ hu_cd hG_L1 hW_L1 ht₀_pos
  let γ : ℝ → R2 := fun y ↦ Φ.symm (TauCeti.normalGraphEmbedding φ y)
  let I : Set ℝ := Ioo (-b'') b''
  let R_bd : Set R2 :=
    TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2) ∩
      Φ ⁻¹' TauCeti.normalCylinder a b
  let P_bd : Set R2 := frontier (Ω : Set R2) ∩ Φ ⁻¹' TauCeti.normalCylinder a b
  let μS : Measure ℝ := ((μHE[1] : Measure R2).restrict R_bd).map (fun x ↦ (Φ x).snd)
  let ν : R2 → R2 := TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2)
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  let μI : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μI := ⟨by simp [μI, I]⟩
  obtain ⟨hγ_cont, hR_meas, _, hμS_ac, _, hμ_r, hμ_r_ac, hγ_of_Rbd, hν_norm_μS⟩ :=
    chart_surface_measure_props hΩ hchart I
  have hν_meas : Measurable ν := TauCeti.measurable_outerNormal
  have hpg_zero_outside : ∀ (t : ℝ) (ht : 0 < t), t < t₀ →
      ∀ x ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
      x ∉ R_bd ∨ (Φ x).snd ∉ I → perpGradFn (u_fn t) x = 0 := by
    intro t ht htl x hxR hnot
    have htl1 : t < (a - 2 * (L : ℝ) * b - a') / 4 :=
      lt_of_lt_of_le htl ((min_le_left _ _).trans (min_le_left _ _))
    have htl2 : t < (b'' - b') / 4 :=
      lt_of_lt_of_le htl ((min_le_left _ _).trans (min_le_right _ _))
    have hδl : δ t ≤ t / 32 := hδ_le_t t ht
    have hfar_x : ¬ (|(Φ x).fst| < a' + 2 * t + 2 * δ t ∧ |(Φ x).snd| < b' + 2 * δ t) := by
      intro hin
      have h1 := abs_lt.mp hin.1
      have h2 := abs_lt.mp hin.2
      have hxC : Φ x ∈ TauCeti.normalCylinder a b := by
        rw [TauCeti.mem_normalCylinder]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hyI : (Φ x).snd ∈ I := abs_lt.mp (by linarith [hin.2])
      cases hnot with
      | inl hnr => exact hnr ⟨hxR, hxC⟩
      | inr hnI => exact hnI hyI
    have hev : u_fn t =ᶠ[𝓝 x] 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (lt_min ht (hδ_pos t ht)))
        fun q hq ↦ ?_
      refine hval_zero_far t ht htl q fun hqin ↦ ?_
      have hd : ‖Φ q - Φ x‖ < min t (δ t) := by
        rw [← dist_eq_norm, Φ.dist_map]; exact mem_ball.mp hq
      have h1 : |(Φ x).fst - (Φ q).fst| < t := by
        have := (abs_fst_le_norm_lp (Φ q - Φ x)).trans_lt (hd.trans_le (min_le_left _ _))
        rwa [show (Φ q - Φ x).fst = (Φ q).fst - (Φ x).fst from rfl, abs_sub_comm] at this
      have h2 : |(Φ x).snd - (Φ q).snd| < δ t := by
        have := (abs_snd_le_norm_lp (Φ q - Φ x)).trans_lt (hd.trans_le (min_le_right _ _))
        rwa [show (Φ q - Φ x).snd = (Φ q).snd - (Φ x).snd from rfl, abs_sub_comm] at this
      have h1' := abs_lt.mp h1
      have h2' := abs_lt.mp h2
      have hq1 := abs_lt.mp hqin.1
      have hq2 := abs_lt.mp hqin.2
      exact hfar_x ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    ext i; fin_cases i <;> simp [perpGradFn_def, partialDeriv, hev.fderiv_eq]
  have hBdry_0 : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
          ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ ∂(μHE[1] : Measure R2)
      else 0) (𝓝[>] 0) (𝓝 0) := by
    have hγ_cl : ∀ y ∈ I, γ y ∈ closure (Ω : Set R2) := fun y hy ↦ by
      have hLb'' : (L : ℝ) * b'' ≤ (L : ℝ) * b := mul_le_mul_of_nonneg_left hb''_lt.le hL_nn
      have hφy : |φ y| ≤ (L : ℝ) * b'' := by
        have h := hchart.toIsLipschitzChart.lipschitzWith.dist_le_mul y 0
        rw [hchart.apply_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (abs_lt.mpr hy).le hL_nn)
      have hzC : Φ (γ y) ∈ TauCeti.normalCylinder a b := by
        dsimp only [γ]
        rw [AffineIsometryEquiv.apply_symm_apply, TauCeti.normalGraphEmbedding_apply,
          TauCeti.mem_normalCylinder]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        exact ⟨by linarith [(abs_le.mp hφy).1], by linarith [(abs_le.mp hφy).2],
          by rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      refine (hchart.toIsLipschitzChart.mem_closure_iff hzC).mpr ?_
      dsimp only [γ]
      rw [AffineIsometryEquiv.apply_symm_apply, TauCeti.normalGraphEmbedding_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, le_refl]
    have hS_cont : AEStronglyMeasurable
        (fun y ↦ ⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ) (μS.restrict I) := by
      have hZ_meas : AEStronglyMeasurable (fun y ↦ Z (γ y)) (μS.restrict I) :=
        ((hZ.continuousOn.mono hsub).comp hγ_cont.continuousOn hγ_cl).aestronglyMeasurable hI_meas
      have hν_m : AEStronglyMeasurable (fun y ↦ ν (γ y)) (μS.restrict I) :=
        (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable
      have hsn_cont : Continuous (fun p : R2 × R2 ↦
          mkR2 (p.1 0 * p.2 0 - p.1 1 * p.2 1) (-(p.1 1 * p.2 0) - p.1 0 * p.2 1)) := by
        have hp : ∀ (f : R2 × R2 → R2) (i : Fin 2), Continuous f → Continuous (fun p ↦ f p i) :=
          fun f i hf ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf
        have h0 := ((hp _ 0 continuous_fst).mul (hp _ 0 continuous_snd)).sub
          ((hp _ 1 continuous_fst).mul (hp _ 1 continuous_snd))
        have h1 := ((hp _ 1 continuous_fst).mul (hp _ 0 continuous_snd)).neg.sub
          ((hp _ 0 continuous_fst).mul (hp _ 1 continuous_snd))
        have heq : (fun p : R2 × R2 ↦
            mkR2 (p.1 0 * p.2 0 - p.1 1 * p.2 1) (-(p.1 1 * p.2 0) - p.1 0 * p.2 1)) =
            fun p ↦ (p.1 0 * p.2 0 - p.1 1 * p.2 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (-(p.1 1 * p.2 0) - p.1 0 * p.2 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          funext p; ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]
        rw [heq]
        exact (h0.smul continuous_const).add (h1.smul continuous_const)
      have hsn_m : AEStronglyMeasurable (fun y ↦ stressNormal Z (γ y) (ν (γ y))) (μS.restrict I) :=
        hsn_cont.comp_aestronglyMeasurable (hZ_meas.prodMk hν_m)
      exact hsn_m.inner hν_m
    have hS_bd_ae : ∀ᵐ y ∂μS.restrict I,
        |⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ| ≤ 2 * max MZ 0 := by
      filter_upwards [ae_restrict_mem hI_meas, ae_restrict_of_ae hν_norm_μS] with y hyI hy
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
          (norm_stressNormal_le (hMZ _ (hγ_cl y hyI)) hy))
    let g_bd : ℝ → ℝ := fun y ↦
      ⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ * ⟪tr_w y, ν (γ y)⟫_ℝ
    have hg_zero : ∫ y in I, g_bd y ∂μS = 0 := by
      have h1 : ∫ y in I, g_bd y ∂μS =
          ∫ y in I, (μS.rnDeriv volume y).toReal * g_bd y :=
        (setIntegral_toReal_rnDeriv_mul hμS_ac hI_meas).symm
      rw [h1]
      refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
      filter_upwards [hρS_flux_zero] with y hy
      simp only [g_bd]
      rw [show (μS.rnDeriv volume y).toReal *
          (⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ * ⟪tr_w y, ν (γ y)⟫_ℝ) =
          ⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ *
            ((μS.rnDeriv volume y).toReal * ⟪tr_w y, ν (γ y)⟫_ℝ) by ring, hy, mul_zero]
    have hbd_goal : Tendsto (fun t : ℝ ↦ if _ht : 0 < t then
          ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
            ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ ∂(μHE[1] : Measure R2)
        else 0) (𝓝[>] 0) (𝓝 (∫ y in I, g_bd y ∂μS)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by
        simpa only [mul_zero] using htr_μS_tend.const_mul (2 * max MZ 0))
      filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
      rw [dite_eq_left ht.1, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
      have hSurf_eq : ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
            ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ ∂(μHE[1] : Measure R2) =
          ∫ y in I, ⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ *
            ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ ∂μS := by
        have h1 : ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
              ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ ∂(μHE[1] : Measure R2) =
            ∫ x in R_bd, ⟪stressNormal Z x (ν x), ν x⟫_ℝ *
              ⟪perpGradFn (u_fn t) x, ν x⟫_ℝ ∂(μHE[1] : Measure R2) := by
          calc _ = ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
                  R_bd.indicator (fun x ↦ ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ) x
                  ∂(μHE[1] : Measure R2) := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary] with x hx
                by_cases hxR : x ∈ R_bd
                · simp [indicator_of_mem hxR]
                · simp [indicator_of_notMem hxR, hpg_zero_outside t ht.1 ht.2 x hx (Or.inl hxR)]
            _ = ∫ x in R_bd, ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ
                  ∂(μHE[1] : Measure R2) := by
                rw [setIntegral_indicator hR_meas, inter_eq_self_of_subset_right inter_subset_left]
            _ = _ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_of_ae
                    ((ae_restrict_iff' TauCeti.measurableSet_reducedBoundary).mp hbc),
                  ae_restrict_mem hR_meas] with x hxbc hxR
                exact inner_stressNormal_eq_normal_of_bc (TauCeti.norm_outerNormal hxR.1)
                  (hxbc hxR.1) _
        rw [h1, ← integral_indicator hI_meas]
        have hmeas_ind : AEStronglyMeasurable (I.indicator fun y ↦
            ⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ *
              ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ) μS := by
          rw [aestronglyMeasurable_indicator_iff hI_meas]
          exact hS_cont.mul
            (((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).aestronglyMeasurable.inner
              (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable)
        rw [integral_map Φ.measurable_snd_apply.aemeasurable hmeas_ind]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hR_meas] with x hx
        by_cases hxI : (Φ x).snd ∈ I
        · have hγx : γ (Φ x).snd = x := hγ_of_Rbd x hx
          simp [indicator_of_mem hxI, hγx]
        · simp [indicator_of_notMem hxI, hpg_zero_outside t ht.1 ht.2 x hx.1 (Or.inr hxI)]
      have hpg_i : IntegrableOn (fun y ↦ perpGradFn (u_fn t) (γ y)) I μS :=
        (((((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).continuousOn
          |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).smul_measure
          ENNReal.coe_ne_top).mono_measure hμ_r
      have htr_i : IntegrableOn (tr_w : ℝ → R2) I μS :=
        ((L1.integrable_coeFn tr_w).smul_measure ENNReal.coe_ne_top).mono_measure hμ_r
      have hdiff_i : IntegrableOn (fun y ↦ ‖perpGradFn (u_fn t) (γ y) - tr_w y‖) I μS :=
        (hpg_i.sub htr_i).norm
      have hi1 : IntegrableOn (fun y ↦
          ⟪stressNormal Z (γ y) (ν (γ y)), ν (γ y)⟫_ℝ *
            ⟪perpGradFn (u_fn t) (γ y), ν (γ y)⟫_ℝ) I μS := by
        refine (hpg_i.norm.const_mul (2 * max MZ 0)).mono'
          (hS_cont.mul
            (((continuous_perpGradFn_of_two (hu_cd t)).comp hγ_cont).aestronglyMeasurable.inner
              (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable)) ?_
        filter_upwards [hS_bd_ae, ae_restrict_of_ae hν_norm_μS] with y hS hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hS
          ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
          (abs_nonneg _) (by positivity)
      have hi2 : IntegrableOn g_bd I μS := by
        refine (htr_i.norm.const_mul (2 * max MZ 0)).mono'
          (hS_cont.mul (((L1.integrable_coeFn tr_w).aestronglyMeasurable.mono_ac hμ_r_ac).inner
            (hν_meas.comp hγ_cont.measurable).aestronglyMeasurable)) ?_
        filter_upwards [hS_bd_ae, ae_restrict_of_ae hν_norm_μS] with y hS hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hS
          ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
          (abs_nonneg _) (by positivity)
      rw [hSurf_eq, ← integral_sub hi1 hi2, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hdiff_i.const_mul _) ?_)
      filter_upwards [hS_bd_ae, ae_restrict_of_ae hν_norm_μS] with y hS hy
      simp only [g_bd]
      rw [← mul_sub, ← inner_sub_left, abs_mul]
      exact mul_le_mul hS
        ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
        (abs_nonneg _) (by positivity)
    exact by rwa [hg_zero] at hbd_goal
  have hev_gg : (fun t : ℝ ↦ if _ht : 0 < t then
        ∫ x in (Ω : Set R2), ⟪Z x, td2Classical (u_fn t) x⟫_ℝ else 0) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦
        (if _ht : 0 < t then
          ∫ x in TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2),
            ⟪stressNormal Z x (ν x), perpGradFn (u_fn t) x⟫_ℝ ∂(μHE[1] : Measure R2)
        else 0) -
        (if _ht : 0 < t then
          ∫ x in (Ω : Set R2), ⟪divS Z x, perpGradFn (u_fn t) x⟫_ℝ else 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [dite_eq_left ht', dite_eq_left ht', dite_eq_left ht']
    exact smooth_inner_td2_eq_surface_sub_divS hΩ hU hsub hZ (hu_cd t)
  have hRHS := hBdry_0.sub hDiv_tend
  rw [sub_zero] at hRHS
  exact tendsto_nhds_unique (hLHS.congr' hev_gg) hRHS

/-- **Weak Euler–Lagrange orthogonality for smooth extremal fields on bounded Lipschitz domains.**
If `Z ∈ C²(U; ℝ²)` (`U ⊇ closure Ω`) satisfies `smoothELOp Z = 0` on `Ω` and `smoothBC Z ν = 0`
`μHE[1]`-a.e. on `∂*Ω`, then for every `u ∈ W^{1,1}_0(Ω)` with `HasDistTD2L1 Ω u G`,
`∫ x in Ω, ⟪Z x, G x⟫_ℝ = 0`. -/
theorem integral_inner_td2_eq_zero_of_smooth_BC {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U)
    (hpde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0)
    (hbc : ∀ᵐ y ∂(μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)),
      smoothBC Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y) = 0)
    {u : W1p volume Ω 1} (hu : u ∈ w1p0Submodule volume Ω 1)
    {G : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hG : HasDistTD2L1 Ω u G) :
    ∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ = 0 := by
  have hbd : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hbd_c : IsCompact (closure (Ω : Set R2)) := hbd.isCompact_closure
  obtain ⟨MZ, hMZ⟩ := hbd_c.exists_bound_of_continuousOn (hZ.continuousOn.mono hsub)
  obtain ⟨L, hLip, hbd_p⟩ := exists_isLipschitzDomainWith_euclid2Prod hΩ
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hcharts, hψ₀, hψ, hsum⟩ :=
    hLip.exists_contDiff_partitionOfUnity hbd_p
  let ψ₀_tf : 𝓓(Ω, ℝ) :=
    { toFun := fun x ↦ ψ₀ (euclid2ToProd x)
      contDiff' := hψ₀.1.comp euclid2ToProd.contDiff
      hasCompactSupport' := hψ₀.2.2.1.comp_homeomorph euclid2ToProd.toHomeomorph
      tsupport_subset' := fun x hx ↦ by
        have hm : euclid2ToProd x ∈ tsupport ψ₀ := by
          rw [tsupport, _root_.mem_closure_iff] at hx ⊢
          intro V hV hxV
          obtain ⟨y, hyV, hne⟩ :=
            hx (euclid2ToProd ⁻¹' V) (hV.preimage euclid2ToProd.continuous) hxV
          exact ⟨euclid2ToProd y, hyV, hne⟩
        obtain ⟨z, hz, hze⟩ := hψ₀.2.2.2 hm
        rwa [euclid2ToProd.injective hze] at hz }
  let ψ_tf : (WithLp 2 (ℝ × ℝ)) → 𝓓((⊤ : Opens R2), ℝ) := fun q ↦
    if hq : q ∈ t then
      { toFun := fun x ↦ ψ q (euclid2ToProd x)
        contDiff' := (hψ q hq).1.comp euclid2ToProd.contDiff
        hasCompactSupport' := (hψ q hq).2.2.1.comp_homeomorph euclid2ToProd.toHomeomorph
        tsupport_subset' := subset_univ _ }
    else 0
  let ψ₀_top : 𝓓((⊤ : Opens R2), ℝ) :=
    { toFun := (ψ₀_tf : R2 → ℝ)
      contDiff' := ψ₀_tf.contDiff
      hasCompactSupport' := ψ₀_tf.hasCompactSupport
      tsupport_subset' := subset_univ _ }
  have hψ_tf_eq : ∀ q ∈ t, ∀ y : R2, ψ_tf q y = ψ q (euclid2ToProd y) := fun q hq y ↦ by
    simp only [ψ_tf, dite_eq_left hq]; rfl
  have hψ₀_top_eq : ∀ y : R2, ψ₀_top y = ψ₀ (euclid2ToProd y) := fun _ ↦ rfl
  have hsmul_eq : smoothSMul ψ₀_top u = testFunctionSMul ψ₀_tf u := by
    apply W1p.ext
    · apply Lp.ext
      filter_upwards [value_smoothSMul_ae ψ₀_top u, value_testFunctionSMul_ae ψ₀_tf u] with x h1 h2
      rw [h1, h2]; rfl
    · apply Lp.ext
      filter_upwards [gradient_smoothSMul_ae ψ₀_top u, gradient_testFunctionSMul_ae ψ₀_tf u]
        with x h1 h2
      rw [h1, h2]; rfl
  obtain ⟨G₀, hG₀, hG₀_ae⟩ := exists_hasDistTD2L1_smoothSMul ψ₀_top hG
  have hG₀' : HasDistTD2L1 Ω (testFunctionSMul ψ₀_tf u) G₀ := by rwa [← hsmul_eq]
  have hG_q : ∀ q ∈ t, ∃ Gq : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω (smoothSMul (ψ_tf q) u) Gq ∧
      (Gq : R2 → R2) =ᵐ[volume.restrict (Ω : Set R2)]
        fun x ↦ ψ_tf q x • G x + td2RemTop (ψ_tf q) u x := fun q _ ↦
    exists_hasDistTD2L1_smoothSMul (ψ_tf q) hG
  choose Gq hGq_dist hGq_ae using hG_q
  let Gfn : WithLp 2 (ℝ × ℝ) → Lp R2 1 (volume.restrict (Ω : Set R2)) :=
    fun q ↦ if hq : q ∈ t then Gq q hq else 0
  have hsum_Ω : ∀ x ∈ (Ω : Set R2), ψ₀_top x + ∑ q ∈ t, ψ_tf q x = 1 := fun x hx ↦ by
    have hs := hsum (euclid2ToProd x) (subset_closure ⟨x, hx, rfl⟩)
    rw [hψ₀_top_eq, Finset.sum_congr rfl fun q hq ↦ hψ_tf_eq q hq x]
    exact hs
  have hsum_pd : ∀ (k : Fin 2) (x : R2), x ∈ (Ω : Set R2) →
      partialDeriv k (ψ₀_top : R2 → ℝ) x + ∑ q ∈ t, partialDeriv k (ψ_tf q : R2 → ℝ) x = 0 :=
    fun k x hx ↦ by
      have hev : (fun y : R2 ↦ ψ₀_top y + ∑ q ∈ t, ψ_tf q y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) hsum_Ω
      have hfd := hev.fderiv_eq (𝕜 := ℝ)
      rw [(hasFDerivAt_const (1 : ℝ) x).fderiv] at hfd
      have hd0 : DifferentiableAt ℝ (ψ₀_top : R2 → ℝ) x :=
        (ψ₀_top.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero x
      have hdq : ∀ q ∈ t, DifferentiableAt ℝ (ψ_tf q : R2 → ℝ) x := fun q _ ↦
        ((ψ_tf q).contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero x
      have hadd := hd0.hasFDerivAt.add (HasFDerivAt.sum fun q hq ↦ (hdq q hq).hasFDerivAt)
      have hfd' : fderiv ℝ ((ψ₀_top : R2 → ℝ) + ∑ q ∈ t, (ψ_tf q : R2 → ℝ)) x = 0 := by
        convert hfd using 2; funext y; simp [Pi.add_apply, Finset.sum_apply]
      have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1))
        (hadd.fderiv.symm.trans hfd')
      simpa [partialDeriv] using this
  have hsum_pd2 : ∀ (j k : Fin 2) (x : R2), x ∈ (Ω : Set R2) →
      partialDeriv2 j k (ψ₀_top : R2 → ℝ) x + ∑ q ∈ t, partialDeriv2 j k (ψ_tf q : R2 → ℝ) x = 0 :=
    fun j k x hx ↦ by
      have hev : (fun y : R2 ↦ partialDeriv k (ψ₀_top : R2 → ℝ) y +
          ∑ q ∈ t, partialDeriv k (ψ_tf q : R2 → ℝ) y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) (hsum_pd k)
      have hfd := hev.fderiv_eq (𝕜 := ℝ)
      rw [(hasFDerivAt_const (0 : ℝ) x).fderiv] at hfd
      have hd0 : DifferentiableAt ℝ (partialDeriv k (ψ₀_top : R2 → ℝ)) x :=
        ((contDiff_partialDeriv ψ₀_top.contDiff k).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
      have hdq : ∀ q ∈ t, DifferentiableAt ℝ (partialDeriv k (ψ_tf q : R2 → ℝ)) x := fun q _ ↦
        ((contDiff_partialDeriv (ψ_tf q).contDiff k).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x
      have hadd := hd0.hasFDerivAt.add (HasFDerivAt.sum fun q hq ↦ (hdq q hq).hasFDerivAt)
      have hfd' : fderiv ℝ (partialDeriv k (ψ₀_top : R2 → ℝ) +
          ∑ q ∈ t, partialDeriv k (ψ_tf q : R2 → ℝ)) x = 0 := by
        convert hfd using 2; funext y; simp [Pi.add_apply, Finset.sum_apply]
      have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
        (hadd.fderiv.symm.trans hfd')
      simpa [partialDeriv2, partialDeriv] using this
  have hsum_lp : ∀ (s : Finset (WithLp 2 (ℝ × ℝ))) (f : WithLp 2 (ℝ × ℝ) → R2) (i : Fin 2),
      (∑ q ∈ s, f q) i = ∑ q ∈ s, f q i := fun s f i ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
  have hG_sum_ae : (G : R2 → R2) =ᵐ[volume.restrict (Ω : Set R2)]
      fun x ↦ G₀ x + (∑ q ∈ t, Gfn q) x := by
    have hsum_val : ∀ (s : Finset (WithLp 2 (ℝ × ℝ))),
        (∀ q ∈ s, q ∈ t) →
        ((∑ q ∈ s, Gfn q : Lp R2 1 (volume.restrict (Ω : Set R2))) : R2 → R2)
          =ᵐ[volume.restrict (Ω : Set R2)]
        fun x ↦ ∑ q ∈ s, (ψ_tf q x • G x + td2RemTop (ψ_tf q) u x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro _
        filter_upwards [Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))] with x hx
        rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
      | cons a s ha ih =>
        intro hsub_s
        have ha_t : a ∈ t := hsub_s a (Finset.mem_cons_self a s)
        have hih := ih fun q hq ↦ hsub_s q (Finset.mem_cons_of_mem hq)
        filter_upwards [Lp.coeFn_add (Gfn a) (∑ q ∈ s, Gfn q), hGq_ae a ha_t, hih]
          with x hadd hxa hxs
        rw [Finset.sum_cons, hadd, Pi.add_apply, show Gfn a = Gq a ha_t by simp [Gfn, ha_t],
          hxa, hxs, Finset.sum_cons]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hG₀_ae,
      hsum_val t fun _ h ↦ h] with x hx h0 hs
    rw [h0, hs]
    have hrem : td2RemTop ψ₀_top u x + ∑ q ∈ t, td2RemTop (ψ_tf q) u x = 0 := by
      ext i; fin_cases i
      · change (td2RemTop ψ₀_top u x) 0 + (∑ q ∈ t, td2RemTop (ψ_tf q) u x) 0 = 0
        rw [hsum_lp]
        simp only [td2RemTop, mkR2_apply_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        linear_combination 2 * W1p.gradient u x 1 * hsum_pd 0 x hx +
          2 * W1p.gradient u x 0 * hsum_pd 1 x hx +
          2 * W1p.value u x * hsum_pd2 0 1 x hx
      · change (td2RemTop ψ₀_top u x) 1 + (∑ q ∈ t, td2RemTop (ψ_tf q) u x) 1 = 0
        rw [hsum_lp]
        simp only [td2RemTop, mkR2_apply_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum]
        linear_combination 2 * W1p.gradient u x 0 * hsum_pd 0 x hx -
          2 * W1p.gradient u x 1 * hsum_pd 1 x hx +
          W1p.value u x * hsum_pd2 0 0 x hx - W1p.value u x * hsum_pd2 1 1 x hx
    rw [Finset.sum_add_distrib, ← Finset.sum_smul]
    calc G x = (1 : ℝ) • G x + 0 := by simp
      _ = (ψ₀_top x + ∑ q ∈ t, ψ_tf q x) • G x +
            (td2RemTop ψ₀_top u x + ∑ q ∈ t, td2RemTop (ψ_tf q) u x) := by
          rw [hsum_Ω x hx, hrem]
      _ = (ψ₀_top x • G x + td2RemTop ψ₀_top u x) +
            ((∑ q ∈ t, ψ_tf q x) • G x + ∑ q ∈ t, td2RemTop (ψ_tf q) u x) := by
          rw [add_smul]; abel
  have hZ_int : ∀ H : Lp R2 1 (volume.restrict (Ω : Set R2)),
      IntegrableOn (fun x ↦ ⟪Z x, H x⟫_ℝ) (Ω : Set R2) volume := fun H ↦ by
    refine ((L1.integrable_coeFn H).norm.const_mul (max MZ 0)).mono'
      (((hZ.continuousOn.mono hsub).mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet |>.inner (L1.integrable_coeFn H).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hMZ x (subset_closure hx)).trans (le_max_left _ _))
        (norm_nonneg _))
  have hsum_int : ∫ x in (Ω : Set R2), ⟪Z x, (∑ q ∈ t, Gfn q) x⟫_ℝ =
      ∑ q ∈ t, ∫ x in (Ω : Set R2), ⟪Z x, Gfn q x⟫_ℝ := by
    have hcoe : ∀ (s : Finset (WithLp 2 (ℝ × ℝ))),
        ∫ x in (Ω : Set R2), ⟪Z x, (∑ q ∈ s, Gfn q) x⟫_ℝ =
        ∑ q ∈ s, ∫ x in (Ω : Set R2), ⟪Z x, Gfn q x⟫_ℝ := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        refine (integral_congr_ae ?_).trans (integral_zero R2 ℝ)
        filter_upwards [Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))] with x hx
        rw [hx, Pi.zero_apply, inner_zero_right]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih, ← integral_add (hZ_int (Gfn a))
          (hZ_int (∑ q ∈ s, Gfn q))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (Gfn a) (∑ q ∈ s, Gfn q)] with x hx
        rw [hx, Pi.add_apply, inner_add_right]
    exact hcoe t
  have h0_eq : ∫ x in (Ω : Set R2), ⟪Z x, G₀ x⟫_ℝ = 0 :=
    interior_cutoff_eq_zero hΩ hU hsub hZ hpde ψ₀_tf u hG₀'
  have hq_eq : ∀ q ∈ t, ∫ x in (Ω : Set R2), ⟪Z x, Gfn q x⟫_ℝ = 0 := by
    intro q hq
    simp only [Gfn, dite_eq_left hq]
    obtain ⟨_, _, hcq, habq⟩ := hcharts q hq
    let Φq : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) := euclid2ToProd.toAffineIsometryEquiv.trans (e q)
    have hchart_q : (Ω : Set R2).IsLipschitzChartWith L Φq (φ q) (a q) (b q) := by
      rw [Set.isLipschitzChartWith_iff]
      have hc := (Set.isLipschitzChartWith_iff _ _ _ _ _ _).mp hcq
      refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun z hz ↦ ?_⟩
      have hmem := hc.2.2.2.2 z hz
      rw [show Φq.symm z = euclid2ToProd.symm ((e q).symm z) from rfl]
      constructor
      · intro hx
        exact hmem.mp ⟨euclid2ToProd.symm ((e q).symm z), hx, by simp⟩
      · intro hlt
        obtain ⟨y, hy, hye⟩ := hmem.mpr hlt
        rwa [show euclid2ToProd.symm ((e q).symm z) = y by
          apply euclid2ToProd.injective; simpa using hye.symm]
    have hχq_sub : tsupport (ψ_tf q : R2 → ℝ) ⊆
        Φq ⁻¹' TauCeti.normalCylinder (a q - 2 * (L : ℝ) * b q) (b q) := by
      intro x hx
      have heq_f : (ψ_tf q : R2 → ℝ) = fun y ↦ ψ q (euclid2ToProd y) :=
        funext (hψ_tf_eq q hq)
      rw [heq_f] at hx
      have hm : euclid2ToProd x ∈ tsupport (ψ q) := by
        rw [tsupport, _root_.mem_closure_iff] at hx ⊢
        intro V hV hxV
        obtain ⟨y, hyV, hne⟩ := hx (euclid2ToProd ⁻¹' V) (hV.preimage euclid2ToProd.continuous) hxV
        exact ⟨euclid2ToProd y, hyV, hne⟩
      exact (hψ q hq).2.2.2 hm
    exact chart_cutoff_eq_zero hΩ hU hsub hZ hpde hbc hchart_q habq (ψ_tf q) hχq_sub hu
      (hGq_dist q hq)
  have hsplit : ∫ x in (Ω : Set R2), ⟪Z x, G x⟫_ℝ =
      (∫ x in (Ω : Set R2), ⟪Z x, G₀ x⟫_ℝ) +
      ∫ x in (Ω : Set R2), ⟪Z x, (∑ q ∈ t, Gfn q) x⟫_ℝ := by
    rw [← integral_add (hZ_int G₀) (hZ_int (∑ q ∈ t, Gfn q))]
    refine integral_congr_ae ?_
    filter_upwards [hG_sum_ae] with x hx
    rw [hx, inner_add_right]
  rw [hsplit, h0_eq, hsum_int, Finset.sum_eq_zero hq_eq, add_zero]

end Papers.arxiv_2611_07837
