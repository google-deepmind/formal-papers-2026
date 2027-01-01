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

public import Papers.arxiv_2611_07837.StrictRecoveryHelpers
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Mollification

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Section 5.3 (Part 2): Local Mollification, Convolution Identity, and IBP

Supporting lemmas for boundary-preserving strict `TD²`-recovery (`thm:TD_strict_recovery`):

1. `localMollFn`: explicit smooth compactly supported mollification of `η • ψ` extended by zero.
2. `exists_delta_w11_and_rem_le`: local `W^{1,1}` and remainder convergence as `δ → 0+`.
3. `norm_td2Classical_localMollFn_le` and `integral_mul_norm_td2Classical_localMollFn_le`:
   local convolution identity `TD²(ρ_δ * u) = ρ_δ * μ` and Tonelli/Fubini bound.
4. `hasDistTD2L1_of_contDiffOn`: distributional `TD²` agrees with classical `TD²` for `C^∞(Ω)`
   functions whose classical `TD²` lies in `L¹(Ω; ℝ²)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  Pointwise Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Local Cutoff-Mollification and `W^{1,1}` Convergence -/

/-- Explicit smooth compactly supported mollification of `η • ψ` extended by zero to `ℝ²`. -/
def localMollFn {Ω : Opens R2} (η : 𝓓(Ω, ℝ)) (ψ : W1p volume Ω 1)
    (δ : ℝ) (hδ : 0 < δ) : 𝓓((⊤ : Opens R2), ℝ) :=
  let u0 : W1p0 volume Ω 1 := ⟨testFunctionSMul η ψ, testFunctionSMul_mem_w1p0 η ψ⟩
  let u : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  let K : Set R2 := tsupport (η : R2 → ℝ)
  let vt : R2 → ℝ := K.indicator (W1p.value u)
  let conv : R2 → ℝ := (stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vt
  have hvt_mem : MemLp vt 1 volume := by
    have h1 : MemLp (W1p.value u) 1 volume := by simpa using Lp.memLp (W1p.value u)
    exact h1.indicator (isClosed_tsupport _).measurableSet.nullMeasurableSet
  have hvt_cpt : HasCompactSupport vt :=
    HasCompactSupport.intro η.hasCompactSupport fun x hx ↦ indicator_of_notMem hx _
  ⟨conv,
    (stdBump δ hδ).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump δ hδ).contDiff_normed
      (hvt_mem.locallyIntegrable le_rfl),
    (stdBump δ hδ).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hvt_cpt,
    Set.subset_univ _⟩

theorem localMollFn_apply_eq_integral {Ω : Opens R2} (η : 𝓓(Ω, ℝ)) (ψ : W1p volume Ω 1)
    (δ : ℝ) (hδ : 0 < δ) (x : R2) :
    localMollFn η ψ δ hδ x =
      ∫ y in (Ω : Set R2),
        (stdBump δ hδ).normed volume (x - y) * (η y * W1p.value ψ y) := by
  let u0 : W1p0 volume Ω 1 := ⟨testFunctionSMul η ψ, testFunctionSMul_mem_w1p0 η ψ⟩
  let u : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  have hu_ae : W1p.value u =ᵐ[volume]
      (Ω : Set R2).indicator (W1p.value (testFunctionSMul η ψ)) := by
    have h1 := W1p0.value_extendByZeroL (mu := volume) (p := 1) (le_top : Ω ≤ ⊤) u0
    have h2 : (extendByZeroLpₗᵢ ℝ (μ := volume) Ω.isOpen.nullMeasurableSet
        (Set.subset_univ (Ω : Set R2)) (W1p.value (u0 : W1p volume Ω 1)) : R2 → ℝ)
        =ᵐ[volume] (Ω : Set R2).indicator (W1p.value (u0 : W1p volume Ω 1)) := by
      simpa only [Measure.restrict_univ] using coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
        Ω.isOpen.nullMeasurableSet (Set.subset_univ (Ω : Set R2))
        (W1p.value (u0 : W1p volume Ω 1))
    rw [h1]
    simpa [u, u0, Measure.restrict_univ] using h2
  have hvt_ae : (tsupport (η : R2 → ℝ)).indicator (W1p.value u) =ᵐ[volume]
      (Ω : Set R2).indicator (fun y ↦ η y * W1p.value ψ y) := by
    have hsm' : ∀ᵐ y ∂volume, y ∈ (Ω : Set R2) →
        W1p.value (testFunctionSMul η ψ) y = η y * W1p.value ψ y :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp (value_testFunctionSMul_ae η ψ)
    filter_upwards [hu_ae, hsm'] with y hy hmy
    by_cases hyK : y ∈ tsupport (η : R2 → ℝ)
    · have hyΩ : y ∈ (Ω : Set R2) := η.tsupport_subset hyK
      rw [indicator_of_mem hyK, hy, indicator_of_mem hyΩ, indicator_of_mem hyΩ, hmy hyΩ]
    · rw [indicator_of_notMem hyK]
      by_cases hyΩ : y ∈ (Ω : Set R2)
      · rw [indicator_of_mem hyΩ, image_eq_zero_of_notMem_tsupport hyK, zero_mul]
      · rw [indicator_of_notMem hyΩ]
  have hconv : localMollFn η ψ δ hδ x =
      ∫ y : R2, (stdBump δ hδ).normed volume (x - y) *
        (tsupport (η : R2 → ℝ)).indicator (W1p.value u) y := by
    change ∫ t : R2, (stdBump δ hδ).normed volume t *
      (tsupport (η : R2 → ℝ)).indicator (W1p.value u) (x - t) = _
    simpa [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
      (fun t : R2 ↦ (stdBump δ hδ).normed volume t *
        (tsupport (η : R2 → ℝ)).indicator (W1p.value u) (x - t)) volume x).symm
  rw [hconv]
  have hcongr : ∫ y : R2, (stdBump δ hδ).normed volume (x - y) *
        (tsupport (η : R2 → ℝ)).indicator (W1p.value u) y =
      ∫ y : R2, (Ω : Set R2).indicator
        (fun y ↦ (stdBump δ hδ).normed volume (x - y) * (η y * W1p.value ψ y)) y := by
    refine integral_congr_ae (hvt_ae.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy]
    by_cases hyΩ : y ∈ (Ω : Set R2)
    · simp [indicator_of_mem hyΩ]
    · simp [indicator_of_notMem hyΩ]
  rw [hcongr, integral_indicator Ω.isOpen.measurableSet]

/-- The `W^{1,1}(Ω)` class of `localMollFn η ψ δ hδ` equals the restriction of
`W1p.normedBumpL (stdBump δ hδ) u`. -/
theorem restrict_ofTestFunction_localMollFn {Ω : Opens R2} (η : 𝓓(Ω, ℝ)) (ψ : W1p volume Ω 1)
    (δ : ℝ) (hδ : 0 < δ) :
    W1p.restrictL (U := Ω) (Omega := ⊤) le_top
        (W1p.ofTestFunctionₗ volume ⊤ 1 (localMollFn η ψ δ hδ)) =
      W1p.restrictL (U := Ω) (Omega := ⊤) le_top
        (W1p.normedBumpL ENNReal.one_ne_top (stdBump δ hδ)
          (W1p0.extendByZeroL (le_top : Ω ≤ ⊤)
            ⟨testFunctionSMul η ψ, testFunctionSMul_mem_w1p0 η ψ⟩).val) := by
  let u0 : W1p0 volume Ω 1 := ⟨testFunctionSMul η ψ, testFunctionSMul_mem_w1p0 η ψ⟩
  let u : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  have hu_ae : ∀ᵐ y ∂volume, y ∉ tsupport (η : R2 → ℝ) → W1p.value u y = 0 := by
    have h1 := W1p0.value_extendByZeroL (mu := volume) (p := 1) (le_top : Ω ≤ ⊤) u0
    have h2 : (extendByZeroLpₗᵢ ℝ (μ := volume) Ω.isOpen.nullMeasurableSet
        (Set.subset_univ (Ω : Set R2)) (W1p.value (u0 : W1p volume Ω 1)) : R2 → ℝ)
        =ᵐ[volume] (Ω : Set R2).indicator (W1p.value (u0 : W1p volume Ω 1)) := by
      simpa only [Measure.restrict_univ] using coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
        Ω.isOpen.nullMeasurableSet (Set.subset_univ (Ω : Set R2))
        (W1p.value (u0 : W1p volume Ω 1))
    have hsm' : ∀ᵐ y ∂volume, y ∈ (Ω : Set R2) →
        W1p.value (testFunctionSMul η ψ) y = η y * W1p.value ψ y :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp (value_testFunctionSMul_ae η ψ)
    filter_upwards [h2, hsm'] with y hy hmy hyK
    have hy' : W1p.value u y = (Ω : Set R2).indicator (W1p.value (u0 : W1p volume Ω 1)) y := by
      have : W1p.value u =
          extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet
            (Set.subset_univ (Ω : Set R2)) (W1p.value (u0 : W1p volume Ω 1)) := h1
      exact this ▸ hy
    rw [hy']
    by_cases hyΩ : y ∈ (Ω : Set R2)
    · rw [indicator_of_mem hyΩ, hmy hyΩ, image_eq_zero_of_notMem_tsupport hyK, zero_mul]
    · rw [indicator_of_notMem hyΩ]
  have hvt_eq : ((tsupport (η : R2 → ℝ)).indicator (W1p.value u)) =ᵐ[volume] W1p.value u := by
    filter_upwards [hu_ae] with y hy
    by_cases hyK : y ∈ tsupport (η : R2 → ℝ)
    · exact indicator_of_mem hyK _
    · rw [indicator_of_notMem hyK, hy hyK]
  have hval_top : W1p.ofTestFunctionₗ volume ⊤ 1 (localMollFn η ψ δ hδ) =
      W1p.normedBumpL ENNReal.one_ne_top (stdBump δ hδ) u := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [W1p.value_ofTestFunctionₗ, W1p.value_normedBumpL]
    have hnu : (volume.restrict ((⊤ : Opens R2) : Set R2)) = volume := by simp
    have hbr := normedBumpLp_ae_eq_convolution ENNReal.one_ne_top
      (stdBump δ hδ) (mu := volume.restrict ((⊤ : Opens R2) : Set R2)) (Lp.memLp (W1p.value u))
    have hto : (Lp.memLp (W1p.value u)).toLp (W1p.value u) = W1p.value u := by
      apply Lp.ext; exact (Lp.memLp (W1p.value u)).coeFn_toLp
    rw [hto] at hbr
    have hconv_eq : ∀ᵐ x ∂volume.restrict ((⊤ : Opens R2) : Set R2),
        ((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (tsupport (η : R2 → ℝ)).indicator (W1p.value u)) x =
        ((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          W1p.value u) x := by
      refine ae_of_all _ fun x ↦ ?_
      change ∫ t : R2, (stdBump δ hδ).normed volume t *
          (tsupport (η : R2 → ℝ)).indicator (W1p.value u) (x - t) =
        ∫ t : R2, (stdBump δ hδ).normed volume t * W1p.value u (x - t)
      have hshift : ∀ᵐ t ∂volume,
          (tsupport (η : R2 → ℝ)).indicator (W1p.value u) (x - t) = W1p.value u (x - t) :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hvt_eq
      exact integral_congr_ae (hshift.mono fun t ht ↦ by simp [ht])
    have hbr' : ∀ᵐ x ∂volume.restrict ((⊤ : Opens R2) : Set R2),
        (normedBumpLp ENNReal.one_ne_top (stdBump δ hδ)
          (volume.restrict ((⊤ : Opens R2) : Set R2)) (W1p.value u)) x =
        ((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          W1p.value u) x :=
      hbr.mono fun x hx ↦ by simpa only [hnu] using hx
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 1 (localMollFn η ψ δ hδ),
      hbr', hconv_eq] with x h1 h2 h3
    change (testFunctionLp (mu := volume) 1 (localMollFn η ψ δ hδ)) x =
      (normedBumpLp ENNReal.one_ne_top (stdBump δ hδ)
        (volume.restrict ((⊤ : Opens R2) : Set R2)) (W1p.value u)) x
    rw [h1, h2, ← h3]; rfl
  exact congrArg (W1p.restrictL le_top) hval_top

private lemma td2Rem_sub_eq_of_eta_one {Ω : Opens R2} (φ η : 𝓓(Ω, ℝ)) (ψ w : W1p volume Ω 1)
    {V : Set R2} (hV : IsOpen V) (hts : tsupport (φ : R2 → ℝ) ⊆ V) (hη_one : ∀ x ∈ V, η x = 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      td2Rem φ (w - ψ) x = td2Rem φ (w - testFunctionSMul η ψ) x := by
  filter_upwards [td2Rem_sub_ae φ w ψ, td2Rem_sub_ae φ w (testFunctionSMul η ψ),
    value_testFunctionSMul_ae η ψ, gradient_testFunctionSMul_ae η ψ] with x hs1 hs2 hv hg
  rw [hs1, hs2]
  congr 1
  by_cases hx : x ∈ tsupport (φ : R2 → ℝ)
  · have hη1 : η x = 1 := hη_one x (hts hx)
    have hgradη : ∇ (η : R2 → ℝ) x = 0 := by
      have hev1 : (η : R2 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (hV.mem_nhds (hts hx)) hη_one
      simp [gradient, Filter.EventuallyEq.fderiv_eq hev1]
    simp [td2Rem, hv, hg, hη1, hgradη]
  · have hnot : ∀ j : Fin 2, partialDeriv j (φ : R2 → ℝ) x = 0 := fun j ↦ by
      have hev0 : (φ : R2 → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      simp [partialDeriv, Filter.EventuallyEq.fderiv_eq hev0]
    have hnot2 : ∀ j k : Fin 2, partialDeriv2 j k (φ : R2 → ℝ) x = 0 := fun j k ↦ by
      have hev0 : partialDeriv k (φ : R2 → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        have h0 : (φ : R2 → ℝ) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simp [partialDeriv, Filter.EventuallyEq.fderiv_eq h0]
      simp [partialDeriv2, Filter.EventuallyEq.fderiv_eq hev0]
    ext i; fin_cases i <;> simp [td2Rem, hnot, hnot2]

private lemma norm_restrictL_sub_le {Ω : Opens R2} (u v : W1p volume ⊤ 1)
    {z : W1p volume Ω 1} (hz : W1p.restrictL (U := Ω) (Omega := ⊤) le_top v = z) :
    ‖W1p.restrictL (U := Ω) (Omega := ⊤) le_top u - z‖ ≤ ‖u - v‖ := by
  have h1 : W1p.restrictL (U := Ω) (Omega := ⊤) le_top u - z =
      W1p.restrictL (U := Ω) (Omega := ⊤) le_top (u - v) := by
    rw [← hz, ← (W1p.restrictL (U := Ω) (Omega := ⊤) le_top).map_sub]
  rw [h1]
  exact W1p.norm_restrictL_le (le_top : Ω ≤ ⊤) (u - v)

private lemma exists_delta_normedBumpL_sub_lt (u : W1p volume ⊤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      ‖W1p.normedBumpL ENNReal.one_ne_top (stdBump δ hδ) u - u‖ < r := by
  let bumpFn : ℝ → ContDiffBump (0 : R2) :=
    fun δ ↦ if hδ : 0 < δ then stdBump δ hδ else stdBump 1 one_pos
  have hrOut_tend : Tendsto (fun δ : ℝ ↦ (bumpFn δ).rOut) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ by
        have hpos : 0 < δ := hδ
        dsimp only [bumpFn, id_eq]
        rw [dite_eq_left hpos, rOut_stdBump]
  have htend_u : Tendsto
      (fun δ : ℝ ↦ W1p.normedBumpL ENNReal.one_ne_top (bumpFn δ) u)
      (𝓝[>] 0) (𝓝 u) :=
    W1p.tendsto_normedBumpL ENNReal.one_ne_top hrOut_tend u
  have hev := Metric.tendsto_nhds.mp htend_u r hr
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ₀, hδ₀, hball⟩ := hev
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ ?_⟩
  have hmem : δ ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ioi 0 :=
    ⟨by simpa [Real.dist_eq, abs_of_pos hδ] using hlt, hδ⟩
  have hbf : bumpFn δ = stdBump δ hδ := dite_eq_left hδ
  have h := hball hmem
  change dist (W1p.normedBumpL ENNReal.one_ne_top (bumpFn δ) u) u < r at h
  rwa [congrArg (fun ρ ↦ W1p.normedBumpL ENNReal.one_ne_top ρ u) hbf, dist_eq_norm] at h

private lemma testFunctionSMul_sub_eq_of_eta_one {Ω : Opens R2} (φ η : 𝓓(Ω, ℝ))
    (ψ w : W1p volume Ω 1) (hη_one : ∀ x ∈ tsupport (φ : R2 → ℝ), η x = 1) :
    testFunctionSMul φ (w - ψ) = testFunctionSMul φ (w - testFunctionSMul η ψ) := by
  rw [testFunctionSMul_sub, testFunctionSMul_sub]
  congr 1
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_testFunctionSMul_ae φ ψ,
    value_testFunctionSMul_ae φ (testFunctionSMul η ψ),
    value_testFunctionSMul_ae η ψ] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases hx : x ∈ tsupport (φ : R2 → ℝ)
  · rw [hη_one x hx, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma w11_and_rem_le_of_dist {Ω : Opens R2} (φ η : 𝓓(Ω, ℝ))
    (ψ w : W1p volume Ω 1) {V : Set R2} (hV : IsOpen V) (hts : tsupport (φ : R2 → ℝ) ⊆ V)
    (hη_one : ∀ x ∈ V, η x = 1) {Cφ Crem K ε : ℝ}
    (hK_pos : 0 < K) (hCφK : Cφ ≤ K) (hCremK : Crem ≤ K)
    (hsmul_le : ∀ u : W1p volume Ω 1, ‖testFunctionSMul φ u‖ ≤ Cφ * ‖u‖)
    (hrem_le : ∀ q : W1p volume Ω 1,
      IntegrableOn (td2Rem φ q) (Ω : Set R2) volume ∧
      ∫ x in (Ω : Set R2), ‖td2Rem φ q x‖ ≤ Crem * ‖q‖)
    (hdist : ‖w - testFunctionSMul η ψ‖ ≤ ε / K) :
    ‖testFunctionSMul φ (w - ψ)‖ ≤ ε ∧
    ∫ x in (Ω : Set R2), ‖td2Rem φ (w - ψ) x‖ ≤ ε := by
  constructor
  · rw [testFunctionSMul_sub_eq_of_eta_one φ η ψ w (fun x hx ↦ hη_one x (hts hx))]
    calc ‖testFunctionSMul φ (w - testFunctionSMul η ψ)‖
        ≤ Cφ * ‖w - testFunctionSMul η ψ‖ := hsmul_le _
      _ ≤ K * (ε / K) := mul_le_mul hCφK hdist (norm_nonneg _) hK_pos.le
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  · have heq_int := integral_congr_ae
      ((td2Rem_sub_eq_of_eta_one φ η ψ w hV hts hη_one).mono fun x hx ↦ congrArg norm hx)
    rw [heq_int]
    calc ∫ x in (Ω : Set R2), ‖td2Rem φ (w - testFunctionSMul η ψ) x‖
        ≤ Crem * ‖w - testFunctionSMul η ψ‖ := (hrem_le _).2
      _ ≤ K * (ε / K) := mul_le_mul hCremK hdist (norm_nonneg _) hK_pos.le
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- Local `W^{1,1}` and remainder convergence: `φ • (localMollFn η ψ δ - ψ) → 0` in `W^{1,1}(Ω)`
and `ℛ_φ[localMollFn η ψ δ - ψ] → 0` in `L¹(Ω; ℝ²)` as `δ → 0+`. -/
theorem exists_delta_w11_and_rem_le {Ω : Opens R2} (φ η : 𝓓(Ω, ℝ)) (ψ : W1p volume Ω 1)
    {V : Set R2} (hV : IsOpen V) (hts : tsupport (φ : R2 → ℝ) ⊆ V)
    (hη_one : ∀ x ∈ V, η x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      ‖testFunctionSMul φ
        (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1 (localMollFn η ψ δ hδ)) - ψ)‖ ≤ ε ∧
      ∫ x in (Ω : Set R2), ‖td2Rem φ
        (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1 (localMollFn η ψ δ hδ)) - ψ) x‖ ≤
        ε := by
  let h1 := norm_testFunctionSMul_le φ
  let h2 := exists_td2Rem_bound φ
  let Cφ := h1.choose
  let Crem := h2.choose
  let K : ℝ := max 1 (max Cφ Crem)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u0 : W1p0 volume Ω 1 := ⟨testFunctionSMul η ψ, testFunctionSMul_mem_w1p0 η ψ⟩
  let u : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  have hres_u : W1p.restrictL (U := Ω) (Omega := ⊤) le_top u = testFunctionSMul η ψ :=
    W1p0.restrictL_extendByZeroL (le_top : Ω ≤ ⊤) u0
  let h3 := exists_delta_normedBumpL_sub_lt u (div_pos hε hK_pos)
  refine ⟨h3.choose, h3.choose_spec.1, fun δ hδ hlt ↦ ?_⟩
  rw [restrict_ofTestFunction_localMollFn]
  exact w11_and_rem_le_of_dist φ η ψ _ hV hts hη_one hK_pos
    ((le_max_left Cφ Crem).trans (le_max_right 1 _))
    ((le_max_right Cφ Crem).trans (le_max_right 1 _))
    h1.choose_spec.2 h2.choose_spec.2
    ((norm_restrictL_sub_le (W1p.normedBumpL ENNReal.one_ne_top (stdBump δ hδ) u) u hres_u).trans
      (h3.choose_spec.2 δ hδ hlt).le)

/-! ### 2. Local Convolution Identity and Tonelli Bound -/

private lemma partialDeriv_moll_eq {Ω : Opens R2} {ρ v : R2 → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    (hv : IntegrableOn v (Ω : Set R2) volume) (j : Fin 2) (x : R2) :
    partialDeriv j (fun z ↦ ∫ y in (Ω : Set R2), ρ (z - y) * v y) x =
      ∫ y in (Ω : Set R2), partialDeriv j ρ (x - y) * v y := by
  have hfd_cont : Continuous (fun z : R2 ↦ fderiv ℝ ρ z) := hρ.continuous_fderiv (by simp)
  have hfd_cpt : HasCompactSupport (fun z : R2 ↦ fderiv ℝ ρ z) :=
    HasCompactSupport.intro hρ_cpt fun z hz ↦ by
      have hev : ρ =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)
          fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
      simp [hev.fderiv_eq]
  obtain ⟨M, hM⟩ := hfd_cont.bounded_above_of_compact_support hfd_cpt
  obtain ⟨M₀, hM₀⟩ := hρ.continuous.bounded_above_of_compact_support hρ_cpt
  have hF_meas : ∀ z : R2,
      AEStronglyMeasurable (fun y ↦ ρ (z - y) * v y) (volume.restrict (Ω : Set R2)) := fun z ↦
    ((hρ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hv.aestronglyMeasurable
  have hF_int : Integrable (fun y ↦ ρ (x - y) * v y) (volume.restrict (Ω : Set R2)) :=
    (hv.norm.const_mul (max M₀ 0)).mono' (hF_meas x)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM₀ _).trans (le_max_left _ _)) (norm_nonneg _))
  let F' : R2 → R2 → R2 →L[ℝ] ℝ := fun z y ↦ v y • fderiv ℝ ρ (z - y)
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ω : Set R2)) :=
    hv.aestronglyMeasurable.smul
      (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume.restrict (Ω : Set R2), ∀ z ∈ Metric.ball x 1,
      ‖F' z y‖ ≤ max M 0 * ‖v y‖ :=
    ae_of_all _ fun y z _ ↦ by
      dsimp only [F']
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
  have hdom : Integrable (fun y ↦ max M 0 * ‖v y‖) (volume.restrict (Ω : Set R2)) :=
    hv.norm.const_mul (max M 0)
  have hdiff : ∀ᵐ y ∂volume.restrict (Ω : Set R2), ∀ z ∈ Metric.ball x 1,
      HasFDerivAt (fun w ↦ ρ (w - y) * v y) (F' z y) z :=
    ae_of_all _ fun y z _ ↦ by
      have hsub : HasFDerivAt (fun w : R2 ↦ w - y) (ContinuousLinearMap.id ℝ R2) z :=
        (hasFDerivAt_id z).sub_const y
      have hcomp : HasFDerivAt (fun w : R2 ↦ ρ (w - y)) (fderiv ℝ ρ (z - y)) z := by
        have hd := (hρ.differentiable (by simp) (z - y)).hasFDerivAt.comp z hsub
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hd
      simpa [F', mul_comm, smul_eq_mul] using hcomp.mul_const (v y)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall hF_meas) hF_int hF'_meas
    hbound hdom hdiff
  change fderiv ℝ (fun z ↦ ∫ y in (Ω : Set R2), ρ (z - y) * v y) x
    (EuclideanSpace.single j 1) = _
  rw [hres.fderiv]
  have hF'_int : Integrable (F' x) (volume.restrict (Ω : Set R2)) :=
    hdom.mono' hF'_meas (hbound.mono fun y hy ↦ hy x (Metric.mem_ball_self one_pos))
  have heval := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) hF'_int
  change ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    (∫ a in (Ω : Set R2), F' x a) = _
  rw [← heval]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [F', partialDeriv, mul_comm]

private lemma lineDeriv_neg_shift {ρ : R2 → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (j : Fin 2) (x y : R2) :
    lineDeriv ℝ (fun z ↦ ρ (x - z)) y (EuclideanSpace.single j 1) =
      -(partialDeriv j ρ (x - y)) := by
  have hsub : HasFDerivAt (fun z : R2 ↦ x - z) (-(ContinuousLinearMap.id ℝ R2)) y := by
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    rwa [zero_sub] at h0
  have hcomp : HasFDerivAt (fun z : R2 ↦ ρ (x - z)) (-(fderiv ℝ ρ (x - y))) y := by
    have hd := (hρ.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] using hd
  rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
  simp [partialDeriv]

private def shiftedBumpTest {Ω : Opens R2} {ρ : R2 → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    {x : R2} (hsub : ∀ y, x - y ∈ tsupport ρ → y ∈ (Ω : Set R2)) : 𝓓(Ω, ℝ) :=
  ⟨fun z ↦ ρ (x - z),
    hρ.comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.intro (hρ_cpt.image (Homeomorph.subLeft x).continuous) fun z hz ↦ by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact hz ⟨x - z, ht, sub_sub_cancel x z⟩,
    fun z hz ↦ hsub z <| by
      have hcl : IsClosed ((Homeomorph.subLeft x) ⁻¹' tsupport ρ) :=
        (isClosed_tsupport ρ).preimage (Homeomorph.subLeft x).continuous
      have hinc : Function.support (fun w : R2 ↦ ρ (x - w)) ⊆
          (Homeomorph.subLeft x) ⁻¹' tsupport ρ := fun w hw ↦
        subset_tsupport ρ hw
      exact closure_minimal hinc hcl hz⟩

private lemma td2Test0_shifted_bump {Ω : Opens R2} {ρ : R2 → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    {x : R2} (hsub : ∀ y, x - y ∈ tsupport ρ → y ∈ (Ω : Set R2)) (y : R2) :
    td2Test0 Ω (shiftedBumpTest hρ hρ_cpt hsub) y = 2 * partialDeriv2 0 1 ρ (x - y) := by
  have hpd1 : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv 1 ρ) := contDiff_partialDeriv hρ 1
  change 2 * lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z (EuclideanSpace.single 1 1))
    y (EuclideanSpace.single 0 1) = 2 * partialDeriv2 0 1 ρ (x - y)
  have hfun : (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z (EuclideanSpace.single 1 1)) =
      fun z ↦ -(partialDeriv 1 ρ (x - z)) := funext fun z ↦ lineDeriv_neg_shift hρ 1 x z
  rw [hfun]
  have hd : DifferentiableAt ℝ (fun z ↦ partialDeriv 1 ρ (x - z)) y :=
    (hpd1.comp (contDiff_const.sub contDiff_id)).differentiable (by simp) y
  rw [show (fun z ↦ -(partialDeriv 1 ρ (x - z))) = -(fun z ↦ partialDeriv 1 ρ (x - z)) from rfl,
    hd.hasFDerivAt.neg.differentiableAt.lineDeriv_eq_fderiv,
    hd.hasFDerivAt.neg.fderiv]
  simp only [neg_apply, ← hd.lineDeriv_eq_fderiv,
    lineDeriv_neg_shift hpd1 0 x y, neg_neg]
  rfl

private lemma td2Test1_shifted_bump {Ω : Opens R2} {ρ : R2 → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cpt : HasCompactSupport ρ)
    {x : R2} (hsub : ∀ y, x - y ∈ tsupport ρ → y ∈ (Ω : Set R2)) (y : R2) :
    td2Test1 Ω (shiftedBumpTest hρ hρ_cpt hsub) y =
      partialDeriv2 0 0 ρ (x - y) - partialDeriv2 1 1 ρ (x - y) := by
  have hsec : ∀ j : Fin 2,
      lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z (EuclideanSpace.single j 1))
        y (EuclideanSpace.single j 1) = partialDeriv2 j j ρ (x - y) := fun j ↦ by
    have hpdj : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv j ρ) := contDiff_partialDeriv hρ j
    have hfun : (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z (EuclideanSpace.single j 1)) =
        fun z ↦ -(partialDeriv j ρ (x - z)) := funext fun z ↦ lineDeriv_neg_shift hρ j x z
    rw [hfun]
    have hd : DifferentiableAt ℝ (fun z ↦ partialDeriv j ρ (x - z)) y :=
      (hpdj.comp (contDiff_const.sub contDiff_id)).differentiable (by simp) y
    rw [show (fun z ↦ -(partialDeriv j ρ (x - z))) = -(fun z ↦ partialDeriv j ρ (x - z)) from rfl,
      hd.hasFDerivAt.neg.differentiableAt.lineDeriv_eq_fderiv,
      hd.hasFDerivAt.neg.fderiv]
    simp only [neg_apply, ← hd.lineDeriv_eq_fderiv,
      lineDeriv_neg_shift hpdj j x y, neg_neg]
    rfl
  change lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z (EuclideanSpace.single 0 1))
      y (EuclideanSpace.single 0 1) -
    lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z (EuclideanSpace.single 1 1))
      y (EuclideanSpace.single 1 1) = _
  rw [hsec 0, hsec 1]

private lemma td2Classical_localMollFn_eq_pairing {Ω : Opens R2} {η : 𝓓(Ω, ℝ)}
    {ψ : W1p volume Ω 1} {μ : VectorMeasure Ω R2} (hμ : HasDistTD2Measure Ω ψ μ)
    {V : Set R2} (hVΩ : V ⊆ (Ω : Set R2)) (hη_one : ∀ y ∈ V, η y = 1)
    {δ : ℝ} (hδ : 0 < δ) {x : R2} (hball : Metric.closedBall x δ ⊆ V) :
    let hρ_cd := (stdBump δ hδ).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))
    let hρ_cpt := (stdBump δ hδ).hasCompactSupport_normed (μ := volume)
    let hsub_Ω : ∀ y : R2, x - y ∈ tsupport ((stdBump δ hδ).normed volume) → y ∈ (Ω : Set R2) :=
      fun y hy ↦ hVΩ (hball (by
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
        have hts := (stdBump δ hδ).tsupport_normed_eq (μ := volume)
        rw [hts, Metric.mem_closedBall, dist_zero_right, rOut_stdBump] at hy
        exact hy))
    let θ : 𝓓(Ω, ℝ) := shiftedBumpTest hρ_cd hρ_cpt hsub_Ω
    ∀ i : Fin 2,
      td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x i =
        ∫ᵛ y : Ω, θ y ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] := by
  intro hρ_cd hρ_cpt hsub_Ω θ i
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hsub_V : ∀ y : R2, x - y ∈ tsupport ρ → y ∈ V := fun y hy ↦
    hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      have hts := (stdBump δ hδ).tsupport_normed_eq (μ := volume)
      rw [hts, Metric.mem_closedBall, dist_zero_right, rOut_stdBump] at hy
      exact hy)
  let v : R2 → ℝ := fun y ↦ η y * W1p.value ψ y
  have hv_int : IntegrableOn v (Ω : Set R2) volume := by
    obtain ⟨M, _, hMφ, _⟩ := exists_testFunction_bound η
    have hψ_int : Integrable (W1p.value ψ) (volume.restrict (Ω : Set R2)) :=
      memLp_one_iff_integrable.mp (Lp.memLp _)
    exact (hψ_int.norm.const_mul M).mono'
      (η.continuous.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMφ y) (norm_nonneg _))
  have hpd2 : ∀ j k : Fin 2,
      partialDeriv2 j k (localMollFn η ψ δ hδ : R2 → ℝ) x =
        ∫ y in (Ω : Set R2), partialDeriv2 j k ρ (x - y) * v y := fun j k ↦ by
    have hfun1 : (localMollFn η ψ δ hδ : R2 → ℝ) = fun z ↦ ∫ y in (Ω : Set R2), ρ (z - y) * v y :=
      funext (localMollFn_apply_eq_integral η ψ δ hδ)
    have hfun2 : partialDeriv k (localMollFn η ψ δ hδ : R2 → ℝ) =
        fun z ↦ ∫ y in (Ω : Set R2), partialDeriv k ρ (z - y) * v y := by
      funext z; rw [hfun1]; exact partialDeriv_moll_eq hρ_cd hρ_cpt hv_int k z
    have hρk_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv k ρ) := contDiff_partialDeriv hρ_cd k
    have hρk_cpt : HasCompactSupport (partialDeriv k ρ) :=
      HasCompactSupport.intro hρ_cpt fun z hz ↦ by
        have hev : ρ =ᶠ[𝓝 z] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)
            fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
        simp [partialDeriv, hev.fderiv_eq]
    change partialDeriv j (partialDeriv k (localMollFn η ψ δ hδ : R2 → ℝ)) x = _
    rw [hfun2]; exact partialDeriv_moll_eq hρk_cd hρk_cpt hv_int j x
  have hpd2_zero : ∀ j k : Fin 2, ∀ y : R2, x - y ∉ tsupport ρ →
      partialDeriv2 j k ρ (x - y) = 0 := fun j k y hy ↦ by
    have hev : partialDeriv k ρ =ᶠ[𝓝 (x - y)] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with w hw
      have h0w : ρ =ᶠ[𝓝 w] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hw)
          fun u hu ↦ image_eq_zero_of_notMem_tsupport hu
      simp [partialDeriv, h0w.fderiv_eq]
    simp [partialDeriv2, hev.fderiv_eq]
  fin_cases i
  · simp only [Fin.zero_eta, td2Classical, mkR2_apply_zero]
    rw [hpd2 0 1, ← integral_const_mul,
      show (fun y ↦ 2 * (partialDeriv2 0 1 ρ (x - y) * v y)) =
        fun y ↦ W1p.value ψ y * td2Test0 Ω θ y from funext fun y ↦ by
          rw [td2Test0_shifted_bump hρ_cd hρ_cpt hsub_Ω y]
          by_cases hy : x - y ∈ tsupport ρ
          · simp only [v, hη_one y (hsub_V y hy), one_mul]; ring
          · have h0 := hpd2_zero 0 1 y hy
            simp only [ρ] at h0
            simp [ρ, h0]]
    exact hμ.2.1 θ
  · simp only [Fin.mk_one, td2Classical, mkR2_apply_one]
    rw [hpd2 0 0, hpd2 1 1]
    have hsub_int : ∀ j : Fin 2,
        IntegrableOn (fun y ↦ partialDeriv2 j j ρ (x - y) * v y) (Ω : Set R2) volume := fun j ↦ by
      obtain ⟨M, _, hM⟩ := partialDeriv2_bounded_test
        (⟨ρ, hρ_cd, hρ_cpt, Set.subset_univ _⟩ : 𝓓((⊤ : Opens R2), ℝ)) j j
      have hpdj_cont : Continuous (partialDeriv2 j j ρ) :=
        (contDiff_partialDeriv2 hρ_cd j j).continuous
      exact (hv_int.norm.const_mul M).mono'
        ((hpdj_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hv_int.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    rw [← integral_sub (hsub_int 0) (hsub_int 1),
      show (fun y ↦ partialDeriv2 0 0 ρ (x - y) * v y - partialDeriv2 1 1 ρ (x - y) * v y) =
        fun y ↦ W1p.value ψ y * td2Test1 Ω θ y from funext fun y ↦ by
          rw [td2Test1_shifted_bump hρ_cd hρ_cpt hsub_Ω y]
          by_cases hy : x - y ∈ tsupport ρ
          · simp only [v, hη_one y (hsub_V y hy), one_mul]; ring
          · have h00 := hpd2_zero 0 0 y hy
            have h11 := hpd2_zero 1 1 y hy
            simp only [ρ] at h00 h11
            simp [ρ, h00, h11]]
    exact hμ.2.2 θ

/-- **Local convolution identity (`eq:dense_local_convolution`)** and sharp pointwise variation
bound: if `η = 1` on `V ⊆ Ω` and `closedBall x δ ⊆ V`, then
`‖TD²(localMollFn η ψ δ)(x)‖ ≤ ∫ y : Ω, ρ_δ(x - y) d|μ|(y)`. -/
theorem norm_td2Classical_localMollFn_le {Ω : Opens R2} {η : 𝓓(Ω, ℝ)} {ψ : W1p volume Ω 1}
    {μ : VectorMeasure Ω R2} (hμ : HasDistTD2Measure Ω ψ μ)
    {V : Set R2} (hVΩ : V ⊆ (Ω : Set R2)) (hη_one : ∀ y ∈ V, η y = 1)
    {δ : ℝ} (hδ : 0 < δ) {x : R2} (hball : Metric.closedBall x δ ⊆ V) :
    ‖td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x‖ ≤
      ∫ y : Ω, (stdBump δ hδ).normed volume (x - y.1) ∂μ.variation := by
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hρ_cd := (stdBump δ hδ).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))
  have hρ_cpt := (stdBump δ hδ).hasCompactSupport_normed (μ := volume)
  have hsub_Ω : ∀ y : R2, x - y ∈ tsupport ρ → y ∈ (Ω : Set R2) := fun y hy ↦
    hVΩ (hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      rw [(stdBump δ hδ).tsupport_normed_eq (μ := volume), Metric.mem_closedBall,
        dist_zero_right, rOut_stdBump] at hy
      exact hy))
  let θ : 𝓓(Ω, ℝ) := shiftedBumpTest hρ_cd hρ_cpt hsub_Ω
  have hcoord := td2Classical_localMollFn_eq_pairing hμ hVΩ hη_one hδ hball
  have hfin : IsFiniteMeasure μ.variation := ⟨hμ.1.variation_univ_lt_top⟩
  obtain ⟨h, hh_int, hh_unit, hpair⟩ := exists_rnDeriv_unit μ
  let w : R2 := td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw, norm_zero]
    exact integral_nonneg fun y ↦ (stdBump δ hδ).nonneg_normed _
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let q : R2 := (‖w‖⁻¹) • w
    have hq_norm : ‖q‖ = 1 := by simp [q, norm_smul, inv_mul_cancel₀ hpos.ne']
    let Φ : Ω → R2 := fun y ↦ (θ y) • q
    have hΦ_m : AEStronglyMeasurable Φ μ.variation :=
      ((θ.continuous.comp continuous_subtype_val).smul continuous_const).aestronglyMeasurable
    obtain ⟨Bθ, _, hBθ, _⟩ := exists_testFunction_bound θ
    have hpair_eq := hpair Φ hΦ_m ⟨Bθ, fun y ↦ by simp [Φ, norm_smul, hq_norm, hBθ y.1]⟩
    have hlhs : (∫ᵛ y : Ω, Φ y 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
        (∫ᵛ y : Ω, Φ y 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]) = ‖w‖ := by
      have hsc : ∀ i : Fin 2,
          ∫ᵛ y : Ω, Φ y i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] =
            q i * ∫ᵛ y : Ω, θ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] :=
        fun i ↦ by
          let σ := coordSignedMeasure μ i
          have hfi : σ.Integrable (fun y : Ω ↦ θ y.1) := by
            have hle : σ.variation ≤ μ.variation := variation_coordSignedMeasure_le μ i
            exact ((integrable_const Bθ).mono'
              (θ.continuous.comp continuous_subtype_val).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hBθ y.1)).mono_measure hle
          have hlin : (fun y : Ω ↦ Φ y i) = fun y : Ω ↦ q i * θ y.1 := by
            funext y; simp [Φ, mul_comm]
          have hfqi : σ.Integrable (fun y : Ω ↦ q i * θ y.1) := hfi.const_mul (q i)
          rw [hlin,
            VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hfqi,
            VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hfi,
            integral_const_mul, integral_const_mul]
          ring
      rw [hsc 0, hsc 1, ← hcoord 0, ← hcoord 1]
      have : ⟪q, w⟫_ℝ = ‖w‖ := by
        rw [show q = (‖w‖⁻¹) • w from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
        using this
    rw [hlhs] at hpair_eq
    change ‖w‖ ≤ ∫ y : Ω, ρ (x - y.1) ∂μ.variation
    rw [hpair_eq]
    have hρ_int : Integrable (fun y : Ω ↦ ρ (x - y.1)) μ.variation :=
      (integrable_const Bθ).mono'
        (θ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          change ‖θ y.1‖ ≤ Bθ; rw [Real.norm_eq_abs]; exact hBθ y.1)
    have hinner_int : Integrable (fun y : Ω ↦ ⟪Φ y, h y⟫_ℝ) μ.variation :=
      hρ_int.mono' (hΦ_m.inner hh_int.aestronglyMeasurable)
        (hh_unit.mono fun y hy ↦ by
          calc ‖⟪Φ y, h y⟫_ℝ‖ ≤ ‖Φ y‖ * ‖h y‖ := abs_real_inner_le_norm _ _
            _ = |θ y.1| * 1 := by simp [Φ, norm_smul, hq_norm, hy]
            _ = ρ (x - y.1) := by
                simp only [mul_one, θ, shiftedBumpTest, ρ]
                exact abs_of_nonneg ((stdBump δ hδ).nonneg_normed _))
    refine integral_mono_ae hinner_int hρ_int (hh_unit.mono fun y hy ↦ ?_)
    calc ⟪Φ y, h y⟫_ℝ ≤ ‖Φ y‖ * ‖h y‖ := real_inner_le_norm _ _
      _ = |θ y.1| * 1 := by simp [Φ, norm_smul, hq_norm, hy]
      _ = ρ (x - y.1) := by
          simp only [mul_one, θ, shiftedBumpTest, ρ]
          exact abs_of_nonneg ((stdBump δ hδ).nonneg_normed _)

/-- Tonelli/Fubini bound for one term of `M_k`:
`∫_Ω φ(x) ‖TD²(localMollFn η ψ δ)(x)‖ dx ≤ ∫_Ω (ρ_δ * φ)(y) d|μ|(y)`. -/
theorem integral_mul_norm_td2Classical_localMollFn_le {Ω : Opens R2}
    (hbd : Bornology.IsBounded (Ω : Set R2))
    {φ η : 𝓓(Ω, ℝ)} (hφ_nn : ∀ x, 0 ≤ φ x)
    {ψ : W1p volume Ω 1} {μ : VectorMeasure Ω R2} (hμ : HasDistTD2Measure Ω ψ μ)
    {V : Set R2} (hVΩ : V ⊆ (Ω : Set R2)) (hη_one : ∀ y ∈ V, η y = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ x ∈ tsupport (φ : R2 → ℝ), Metric.closedBall x δ ⊆ V) :
    ∫ x in (Ω : Set R2), φ x * ‖td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x‖ ≤
      ∫ y : Ω, ((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ : R2 → ℝ)) y.1 ∂μ.variation := by
  let ρ : R2 → ℝ := (stdBump δ hδ).normed volume
  have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set R2)) :=
    ⟨by simpa using hbd.measure_lt_top (μ := volume)⟩
  have hfinμ : IsFiniteMeasure μ.variation := ⟨hμ.1.variation_univ_lt_top⟩
  let g : R2 × Ω → ℝ := fun p ↦ φ p.1 * ρ (p.1 - p.2.1)
  have hg_cont : Continuous g :=
    (φ.continuous.comp continuous_fst).mul
      ((stdBump δ hδ).continuous_normed.comp
        (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨Mφ, _, hMφ, _⟩ := exists_testFunction_bound φ
  obtain ⟨Mρ, hMρ⟩ :=
    ((stdBump δ hδ).continuous_normed (μ := volume)).bounded_above_of_compact_support
      ((stdBump δ hδ).hasCompactSupport_normed (μ := volume))
  have hg_int : Integrable g ((volume.restrict (Ω : Set R2)).prod μ.variation) :=
    (integrable_const (Mφ * max Mρ 0)).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hMφ p.1) ((hMρ _).trans (le_max_left _ _)) (norm_nonneg _)
          (le_trans (abs_nonneg _) (hMφ p.1)))
  have htd_cont : Continuous (fun x ↦ ‖td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x‖) := by
    have hcd := (localMollFn η ψ δ hδ).contDiff
    have hpd2c : ∀ j k : Fin 2, Continuous (partialDeriv2 j k (localMollFn η ψ δ hδ : R2 → ℝ)) :=
      fun j k ↦ (contDiff_partialDeriv2 hcd j k).continuous
    have heq : td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) = fun x ↦
        (2 * partialDeriv2 0 1 (localMollFn η ψ δ hδ : R2 → ℝ) x) •
          EuclideanSpace.single 0 (1 : ℝ) +
        (partialDeriv2 0 0 (localMollFn η ψ δ hδ : R2 → ℝ) x -
          partialDeriv2 1 1 (localMollFn η ψ δ hδ : R2 → ℝ) x) •
          EuclideanSpace.single 1 (1 : ℝ) := by
      funext x; ext i; fin_cases i <;> simp [td2Classical]
    exact continuous_norm.comp (by
      rw [heq]
      exact (((hpd2c 0 1).const_mul 2).smul continuous_const).add
        (((hpd2c 0 0).sub (hpd2c 1 1)).smul continuous_const))
  have hlhs_int : Integrable
      (fun x ↦ φ x * ‖td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x‖)
      (volume.restrict (Ω : Set R2)) :=
    ((φ.continuous.mul htd_cont).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right).integrableOn
  have h1 : ∫ x in (Ω : Set R2), φ x * ‖td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x‖ ≤
      ∫ x in (Ω : Set R2), ∫ y : Ω, g (x, y) ∂μ.variation := by
    refine integral_mono hlhs_int hg_int.integral_prod_left fun x ↦ ?_
    by_cases hx : x ∈ tsupport (φ : R2 → ℝ)
    · calc φ x * ‖td2Classical (localMollFn η ψ δ hδ : R2 → ℝ) x‖
          ≤ φ x * ∫ y : Ω, ρ (x - y.1) ∂μ.variation :=
            mul_le_mul_of_nonneg_left
              (norm_td2Classical_localMollFn_le hμ hVΩ hη_one hδ (hsupp x hx)) (hφ_nn x)
        _ = ∫ y : Ω, g (x, y) ∂μ.variation := (integral_const_mul (φ x) _).symm
    · simp [g, image_eq_zero_of_notMem_tsupport hx]
  rw [integral_integral_swap hg_int] at h1
  refine h1.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
  have hsym : ∀ x : R2, φ x * ρ (x - y.1) = ρ (y.1 - x) * φ x := fun x ↦ by
    rw [mul_comm, ← neg_sub y.1 x]
    change (stdBump δ hδ).normed volume (-(y.1 - x)) * φ x =
      (stdBump δ hδ).normed volume (y.1 - x) * φ x
    rw [ContDiffBump.normed_neg]
  calc ∫ x in (Ω : Set R2), φ x * ρ (x - y.1)
      = ∫ x : R2, ρ (y.1 - x) * φ x := by
        rw [← integral_indicator Ω.isOpen.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set R2)
        · rw [indicator_of_mem hxΩ, hsym x]
        · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hxΩ (φ.tsupport_subset ht)
          simp [indicator_of_notMem hxΩ, h0]
    _ = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ : R2 → ℝ)) y.1 := by
        change _ = ∫ t : R2, ρ t * φ (y.1 - t)
        simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
          (fun t : R2 ↦ ρ t * φ (y.1 - t)) volume y.1

/-! ### 3. Integration by Parts for `C^∞(Ω)` Functions with `L¹` Classical `TD²` -/

private lemma ibp_test_pair {Ω : Opens R2} (f θ : 𝓓(Ω, ℝ)) (j k : Fin 2) :
    ∫ x in (Ω : Set R2), f x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y
        (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1) =
      ∫ x in (Ω : Set R2), θ x * partialDeriv2 j k (f : R2 → ℝ) x := by
  have h1 : ∀ (a b : 𝓓(Ω, ℝ)) (i : Fin 2),
      ∫ x in (Ω : Set R2), a x * lineDeriv ℝ (b : R2 → ℝ) x (EuclideanSpace.single i 1) =
        -∫ x in (Ω : Set R2), partialDeriv i (a : R2 → ℝ) x * b x := fun a b i ↦ by
    let ei : R2 := EuclideanSpace.single i (1 : ℝ)
    have hweak := ((W1p.hasWeakFDerivOn (W1p.ofTestFunctionₗ volume Ω 1 a)).hasWeakLineDerivOn
      ei).integral_lineDeriv_smul_eq_neg_integral_smul b
    have hfv : W1p.value (W1p.ofTestFunctionₗ volume Ω 1 a) =ᵐ[volume.restrict (Ω : Set R2)]
        (a : R2 → ℝ) := by
      rw [W1p.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae (mu := volume) 1 a
    have hfg : W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 a) =ᵐ[volume.restrict (Ω : Set R2)]
        fun x ↦ ∇ (a : R2 → ℝ) x := by
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) 1 a
    simp only [smul_eq_mul] at hweak
    have hlhs : ∫ x : R2, lineDeriv ℝ (b : R2 → ℝ) x ei *
          W1p.value (W1p.ofTestFunctionₗ volume Ω 1 a) x =
        ∫ x in (Ω : Set R2), a x * lineDeriv ℝ (b : R2 → ℝ) x ei := by
      have hzero : ∀ x : R2, x ∉ (Ω : Set R2) → lineDeriv ℝ (b : R2 → ℝ) x ei = 0 :=
        fun x hx ↦ TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (b.tsupport_subset h)) ei
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx]]
      exact integral_congr_ae (hfv.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
    have hrhs : ∫ x : R2, b x *
          (innerSL ℝ (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 1 a) x)) ei =
        ∫ x in (Ω : Set R2), partialDeriv i (a : R2 → ℝ) x * b x := by
      have hzero : ∀ x : R2, x ∉ (Ω : Set R2) → b x = 0 :=
        fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (b.tsupport_subset h)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx]]
      exact integral_congr_ae (hfg.mono fun x hx ↦ by
        dsimp only
        rw [hx, innerSL_apply_apply]
        simp [ei, gradient, partialDeriv, mul_comm])
    rw [← hlhs, hweak, hrhs]
  let θk : 𝓓(Ω, ℝ) :=
    ⟨partialDeriv k (θ : R2 → ℝ),
      contDiff_partialDeriv θ.contDiff k,
      HasCompactSupport.intro θ.hasCompactSupport fun y hy ↦ by
        have hev : (θ : R2 → ℝ) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simp [partialDeriv, hev.fderiv_eq],
      fun y hy ↦ θ.tsupport_subset <| by
        by_contra hnot
        have hopen : IsOpen (tsupport (θ : R2 → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
        exact (notMem_tsupport_iff_eventuallyEq.mpr (by
          filter_upwards [hopen.mem_nhds hnot] with z hz
          have h0 : (θ : R2 → ℝ) =ᶠ[𝓝 z] 0 :=
            Filter.eventually_of_mem (hopen.mem_nhds hz)
              fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
          simp [partialDeriv, h0.fderiv_eq])) hy⟩
  let fj : 𝓓(Ω, ℝ) :=
    ⟨partialDeriv j (f : R2 → ℝ),
      contDiff_partialDeriv f.contDiff j,
      HasCompactSupport.intro f.hasCompactSupport fun y hy ↦ by
        have hev : (f : R2 → ℝ) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simp [partialDeriv, hev.fderiv_eq],
      fun y hy ↦ f.tsupport_subset <| by
        by_contra hnot
        have hopen : IsOpen (tsupport (f : R2 → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
        exact (notMem_tsupport_iff_eventuallyEq.mpr (by
          filter_upwards [hopen.mem_nhds hnot] with z hz
          have h0 : (f : R2 → ℝ) =ᶠ[𝓝 z] 0 :=
            Filter.eventually_of_mem (hopen.mem_nhds hz)
              fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
          simp [partialDeriv, h0.fderiv_eq])) hy⟩
  have hθk_eq : (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y (EuclideanSpace.single k 1)) = (θk : R2 → ℝ) :=
    funext fun y ↦ (θ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  rw [hθk_eq, h1 f θk j]
  have hswap : ∫ x in (Ω : Set R2), partialDeriv j (f : R2 → ℝ) x * θk x =
      ∫ x in (Ω : Set R2), fj x * lineDeriv ℝ (θ : R2 → ℝ) x (EuclideanSpace.single k 1) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      change partialDeriv j (f : R2 → ℝ) x * partialDeriv k (θ : R2 → ℝ) x =
        partialDeriv j (f : R2 → ℝ) x * lineDeriv ℝ (θ : R2 → ℝ) x (EuclideanSpace.single k 1)
      rw [(θ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]; rfl)
  rw [hswap, h1 fj θ k, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hcomm : partialDeriv k (partialDeriv j (f : R2 → ℝ)) x =
      partialDeriv2 j k (f : R2 → ℝ) x := by
    have hsymm := (f.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have hclm : ∀ v w : R2,
        fderiv ℝ (fun y ↦ fderiv ℝ (f : R2 → ℝ) y v) x w =
          fderiv ℝ (fderiv ℝ (f : R2 → ℝ)) x w v := fun v w ↦ by
      have hf1 := (f.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
        (by simp) x
      have := (hf1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
      simpa using congrArg (fun L : R2 →L[ℝ] ℝ ↦ L w) this
    change fderiv ℝ (fun y ↦ fderiv ℝ (f : R2 → ℝ) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (f : R2 → ℝ) y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single j 1)
    rw [hclm, hclm]
    exact hsymm _ _
  change partialDeriv k (partialDeriv j (f : R2 → ℝ)) x * θ x = _
  rw [hcomm, mul_comm]

private lemma exists_local_smooth_match {Ω : Opens R2} {g : R2 → ℝ}
    (hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set R2)) (θ : 𝓓(Ω, ℝ)) :
    ∃ f : 𝓓(Ω, ℝ), ∀ y ∈ tsupport (θ : R2 → ℝ), ∀ᶠ z in 𝓝 y, f z = g z := by
  obtain ⟨ζ, hζ_one, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    θ.hasCompactSupport θ.tsupport_subset
  have hfg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ζ x * g x) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ by
      by_cases hx : x ∈ (Ω : Set R2)
      · exact ζ.contDiff.contDiffAt.mul (hg_cd.contDiffAt (Ω.isOpen.mem_nhds hx))
      · have hnot : x ∉ tsupport (ζ : R2 → ℝ) := fun ht ↦ hx (ζ.tsupport_subset ht)
        have hev : (fun y ↦ ζ y * g y) =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
            fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨⟨fun x ↦ ζ x * g x, hfg_cd, ζ.hasCompactSupport.mul_right,
    fun x hx ↦ ζ.tsupport_subset (tsupport_mul_subset_left (f := (ζ : R2 → ℝ)) (g := g) hx)⟩,
    fun y hy ↦ ?_⟩
  exact Filter.Eventually.mono (mem_nhdsSet_iff_forall.mp hζ_one y hy) fun z hz ↦ by
    change ζ z * g z = g z; rw [hz, one_mul]

/-- A `C^∞(Ω)` representative `g` of `u ∈ W^{1,1}(Ω)` with `TD² g ∈ L¹(Ω; ℝ²)` satisfies
`HasDistTD2L1 Ω u (TD² g)`. -/
theorem hasDistTD2L1_of_contDiffOn {Ω : Opens R2} {u : W1p volume Ω 1} {g : R2 → ℝ}
    (hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set R2))
    (hu_ae : W1p.value u =ᵐ[volume.restrict (Ω : Set R2)] g)
    (hg_lp : MemLp (td2Classical g) 1 (volume.restrict (Ω : Set R2))) :
    HasDistTD2L1 Ω u (hg_lp.toLp (td2Classical g)) := by
  have hld_zero : ∀ (θ : 𝓓(Ω, ℝ)) (j k : Fin 2) (x : R2), x ∉ tsupport (θ : R2 → ℝ) →
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y (EuclideanSpace.single k 1))
        x (EuclideanSpace.single j 1) = 0 := fun θ j k x ht ↦ by
    have hev : (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y (EuclideanSpace.single k 1)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ht] with z hz
      have h0z : (θ : R2 → ℝ) =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hz)
          fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
      simp [(θ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv, h0z.fderiv_eq]
    simp [hev.lineDeriv_eq]
  constructor
  · intro θ
    obtain ⟨f, hf⟩ := exists_local_smooth_match hg_cd θ
    have hl : ∫ x in (Ω : Set R2), W1p.value u x * td2Test0 Ω θ x =
        2 * ∫ x in (Ω : Set R2), f x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y
          (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 0 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hu_ae.mono fun x hx ↦ ?_)
      change W1p.value u x * td2Test0 Ω θ x = _
      dsimp only
      rw [hx]
      by_cases ht : x ∈ tsupport (θ : R2 → ℝ)
      · rw [show f x = g x from (hf x ht).self_of_nhds]; dsimp only [td2Test0]; ring
      · simp [td2Test0, hld_zero θ 0 1 x ht]
    rw [hl, ibp_test_pair f θ 0 1, ← integral_const_mul]
    refine integral_congr_ae (hg_lp.coeFn_toLp.mono fun x hx ↦ ?_)
    change 2 * (θ x * partialDeriv2 0 1 (f : R2 → ℝ) x) =
      θ x * (hg_lp.toLp (td2Classical g) x 0)
    rw [hx]
    by_cases ht : x ∈ tsupport (θ : R2 → ℝ)
    · have hpd : partialDeriv 1 (f : R2 → ℝ) =ᶠ[𝓝 x] partialDeriv 1 g :=
        (eventually_eventually_nhds.mpr (hf x ht)).mono fun z hz ↦ by
          simp [partialDeriv, Filter.EventuallyEq.fderiv_eq hz]
      have hpd2 : partialDeriv2 0 1 (f : R2 → ℝ) x = partialDeriv2 0 1 g x := by
        simp [partialDeriv2, Filter.EventuallyEq.fderiv_eq hpd]
      simp [td2Classical, hpd2]; ring
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · intro θ
    obtain ⟨f, hf⟩ := exists_local_smooth_match hg_cd θ
    have hld_int : ∀ j : Fin 2, IntegrableOn (fun x ↦ f x *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1)) (Ω : Set R2) volume := fun j ↦ by
      have hpd : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv j (θ : R2 → ℝ)) :=
        contDiff_partialDeriv θ.contDiff j
      have hc : Continuous (fun x ↦ lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y
          (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)) := by
        have h1 : (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y (EuclideanSpace.single j 1)) =
            partialDeriv j (θ : R2 → ℝ) :=
          funext fun y ↦ (θ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
        have h2 : (fun x ↦ lineDeriv ℝ (partialDeriv j (θ : R2 → ℝ)) x
            (EuclideanSpace.single j 1)) = partialDeriv2 j j (θ : R2 → ℝ) :=
          funext fun x ↦ (hpd.differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [h1, h2]
        exact (contDiff_partialDeriv2 θ.contDiff j j).continuous
      exact ((f.continuous.mul hc).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right).integrableOn
    have hpd_int : ∀ j : Fin 2, IntegrableOn (fun x ↦ θ x * partialDeriv2 j j (f : R2 → ℝ) x)
        (Ω : Set R2) volume := fun j ↦
      ((θ.continuous.mul
        (contDiff_partialDeriv2 f.contDiff j j).continuous).integrable_of_hasCompactSupport
        θ.hasCompactSupport.mul_right).integrableOn
    have hl : ∫ x in (Ω : Set R2), W1p.value u x * td2Test1 Ω θ x =
        (∫ x in (Ω : Set R2), f x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y
          (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1)) -
        (∫ x in (Ω : Set R2), f x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (θ : R2 → ℝ) y
          (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)) := by
      rw [← integral_sub (hld_int 0) (hld_int 1)]
      refine integral_congr_ae (hu_ae.mono fun x hx ↦ ?_)
      change W1p.value u x * td2Test1 Ω θ x = _
      dsimp only
      rw [hx]
      by_cases ht : x ∈ tsupport (θ : R2 → ℝ)
      · rw [show f x = g x from (hf x ht).self_of_nhds]; dsimp only [td2Test1]; ring
      · simp [td2Test1, hld_zero θ 0 0 x ht, hld_zero θ 1 1 x ht]
    rw [hl, ibp_test_pair f θ 0 0, ibp_test_pair f θ 1 1,
      ← integral_sub (hpd_int 0) (hpd_int 1)]
    refine integral_congr_ae (hg_lp.coeFn_toLp.mono fun x hx ↦ ?_)
    change θ x * partialDeriv2 0 0 (f : R2 → ℝ) x - θ x * partialDeriv2 1 1 (f : R2 → ℝ) x =
      θ x * (hg_lp.toLp (td2Classical g) x 1)
    rw [hx]
    by_cases ht : x ∈ tsupport (θ : R2 → ℝ)
    · have hpd2 : ∀ j : Fin 2,
          partialDeriv2 j j (f : R2 → ℝ) x = partialDeriv2 j j g x := fun j ↦ by
        have hpd : partialDeriv j (f : R2 → ℝ) =ᶠ[𝓝 x] partialDeriv j g :=
          (eventually_eventually_nhds.mpr (hf x ht)).mono fun z hz ↦ by
            simp [partialDeriv, Filter.EventuallyEq.fderiv_eq hz]
        simp [partialDeriv2, Filter.EventuallyEq.fderiv_eq hpd]
      simp [td2Classical, hpd2]; ring
    · simp [image_eq_zero_of_notMem_tsupport ht]

end Papers.arxiv_2611_07837
