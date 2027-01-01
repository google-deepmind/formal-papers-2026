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

public import Papers.arxiv_2611_07837.DualityOptimality

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2611_07837.PlanarLipschitzBridge
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.RectifiableBoundary
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Planar
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Sections 6.2–6.4: Zero-Collision Minimizers, Square Non-Uniqueness, and Disk Saddle Flow

Formalizes:
* `smoothToW1p`, `value_smoothToW1p_ae`, `hasDistTD2L1_smoothToW1p`: reusable embedding of
  `f ∈ C^∞(U)` (`U ⊇ closure Ω` open, `Ω` bounded) into `W^{1,1}(Ω)` with `TD²` equal to
  `td2Classical f`.
* `corollary_6_2_zero_collision_minimizers` (Corollary 6.2, `cor:zero_collision_minimizers`).
* `unitSquare`, `admissibleDomain_unitSquare`, `proposition_6_3_nonuniqueness`
  (Proposition 6.3, `prop:nonuniqueness`).
* `openDisk`, `admissibleDomain_openDisk`, `section_6_4_disk_saddle_competitor` (Section 6.4).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real symmDiff Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Reusable `C^∞(U) → W^{1,1}(Ω)` Embedding and `TD²` Identification -/

/-- Embed a function `f ∈ C^∞(U)` (`U ⊇ closure Ω` open, `Ω` bounded) into `W^{1,1}(Ω)` via a
smooth cutoff equal to `1` on a neighborhood of `closure Ω`. -/
def smoothToW1p {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    (f : R2 → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : W1p volume Ω 1 :=
  let hcut := hbd.isCompact_closure.exists_contDiff_cutoff hU hsub
  let χ : R2 → ℝ := Classical.choose hcut
  let hχ := Classical.choose_spec hcut
  let φ : 𝓓((⊤ : Opens R2), ℝ) :=
    { toFun := fun x ↦ χ x * f x
      contDiff' := hf.contDiff_smul_of_tsupport_subset hU hχ.1.contDiffOn hχ.2.2.2.2
      hasCompactSupport' := hχ.2.2.2.1.mul_right
      tsupport_subset' := subset_univ _ }
  W1p.restrictL (mu := volume) (p := 1) le_top (W1p.ofTestFunctionₗ volume (⊤ : Opens R2) 1 φ)

/-- `W1p.value (smoothToW1p ... f hf) =ᵐ f` on `Ω`. -/
theorem value_smoothToW1p_ae {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    (f : R2 → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    W1p.value (smoothToW1p hbd hU hsub f hf) =ᵐ[volume.restrict (Ω : Set R2)] f := by
  dsimp only [smoothToW1p]
  set hcut := hbd.isCompact_closure.exists_contDiff_cutoff hU hsub
  set χ : R2 → ℝ := Classical.choose hcut
  set hχ := Classical.choose_spec hcut
  set φ : 𝓓((⊤ : Opens R2), ℝ) :=
    { toFun := fun x ↦ χ x * f x
      contDiff' := hf.contDiff_smul_of_tsupport_subset hU hχ.1.contDiffOn hχ.2.2.2.2
      hasCompactSupport' := hχ.2.2.2.1.mul_right
      tsupport_subset' := subset_univ _ }
  filter_upwards [
    W1p.value_restrictL_ae (mu := volume) (p := 1) (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume (⊤ : Opens R2) 1 φ),
    ae_restrict_of_ae_restrict_of_subset (subset_univ (Ω : Set R2))
      (testFunctionLp_apply_ae (mu := volume) 1 φ),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, W1p.value_ofTestFunctionₗ, h2]
  have hx1 : χ x = 1 := interior_subset (hχ.2.2.1 (subset_closure hx))
  change χ x * f x = f x
  rw [hx1, one_mul]

/-- `td2Classical f` is in `L¹(Ω; ℝ²)` for `f ∈ C^∞(U)` (`U ⊇ closure Ω`). -/
theorem memLp_td2Classical_of_contDiffOn {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {f : R2 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    MemLp (td2Classical f) 1 (volume.restrict (Ω : Set R2)) := by
  have h2 : ContDiffOn ℝ 2 f U := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hc0 : ContinuousOn (fun x ↦ 2 * partialDeriv2 0 1 f x) (closure (Ω : Set R2)) :=
    continuousOn_const.mul
      ((contDiffOn_partialDeriv_one hU (contDiffOn_partialDeriv hU h2 1) 0).continuousOn.mono hsub)
  have hc1 : ContinuousOn (fun x ↦ partialDeriv2 0 0 f x - partialDeriv2 1 1 f x)
      (closure (Ω : Set R2)) :=
    ((contDiffOn_partialDeriv_one hU (contDiffOn_partialDeriv hU h2 0) 0).continuousOn.mono
      hsub).sub
      ((contDiffOn_partialDeriv_one hU (contDiffOn_partialDeriv hU h2 1) 1).continuousOn.mono hsub)
  have hc : ContinuousOn (td2Classical f) (closure (Ω : Set R2)) := by
    have heq : td2Classical f = fun x ↦
        (2 * partialDeriv2 0 1 f x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (partialDeriv2 0 0 f x - partialDeriv2 1 1 f x) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext x; ext i; fin_cases i <;> simp [td2Classical]
    rw [heq]
    exact (hc0.smul continuousOn_const).add (hc1.smul continuousOn_const)
  exact memLp_one_iff_integrable.mpr
    ((hc.integrableOn_compact hbd.isCompact_closure).mono_set subset_closure)

/-- For `f ∈ C^∞(U)` (`U ⊇ closure Ω` open, `Ω` bounded), `smoothToW1p` has distributional `TD²`
equal to `(memLp_td2Classical_of_contDiffOn ...).toLp (td2Classical f)`. -/
theorem hasDistTD2L1_smoothToW1p {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    (f : R2 → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    let hmem := memLp_td2Classical_of_contDiffOn hbd hU hsub hf
    HasDistTD2L1 Ω (smoothToW1p hbd hU hsub f hf) (hmem.toLp (td2Classical f)) := by
  intro hmem
  have hcut := hbd.isCompact_closure.exists_contDiff_cutoff hU hsub
  set χ : R2 → ℝ := Classical.choose hcut
  have hχ := Classical.choose_spec hcut
  let ftilde : R2 → ℝ := fun x ↦ χ x * f x
  have hft_cd : ContDiff ℝ (⊤ : ℕ∞) ftilde :=
    hf.contDiff_smul_of_tsupport_subset hU hχ.1.contDiffOn hχ.2.2.2.2
  have hft_eq : ∀ x ∈ (Ω : Set R2), ftilde =ᶠ[𝓝 x] f := fun x hx ↦ by
    have hnhd : interior (χ ⁻¹' {1}) ∈ 𝓝 x :=
      isOpen_interior.mem_nhds (hχ.2.2.1 (subset_closure hx))
    filter_upwards [hnhd] with y hy
    change χ y * f y = f y
    rw [show χ y = 1 from interior_subset hy, one_mul]
  have htd_eq : ∀ x ∈ (Ω : Set R2), td2Classical ftilde x = td2Classical f x := fun x hx ↦ by
    have hp1 : ∀ k : Fin 2, partialDeriv k ftilde =ᶠ[𝓝 x] partialDeriv k f := fun k ↦ by
      filter_upwards [eventually_eventually_nhds.mpr (hft_eq x hx)] with y hy
      have hy' : ftilde =ᶠ[𝓝 y] f := hy
      simp [partialDeriv, hy'.fderiv_eq]
    ext i; fin_cases i <;>
      simp [td2Classical, partialDeriv2, (hp1 0).fderiv_eq, (hp1 1).fderiv_eq]
  have hibp : ∀ (g : R2 → ℝ) (φ : 𝓓(Ω, ℝ)) (j : Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) g →
      ∫ x in (Ω : Set R2), g x * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1) =
        -∫ x in (Ω : Set R2), partialDeriv j g x * φ x := fun g φ j hg ↦ by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
    have hφ1 : ContDiff ℝ 1 (φ : R2 → ℝ) := φ.contDiff.of_le (by norm_num)
    have heq_s : ∀ x : R2,
        g x * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1) +
        partialDeriv j g x * φ x =
          lineDeriv ℝ (fun y ↦ g y * φ y) x (EuclideanSpace.single j 1) := fun x ↦ by
      have hd1 := (hg1.differentiable one_ne_zero x).hasFDerivAt
      have hd2 := (hφ1.differentiable one_ne_zero x).hasFDerivAt
      have hfd := hd1.mul hd2
      have hld : lineDeriv ℝ (g * (φ : R2 → ℝ)) x (EuclideanSpace.single j 1) =
          fderiv ℝ (g * (φ : R2 → ℝ)) x (EuclideanSpace.single j 1) :=
        ((hg1.mul hφ1).differentiable one_ne_zero x).lineDeriv_eq_fderiv
      rw [show lineDeriv ℝ (fun y ↦ g y * φ y) x (EuclideanSpace.single j 1) =
          lineDeriv ℝ (g * (φ : R2 → ℝ)) x (EuclideanSpace.single j 1) from rfl,
        hld, hfd.fderiv, (hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      simp [partialDeriv]; ring
    have hzero : ∫ x : R2, lineDeriv ℝ (fun y ↦ g y * φ y) x (EuclideanSpace.single j 1) = 0 := by
      let ψ : 𝓓((⊤ : Opens R2), ℝ) :=
        { toFun := fun y ↦ g y * φ y
          contDiff' := hg.mul φ.contDiff
          hasCompactSupport' := φ.hasCompactSupport.mul_left
          tsupport_subset' := subset_univ _ }
      exact TestFunction.integral_lineDeriv_eq_zero (μ := volume) ψ (EuclideanSpace.single j 1)
    have hrest : ∫ x in (Ω : Set R2),
        lineDeriv ℝ (fun y ↦ g y * φ y) x (EuclideanSpace.single j 1) = 0 := by
      rw [← hzero, ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set R2)
      · simp [indicator_of_mem hx]
      · have hnot : x ∉ tsupport (φ : R2 → ℝ) := fun hm ↦ hx (φ.tsupport_subset hm)
        have hev : (fun y ↦ g y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
          simp [hy]
        rw [indicator_of_notMem hx]
        dsimp only
        rw [((hg1.mul hφ1).differentiable one_ne_zero x).lineDeriv_eq_fderiv, hev.fderiv_eq]
        simp
    have hi1 : IntegrableOn
        (fun x ↦ g x * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1))
        (Ω : Set R2) volume :=
      ((hg1.continuous.mul (((hφ1.fderiv_right (m := 0) (by norm_num)).continuous.comp continuous_id
        |> fun hc ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp hc)
        |> fun hc ↦ hc.congr fun x ↦ ((hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv).symm))
        |>.continuousOn.integrableOn_compact hbd.isCompact_closure).mono_set subset_closure
    have hi2 : IntegrableOn (fun x ↦ partialDeriv j g x * φ x) (Ω : Set R2) volume :=
      ((((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        (hg1.fderiv_right (m := 0) (by norm_num)).continuous).mul φ.continuous).continuousOn
        |>.integrableOn_compact hbd.isCompact_closure).mono_set subset_closure
    have hsum : (∫ x in (Ω : Set R2),
          g x * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1)) +
        (∫ x in (Ω : Set R2), partialDeriv j g x * φ x) = 0 := by
      rw [← integral_add hi1 hi2]
      exact (integral_congr_ae (ae_of_all _ heq_s)).trans hrest
    linarith
  have h2 : ContDiff ℝ 2 ftilde := hft_cd.of_le (by norm_num)
  have hpd_cd : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (partialDeriv k ftilde) :=
    contDiff_partialDeriv hft_cd
  have hval_ft : W1p.value (smoothToW1p hbd hU hsub f hf) =ᵐ[volume.restrict (Ω : Set R2)]
      ftilde := by
    filter_upwards [value_smoothToW1p_ae hbd hU hsub f hf,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, (hft_eq x hxΩ).eq_of_nhds]
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hL : ∫ x in (Ω : Set R2), W1p.value (smoothToW1p hbd hU hsub f hf) x * td2Test0 Ω φ x =
        ∫ x in (Ω : Set R2), ftilde x * td2Test0 Ω φ x :=
      integral_congr_ae (hval_ft.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL, show ∫ x in (Ω : Set R2), ftilde x * td2Test0 Ω φ x =
        2 * ∫ x in (Ω : Set R2),
          ftilde x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y
            (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 0 1) by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by simp only [td2Test0]; ring)]
    let φ₁ : 𝓓(Ω, ℝ) :=
      { toFun := fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)
        contDiff' := by
          have heq : (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) =
              partialDeriv 1 (φ : R2 → ℝ) := funext fun y ↦
            ((φ.contDiff.of_le (by norm_num)).differentiable one_ne_zero y).lineDeriv_eq_fderiv
          rw [heq]; exact contDiff_partialDeriv φ.contDiff 1
        hasCompactSupport' := by
          have hsub_s : Function.support
              (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) ⊆
              tsupport (φ : R2 → ℝ) := fun y hy ↦ by
            by_contra hnot
            have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
            exact hy (by
              dsimp only
              rw [((φ.contDiff.of_le (by norm_num)).differentiable
                one_ne_zero y).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp)
          exact HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact hsub_s
        tsupport_subset' := fun y hy ↦ φ.tsupport_subset (closure_minimal (fun z hz ↦ by
          by_contra hnot
          have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
          exact hz (by
            dsimp only
            rw [((φ.contDiff.of_le (by norm_num)).differentiable
              one_ne_zero z).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp))
          (isClosed_tsupport _) hy) }
    have hstep1 := hibp ftilde φ₁ 0 hft_cd
    have hstep2 := hibp (partialDeriv 0 ftilde) φ 1 (hpd_cd 0)
    have hsym : ∀ x : R2, partialDeriv2 1 0 ftilde x = partialDeriv2 0 1 ftilde x :=
      partialDeriv2_symm_of_contDiff h2
    have hR : ∫ x in (Ω : Set R2), φ x * (hmem.toLp (td2Classical f)) x 0 =
        ∫ x in (Ω : Set R2), (2 * partialDeriv2 0 1 ftilde x) * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, ← htd_eq x hxΩ]; simp [td2Classical]; ring
    rw [hR]
    change 2 * ∫ x in (Ω : Set R2),
        ftilde x * lineDeriv ℝ (φ₁ : R2 → ℝ) x (EuclideanSpace.single 0 1) = _
    rw [hstep1, show ∫ x in (Ω : Set R2), partialDeriv 0 ftilde x * φ₁ x =
        ∫ x in (Ω : Set R2), partialDeriv 0 ftilde x *
          lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single 1 1) from rfl,
      hstep2, neg_neg, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change 2 * (partialDeriv2 1 0 ftilde x * φ x) = 2 * partialDeriv2 0 1 ftilde x * φ x
    rw [hsym x]; ring
  · have hL : ∫ x in (Ω : Set R2), W1p.value (smoothToW1p hbd hU hsub f hf) x * td2Test1 Ω φ x =
        ∫ x in (Ω : Set R2), ftilde x * td2Test1 Ω φ x :=
      integral_congr_ae (hval_ft.mono fun x hx ↦ by dsimp only; rw [hx])
    let mk_d : Fin 2 → 𝓓(Ω, ℝ) := fun k ↦
      { toFun := fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single k 1)
        contDiff' := by
          have heq : (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single k 1)) =
              partialDeriv k (φ : R2 → ℝ) := funext fun y ↦
            ((φ.contDiff.of_le (by norm_num)).differentiable one_ne_zero y).lineDeriv_eq_fderiv
          rw [heq]; exact contDiff_partialDeriv φ.contDiff k
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
          φ.hasCompactSupport.isCompact fun y hy ↦ by
            by_contra hnot
            have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
            exact hy (by
              dsimp only
              rw [((φ.contDiff.of_le (by norm_num)).differentiable
                one_ne_zero y).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp)
        tsupport_subset' := fun y hy ↦ φ.tsupport_subset (closure_minimal (fun z hz ↦ by
          by_contra hnot
          have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
          exact hz (by
            dsimp only
            rw [((φ.contDiff.of_le (by norm_num)).differentiable
              one_ne_zero z).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp))
          (isClosed_tsupport _) hy) }
    have hi_term : ∀ k : Fin 2, IntegrableOn (fun x ↦
        ftilde x * lineDeriv ℝ (mk_d k : R2 → ℝ) x (EuclideanSpace.single k 1))
        (Ω : Set R2) volume := fun k ↦ by
      have hc : Continuous (fun x ↦
          lineDeriv ℝ (mk_d k : R2 → ℝ) x (EuclideanSpace.single k 1)) := by
        have heq : (fun x ↦ lineDeriv ℝ (mk_d k : R2 → ℝ) x (EuclideanSpace.single k 1)) =
            partialDeriv k (mk_d k : R2 → ℝ) := funext fun x ↦
          (((mk_d k).contDiff.of_le (by norm_num)).differentiable one_ne_zero x).lineDeriv_eq_fderiv
        rw [heq]; exact (contDiff_partialDeriv (mk_d k).contDiff k).continuous
      exact (((hft_cd.continuous).mul hc).continuousOn.integrableOn_compact
        hbd.isCompact_closure).mono_set subset_closure
    have hi_p : ∀ k : Fin 2, IntegrableOn (fun x ↦ partialDeriv2 k k ftilde x * φ x)
        (Ω : Set R2) volume := fun k ↦
      (((continuous_partialDeriv2_of_two h2 k k).mul φ.continuous).continuousOn
        |>.integrableOn_compact hbd.isCompact_closure).mono_set subset_closure
    have h0 := hibp ftilde (mk_d 0) 0 hft_cd
    have h1 := hibp ftilde (mk_d 1) 1 hft_cd
    have hsplit : ∫ x in (Ω : Set R2), ftilde x * td2Test1 Ω φ x =
        (∫ x in (Ω : Set R2),
          ftilde x * lineDeriv ℝ (mk_d 0 : R2 → ℝ) x (EuclideanSpace.single 0 1)) -
        ∫ x in (Ω : Set R2),
          ftilde x * lineDeriv ℝ (mk_d 1 : R2 → ℝ) x (EuclideanSpace.single 1 1) := by
      rw [← integral_sub (hi_term 0) (hi_term 1)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [td2Test1, mk_d, mul_sub]; rfl
    have hp0_eq : ∫ x in (Ω : Set R2), partialDeriv 0 ftilde x * (mk_d 0) x =
        -∫ x in (Ω : Set R2), partialDeriv2 0 0 ftilde x * φ x :=
      hibp (partialDeriv 0 ftilde) φ 0 (hpd_cd 0)
    have hp1_eq : ∫ x in (Ω : Set R2), partialDeriv 1 ftilde x * (mk_d 1) x =
        -∫ x in (Ω : Set R2), partialDeriv2 1 1 ftilde x * φ x :=
      hibp (partialDeriv 1 ftilde) φ 1 (hpd_cd 1)
    rw [hL, hsplit, h0, h1, hp0_eq, hp1_eq, neg_neg, neg_neg, ← integral_sub (hi_p 0) (hi_p 1)]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, ← htd_eq x hxΩ]; simp [td2Classical]; ring

/-! ### 2. Corollary 6.2: Zero-Collision Minimizers -/

/-- **Corollary 6.2 (`cor:zero_collision_minimizers`)**: for a bounded connected Lipschitz domain
`Ω ⊂ ℝ²` and any quadratic kernel polynomial `q = quadKernelPoly α β γ δ`, both minima equal `0`,
the minimizers in `𝒜` and `ℬ` are exactly `q + 𝒦₀`, `q` is the unique minimizer when `Ω` is not
a disk, and on a disk `ball x₀ R` all minimizers have the form `q + t q₀` (`t ∈ ℝ`). -/
theorem corollary_6_2_zero_collision_minimizers {Ω : Opens R2}
    (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    (hconn : IsConnected (Ω : Set R2))
    (α β γ δ : ℝ) :
    let hbd : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
    let q : W1p volume Ω 1 :=
      smoothToW1p hbd isOpen_univ (subset_univ _) (quadKernelPoly α β γ δ)
        (contDiff_quadKernelPoly α β γ δ).contDiffOn
    HasDistTD2L1 Ω q 0 ∧
    (∀ ψ ∈ AdmissibleB Ω q, relaxedEnergy Ω ψ = 0 ↔ ψ - q ∈ zeroTraceKernel Ω) ∧
    (∀ ψ ∈ AdmissibleB Ω q, ψ - q ∈ zeroTraceKernel Ω → ψ ∈ AdmissibleA Ω q) ∧
    (∀ ψ ∈ AdmissibleA Ω q, ∀ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω ψ g → (denseEnergyL1 Ω g = 0 ↔ ψ - q ∈ zeroTraceKernel Ω)) ∧
    ((¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R) →
      ∀ ψ ∈ AdmissibleB Ω q, relaxedEnergy Ω ψ = 0 ↔ ψ = q) ∧
    (∀ (x₀ : R2) (R : ℝ), 0 < R → (Ω : Set R2) = Metric.ball x₀ R →
      ∃ q₀ : W1p volume Ω 1,
        W1p.value q₀ =ᵐ[volume.restrict (Ω : Set R2)] diskKernelGen x₀ R ∧
        ∀ ψ ∈ AdmissibleB Ω q,
          relaxedEnergy Ω ψ = 0 ↔ ∃ t : ℝ, ψ = q + t • q₀) := by
  intro hbd q
  have hq0 : HasDistTD2L1 Ω q 0 := by
    have h1 := hasDistTD2L1_smoothToW1p hbd isOpen_univ (subset_univ _)
      (quadKernelPoly α β γ δ) (contDiff_quadKernelPoly α β γ δ).contDiffOn
    have hzero_lp : (memLp_td2Classical_of_contDiffOn hbd isOpen_univ (subset_univ _)
        (contDiff_quadKernelPoly α β γ δ).contDiffOn).toLp
        (td2Classical (quadKernelPoly α β γ δ)) = 0 := by
      apply Lp.ext
      filter_upwards [(memLp_td2Classical_of_contDiffOn hbd isOpen_univ (subset_univ _)
        (contDiff_quadKernelPoly α β γ δ).contDiffOn).coeFn_toLp,
        Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))] with x hx hz
      rw [hx, hz, Pi.zero_apply, td2Classical_quadKernelPoly]
    dsimp only at h1; rwa [hzero_lp] at h1
  have hcz : ∀ i : Fin 2, coordSignedMeasure (0 : VectorMeasure Ω R2) i = 0 :=
    fun i ↦ by ext s _; simp [coordSignedMeasure_apply]
  have hint0_lp : ∀ (φ : 𝓓(Ω, ℝ)) (i : Fin 2),
      ∫ x in (Ω : Set R2), φ x * (0 : Lp R2 1 (volume.restrict (Ω : Set R2))) x i = 0 :=
    fun φ i ↦ (integral_congr_ae ((Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))).mono
      fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, PiLp.zero_apply, mul_zero])).trans
      (integral_zero _ _)
  have hsub_int : ∀ (t : R2 → ℝ) (ht : Continuous t ∧ HasCompactSupport t) (ψ : W1p volume Ω 1),
      ∫ x in (Ω : Set R2), W1p.value (ψ - q) x * t x =
        (∫ x in (Ω : Set R2), W1p.value ψ x * t x) - ∫ x in (Ω : Set R2), W1p.value q x * t x := by
    intro t ht ψ
    obtain ⟨M, hM⟩ := ht.2.exists_bound_of_continuous ht.1
    have hi : ∀ w : W1p volume Ω 1, IntegrableOn (fun x ↦ W1p.value w x * t x) (Ω : Set R2) :=
      fun w ↦ ((L1.integrable_coeFn (W1p.value w)).norm.const_mul (max M 0)).mono'
        ((L1.integrable_coeFn (W1p.value w)).aestronglyMeasurable.mul ht.1.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
    rw [← integral_sub (hi ψ) (hi q)]
    exact integral_congr_ae ((W1p.value_sub_ae ψ q).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply, sub_mul])
  have hsub0_of_K : ∀ ψ, ψ - q ∈ zeroTraceKernel Ω → HasDistTD2L1 Ω (ψ - q) 0 := fun ψ hK ↦
    let hKm := mem_zeroTraceKernel_iff.mp hK
    ⟨fun φ ↦ by rw [hKm.2.2.1 φ, hcz 0, VectorMeasure.integral_zero_vectorMeasure, hint0_lp φ 0],
     fun φ ↦ by rw [hKm.2.2.2 φ, hcz 1, VectorMeasure.integral_zero_vectorMeasure, hint0_lp φ 1]⟩
  have hdiff_zero : ∀ ψ ∈ AdmissibleB Ω q,
      relaxedEnergy Ω ψ = 0 ↔ ψ - q ∈ zeroTraceKernel Ω := by
    intro ψ hψ
    have hψ_m := mem_admissibleB_iff.mp hψ
    constructor
    · intro hE
      have hvar0 : (td2Measure Ω ψ).variation Set.univ = 0 := by
        simp only [relaxedEnergy_def] at hE
        have htr0 : ((td2Measure Ω ψ).variation Set.univ).toReal = 0 :=
          (mul_eq_zero.mp hE).resolve_left (by positivity)
        exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right
          (hasDistTD2Measure_td2Measure hψ_m.1).1.variation_univ_lt_top.ne
      have hμ0 : td2Measure Ω ψ = 0 :=
        VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hvar0)
      have hm := hasDistTD2Measure_td2Measure hψ_m.1
      rw [hμ0] at hm
      exact mem_zeroTraceKernel_iff.mpr ⟨hψ_m.2, hm.1,
        fun φ ↦ by rw [hsub_int _ (td2Test0_cont_cpt Ω φ) ψ, hm.2.1 φ, hq0.1 φ, hint0_lp φ 0,
          sub_zero],
        fun φ ↦ by rw [hsub_int _ (td2Test1_cont_cpt Ω φ) ψ, hm.2.2 φ, hq0.2 φ, hint0_lp φ 1,
          sub_zero]⟩
    · intro hK
      have hψ0 : HasDistTD2L1 Ω ψ 0 := by simpa [sub_add_cancel] using (hsub0_of_K ψ hK).add hq0
      rw [relaxedEnergy_eq_denseEnergyL1 hψ0, denseEnergyL1_def]
      have hz : ∫ x in (Ω : Set R2), ‖(0 : Lp R2 1 (volume.restrict (Ω : Set R2))) x‖ = 0 :=
        (integral_congr_ae ((Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))).mono
          fun x hx ↦ by rw [hx, Pi.zero_apply, norm_zero])).trans (integral_zero _ _)
      rw [hz, mul_zero]
  have hK_in_A : ∀ ψ ∈ AdmissibleB Ω q, ψ - q ∈ zeroTraceKernel Ω → ψ ∈ AdmissibleA Ω q :=
    fun ψ hψ hK ↦ mem_admissibleA_iff.mpr
      ⟨⟨0, by simpa [sub_add_cancel] using (hsub0_of_K ψ hK).add hq0⟩,
        (mem_admissibleB_iff.mp hψ).2⟩
  have hgeom := proposition_4_2_kernel_geometry hne hΩ hconn
  refine ⟨hq0, hdiff_zero, hK_in_A, fun ψ hψ g hg ↦ ?_, fun hnd ψ hψ ↦ ?_,
    fun x₀ R hR hball ↦ ?_⟩
  · rw [← relaxedEnergy_eq_denseEnergyL1 hg]
    exact hdiff_zero ψ (admissibleA_subset_admissibleB hψ)
  · rw [hdiff_zero ψ hψ, hgeom.1 hnd, Submodule.mem_bot, sub_eq_zero]
  · obtain ⟨q₀, hq₀_val, hq₀_span⟩ := hgeom.2 x₀ R hR hball
    refine ⟨q₀, hq₀_val, fun ψ hψ ↦ ?_⟩
    rw [hdiff_zero ψ hψ, hq₀_span, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, eq_add_of_sub_eq' ht.symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, by abel⟩

/-! ### 3. Proposition 6.3: Non-Uniqueness on the Unit Square -/

/-- The open unit square `(0, 1)² ⊂ ℝ²`. -/
def unitSquare : Opens R2 :=
  ⟨{x : R2 | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)⟩

theorem mem_unitSquare_iff {x : R2} :
    x ∈ (unitSquare : Set R2) ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- `unitSquare` satisfies Standing Assumption 2 (`AdmissibleDomain`). -/
theorem admissibleDomain_unitSquare : AdmissibleDomain unitSquare := by
  have hne : (unitSquare : Set R2).Nonempty :=
    ⟨mkR2 (1 / 2) (1 / 2), by
      rw [mem_unitSquare_iff]; simp only [mkR2_apply_zero, mkR2_apply_one, mem_Ioo]; norm_num⟩
  have hconv : Convex ℝ (unitSquare : Set R2) := by
    intro x hx y hy a b ha hb hab
    rw [mem_unitSquare_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] at hx hy ⊢
    rcases hx with ⟨⟨hx0, hx1⟩, hx2, hx3⟩
    rcases hy with ⟨⟨hy0, hy1⟩, hy2, hy3⟩
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have : ContractibleSpace (unitSquare : Set R2) := hconv.contractibleSpace hne
  have hbd : Bornology.IsBounded (unitSquare : Set R2) := by
    rw [Metric.isBounded_iff_subset_ball (0 : R2)]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    rw [mem_unitSquare_iff] at hx
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    nlinarith [norm_nonneg x, hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hLip : IsBoundedLipschitzDomain (unitSquare : Set R2) := by
    have heq : euclid2ToProd '' (unitSquare : Set R2) = TauCeti.openUnitSquare := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact TauCeti.mem_openUnitSquare.mpr (mem_unitSquare_iff.mp hx)
      · intro hz
        exact ⟨mkR2 z.fst z.snd,
          mem_unitSquare_iff.mpr (by
            simpa [mkR2_apply_zero, mkR2_apply_one] using TauCeti.mem_openUnitSquare.mp hz),
          by apply WithLp.ofLp_injective 2; ext1 <;>
            simp [euclid2ToProd, mkR2_apply_zero, mkR2_apply_one]⟩
    exact isBoundedLipschitzDomain_of_isLipschitzDomainWith hbd
      (heq ▸ TauCeti.isLipschitzDomainWith_openUnitSquare)
  exact ⟨hne, hLip, hconv.isConnected hne, inferInstance⟩

/-- The minimizing family `ψ_a(x, y) = xy + a sin(π x) sin(π y)` on `(0, 1)²`. -/
@[expose]
def squareMinFamily (a : ℝ) (x : R2) : ℝ :=
  x 0 * x 1 + a * Real.sin (π * x 0) * Real.sin (π * x 1)

theorem contDiff_squareMinFamily (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (squareMinFamily a) := by
  have hc : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((hc 0).mul (hc 1)).add
    (((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hc 0))))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (hc 1))))

theorem td2Classical_squareMinFamily (a : ℝ) (x : R2) :
    td2Classical (squareMinFamily a) x =
      mkR2 (2 + 2 * a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1)) 0 := by
  have hp0 : ∀ y : R2, partialDeriv 0 (squareMinFamily a) y =
      y 1 + a * π * Real.cos (π * y 0) * Real.sin (π * y 1) := fun y ↦ by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hs0 := (Real.hasDerivAt_sin (π * y 0)).comp_hasFDerivAt y (h0.const_mul π)
    have hs1 := (Real.hasDerivAt_sin (π * y 1)).comp_hasFDerivAt y (h1.const_mul π)
    have hfd0 := (h0.mul h1).add ((hs0.const_mul a).mul hs1)
    have hfd : HasFDerivAt (squareMinFamily a) _ y :=
      hfd0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [squareMinFamily])
    change fderiv ℝ (squareMinFamily a) y (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp; ring
  have hp1 : ∀ y : R2, partialDeriv 1 (squareMinFamily a) y =
      y 0 + a * π * Real.sin (π * y 0) * Real.cos (π * y 1) := fun y ↦ by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hs0 := (Real.hasDerivAt_sin (π * y 0)).comp_hasFDerivAt y (h0.const_mul π)
    have hs1 := (Real.hasDerivAt_sin (π * y 1)).comp_hasFDerivAt y (h1.const_mul π)
    have hfd0 := (h0.mul h1).add ((hs0.const_mul a).mul hs1)
    have hfd : HasFDerivAt (squareMinFamily a) _ y :=
      hfd0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [squareMinFamily])
    change fderiv ℝ (squareMinFamily a) y (EuclideanSpace.single 1 1) = _
    rw [hfd.fderiv]; simp; ring
  have h01 : partialDeriv2 0 1 (squareMinFamily a) x =
      1 + a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1) := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hs0 := (Real.hasDerivAt_sin (π * x 0)).comp_hasFDerivAt x (h0.const_mul π)
    have hc1 := (Real.hasDerivAt_cos (π * x 1)).comp_hasFDerivAt x (h1.const_mul π)
    have hfd := (h0.add ((hs0.const_mul (a * π)).mul hc1)).congr_of_eventuallyEq
      (Eventually.of_forall hp1)
    change fderiv ℝ (partialDeriv 1 (squareMinFamily a)) x (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp; ring
  have h00 : partialDeriv2 0 0 (squareMinFamily a) x =
      -(a * π ^ 2 * Real.sin (π * x 0) * Real.sin (π * x 1)) := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hc0 := (Real.hasDerivAt_cos (π * x 0)).comp_hasFDerivAt x (h0.const_mul π)
    have hs1 := (Real.hasDerivAt_sin (π * x 1)).comp_hasFDerivAt x (h1.const_mul π)
    have hfd := (h1.add ((hc0.const_mul (a * π)).mul hs1)).congr_of_eventuallyEq
      (Eventually.of_forall hp0)
    change fderiv ℝ (partialDeriv 0 (squareMinFamily a)) x (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp; ring
  have h11 : partialDeriv2 1 1 (squareMinFamily a) x =
      -(a * π ^ 2 * Real.sin (π * x 0) * Real.sin (π * x 1)) := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hs0 := (Real.hasDerivAt_sin (π * x 0)).comp_hasFDerivAt x (h0.const_mul π)
    have hc1 := (Real.hasDerivAt_cos (π * x 1)).comp_hasFDerivAt x (h1.const_mul π)
    have hfd := (h0.add ((hs0.const_mul (a * π)).mul hc1)).congr_of_eventuallyEq
      (Eventually.of_forall hp1)
    change fderiv ℝ (partialDeriv 1 (squareMinFamily a)) x (EuclideanSpace.single 1 1) = _
    rw [hfd.fderiv]; simp; ring
  ext i; fin_cases i
  · simp [td2Classical, h01, mkR2_apply_zero]; ring
  · simp [td2Classical, h00, h11, mkR2_apply_one]

/-- Helper: `∫ x in unitSquare, f (x 0) (x 1) = ∫ u in Ioo 0 1, ∫ v in Ioo 0 1, f u v`. -/
private lemma setIntegral_unitSquare {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 1)) :
    ∫ x in (unitSquare : Set R2), f (x 0) (x 1) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v := by
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (euclid2ToProd.toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph).toMeasurableEquiv
  have hmp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 : MeasurePreserving (WithLp.ofLp (p := 2) (V := ℝ × ℝ)) volume (volume.prod volume) :=
      WithLp.volume_preserving_ofLp ℝ ℝ
    exact h1.comp euclid2ToProd.measurePreserving
  have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = (unitSquare : Set R2) := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, mem_unitSquare_iff, e]; rfl
  have h1 : ∫ x in (unitSquare : Set R2), f (x 0) (x 1) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f p.1 p.2 ∂(volume.prod volume) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
    rfl
  rw [h1, ← Measure.prod_restrict]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change ∫ p, Function.uncurry f p ∂_ = _
  rw [MeasureTheory.integral_prod (Function.uncurry f) hint]
  simp only [Function.uncurry_apply_pair]
  simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_Ioc_eq_integral_Ioo]

/-- Every singleton in `ℝ²` has `μHE[1]`-measure zero. -/
theorem euclideanHausdorffMeasure_singleton_zero (x : R2) :
    (μHE[1] : Measure R2) {x} = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top
    (X := R2) (d₁ := 0) (d₂ := 1) Nat.zero_lt_one {x} with h | h
  · exact h
  · exfalso; simp at h

/-- On the hyperplane boundary `⟪x, n⟫ = c` of the open half-space `{y : ℝ² | ⟪y, n⟫ < c}`
(`‖n‖ = 1`), the measure-theoretic outer unit normal equals `n`. -/
theorem outerNormal_setOf_inner_lt_eq {n : R2} (hn : ‖n‖ = 1) (c : ℝ) {x : R2}
    (hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) {y : R2 | ⟪y, n⟫_ℝ < c})
    (hxc : ⟪x, n⟫_ℝ = c) :
    TauCeti.outerNormal volume (⊤ : Opens R2) {y : R2 | ⟪y, n⟫_ℝ < c} x = n := by
  let H : Set R2 := {y : R2 | ⟪y, n⟫_ℝ < c}
  let ν : R2 := TauCeti.outerNormal volume (⊤ : Opens R2) H x
  have hν_norm : ‖ν‖ = 1 := TauCeti.norm_outerNormal hx
  have hscale : ∀ r : ℝ, 0 < r → (fun z : R2 ↦ x + r • z) ⁻¹' H = {z : R2 | ⟪z, n⟫_ℝ < 0} :=
    fun r hr ↦ by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, H, inner_add_left, real_inner_smul_left, hxc]
      constructor <;> intro h <;> nlinarith
  have htend := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    (μ := (volume : Measure R2)) (by simp : 2 ≤ Module.finrank ℝ R2) hx (isCompact_closedBall 0 1)
  have hconst : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (((fun z : R2 ↦ x + r • z) ⁻¹' H) ∆ {z : R2 | ⟪z, ν⟫_ℝ < 0} ∩ closedBall 0 1) =
        volume (({z : R2 | ⟪z, n⟫_ℝ < 0} ∆ {z : R2 | ⟪z, ν⟫_ℝ < 0}) ∩ closedBall 0 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hscale r hr]
  have hvol0 :
      volume (({z : R2 | ⟪z, n⟫_ℝ < 0} ∆ {z : R2 | ⟪z, ν⟫_ℝ < 0}) ∩ closedBall 0 1) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun r hr ↦ hr.symm)) htend
  by_contra hne
  have hd_pos : 0 < ‖ν - n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let W : Set R2 := {z : R2 | ‖z‖ < 1 ∧ ⟪z, n⟫_ℝ < 0 ∧ 0 < ⟪z, ν⟫_ℝ}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_norm (continuous_const : Continuous fun _ : R2 ↦ (1 : ℝ))).inter
      ((isOpen_lt ((continuous_id : Continuous (id : R2 → R2)).inner
          (continuous_const : Continuous fun _ : R2 ↦ n))
          (continuous_const : Continuous fun _ : R2 ↦ (0 : ℝ))).inter
        (isOpen_lt (continuous_const : Continuous fun _ : R2 ↦ (0 : ℝ))
          ((continuous_id : Continuous (id : R2 → R2)).inner
            (continuous_const : Continuous fun _ : R2 ↦ ν))))
  have hW_sub : W ⊆ ({z : R2 | ⟪z, n⟫_ℝ < 0} ∆ {z : R2 | ⟪z, ν⟫_ℝ < 0}) ∩ closedBall 0 1 := by
    rintro z ⟨hz1, hzn, hzν⟩
    refine ⟨Or.inl ⟨hzn, not_lt.mpr hzν.le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz1.le
  have hW_ne : W.Nonempty := by
    let z₀ : R2 := (1 / (2 * ‖ν - n‖)) • (ν - n)
    have hz_n : ‖z₀‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hd_pos.ne']
    have hlt : ⟪ν, n⟫_ℝ < 1 := by
      have hle := real_inner_le_norm ν n; rw [hν_norm, hn, mul_one] at hle
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      have hsq : ‖ν - n‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hν_norm, hn, heq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hinner_diff : ⟪ν - n, n⟫_ℝ < 0 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hn, one_pow]; linarith
    have hinner_pos : 0 < ⟪ν - n, ν⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, real_inner_comm]; linarith
    refine ⟨z₀, by rw [hz_n]; norm_num, ?_, ?_⟩
    · simp only [z₀, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (by positivity) hinner_diff
    · simp only [z₀, real_inner_smul_left]
      exact mul_pos (by positivity) hinner_pos
  have hpos : 0 < volume W := hW_open.measure_pos volume hW_ne
  exact (ne_of_gt hpos) (measure_mono_null hW_sub hvol0)

/-- Every open half-space `{z : ℝ² | ⟪z, n⟫ < c}` (`‖n‖ = 1`) has locally finite perimeter on
`ℝ²`. -/
theorem hasLocallyFinitePerimeterOn_setOf_inner_lt {n : R2} (hn : ‖n‖ = 1) (c : ℝ) :
    PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn
      volume (⊤ : Opens R2) {z : R2 | ⟪z, n⟫_ℝ < c} := by
  let H : Set R2 := {z : R2 | ⟪z, n⟫_ℝ < c}
  have hH_open : IsOpen H := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  refine ⟨?_, fun K hK _ ↦ ?_⟩
  · refine (locallyIntegrable_iff.mpr fun K hK ↦
      (integrableOn_const (μ := volume) (C := (1 : ℝ)) hK.measure_lt_top.ne).mono'
        (((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hH_open.measurableSet).restrict)
        (ae_of_all _ fun z ↦ by
          change ‖H.indicator (fun _ ↦ (1 : ℝ)) z‖ ≤ 1
          by_cases hz : z ∈ H <;> simp [hz])).locallyIntegrableOn (↑(⊤ : Opens R2))
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (c • n)
    let R : ℝ := max r 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨⟨Metric.ball (c • n) R, Metric.isOpen_ball⟩,
      hr.trans (Metric.ball_subset_ball (le_max_left _ _)), ?_⟩
    have hc_eq : ⟪c • n, n⟫_ℝ = c := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have hper := TauCeti.perimeter_ball_setOf_inner_lt hn (c • n) hR
    rw [hc_eq] at hper
    rw [show TauCeti.totalVariationOn volume ⟨Metric.ball (c • n) R, Metric.isOpen_ball⟩
        (H.indicator (1 : R2 → ℝ)) =
        TauCeti.perimeter volume ⟨Metric.ball (c • n) R, Metric.isOpen_ball⟩ H from
      (TauCeti.perimeter_def ..).symm, hper]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne

/-- On `unitSquare`, the constant field `Z = (1, 0)` satisfies `smoothBC Z ν = 0`
`μHE[1]`-a.e. on `∂*(unitSquare)`. -/
theorem smoothBC_const_e0_unitSquare_ae :
    ∀ᵐ y ∂(μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (unitSquare : Set R2)),
      smoothBC (fun _ ↦ mkR2 1 0) y
        (TauCeti.outerNormal volume (⊤ : Opens R2) (unitSquare : Set R2) y) = 0 := by
  let ν := TauCeti.outerNormal volume (⊤ : Opens R2) (unitSquare : Set R2)
  let R := TauCeti.reducedBoundary volume (⊤ : Opens R2) (unitSquare : Set R2)
  have hΩ_lfp : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn
      volume (⊤ : Opens R2) (unitSquare : Set R2) :=
    admissibleDomain_unitSquare.isLipschitz.hasLocallyFinitePerimeterOn
  have hbd_eq : ∀ x ∈ R, (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) ∧
      x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    have hfr := TauCeti.reducedBoundary_subset_frontier hx
    have hcl := closure_minimal (s := (unitSquare : Set R2))
      (t := {y : R2 | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 1})
      (fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩)
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)) hfr.1
    refine ⟨?_, hcl.1, hcl.2⟩
    by_contra hnot
    push Not at hnot
    have hin : x ∈ (unitSquare : Set R2) :=
      ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hcl.1.2 hnot.2.1⟩,
       ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hcl.2.2 hnot.2.2.2⟩⟩
    exact hfr.2 (by rwa [unitSquare.isOpen.interior_eq])
  have hnorm_on_edge : ∀ (y n : R2) (c r : ℝ), y ∈ R → ‖n‖ = 1 → ⟪y, n⟫_ℝ = c → 0 < r →
      (∀ z ∈ Metric.ball y r, z ∈ (unitSquare : Set R2) ↔ ⟪z, n⟫_ℝ < c) →
      ν y = n := fun y n c r hyR hn hyc hr heq ↦ by
    let U : Opens R2 := ⟨Metric.ball y r, Metric.isOpen_ball⟩
    have hH_lfp := hasLocallyFinitePerimeterOn_setOf_inner_lt hn c
    have hae : (unitSquare : Set R2) =ᵐ[volume.restrict (U : Set R2)] {z : R2 | ⟪z, n⟫_ℝ < c} := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
      exact heq z hz
    have hyU : y ∈ (U : Set R2) := Metric.mem_ball_self hr
    have hyH : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) {z : R2 | ⟪z, n⟫_ℝ < c} := by
      have heq_rb := hΩ_lfp.reducedBoundary_inter_open_eq_of_ae_eq hH_lfp le_top hae
      have : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens R2) (unitSquare : Set R2) ∩ U :=
        ⟨hyR, hyU⟩
      rw [heq_rb] at this; exact this.1
    calc ν y = TauCeti.outerNormal volume (⊤ : Opens R2) {z : R2 | ⟪z, n⟫_ℝ < c} y :=
          hΩ_lfp.outerNormal_eq_of_ae_eq_on_open hH_lfp le_top hae ⟨hyR, hyU⟩
      _ = n := outerNormal_setOf_inner_lt_eq hn c hyH hyc
  have hunit_e : ∀ (i : Fin 2) (s : ℝ), |s| = 1 →
      ‖EuclideanSpace.single i s‖ = 1 := fun i s hs ↦ by
    rw [PiLp.norm_single, Real.norm_eq_abs, hs]
  have hbc_simp : ∀ y, smoothBC (fun _ ↦ mkR2 1 0) y (ν y) = 2 * ν y 0 * ν y 1 := fun y ↦ by
    simp [smoothBC]
  let C : Set R2 := {mkR2 0 0, mkR2 1 0, mkR2 0 1, mkR2 1 1}
  have hC_zero : (μHE[1] : Measure R2) C = 0 := by
    refine measure_union_null (euclideanHausdorffMeasure_singleton_zero _) ?_
    refine measure_union_null (euclideanHausdorffMeasure_singleton_zero _) ?_
    exact measure_union_null (euclideanHausdorffMeasure_singleton_zero _)
      (euclideanHausdorffMeasure_singleton_zero _)
  have hnotC : ∀ᵐ y ∂(μHE[1] : Measure R2).restrict R, y ∉ C := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy ↦ by
      change ¬ y ∉ C at hy; exact not_not.mp hy)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hC_zero) (zero_le))
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary, hnotC] with y hyR hyC
  rw [hbc_simp]
  obtain ⟨hor, hI0, hI1⟩ := hbd_eq y hyR
  have hdist_coord : ∀ z : R2, ∀ r : ℝ, z ∈ Metric.ball y r →
      |z 0 - y 0| < r ∧ |z 1 - y 1| < r := fun z r hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact ⟨(abs_coord_le_norm (z - y) 0).trans_lt hz, (abs_coord_le_norm (z - y) 1).trans_lt hz⟩
  have hinner_single : ∀ (z : R2) (i : Fin 2) (s : ℝ),
      ⟪z, EuclideanSpace.single i s⟫_ℝ = s * z i := fun z i s ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp
  rcases hor with hx | hx | hy | hy
  · have h1 : y 1 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hI1.1 fun h ↦ hyC ?_, lt_of_le_of_ne hI1.2 fun h ↦ hyC ?_⟩
      · left; ext k; fin_cases k <;> simp [hx, h.symm]
      · right; right; left; ext k; fin_cases k <;> simp [hx, h]
    let r := min (y 1) (min (1 - y 1) (1 / 2))
    have hr : 0 < r := lt_min h1.1 (lt_min (sub_pos.mpr h1.2) (by norm_num))
    have hνeq := hnorm_on_edge y (EuclideanSpace.single 0 (-1)) 0 r hyR
      (hunit_e 0 (-1) (by norm_num)) (by rw [hinner_single, hx]; ring) hr fun z hz ↦ by
        obtain ⟨h0, h1z⟩ := hdist_coord z r hz
        have hr1 : r ≤ y 1 := min_le_left _ _
        have hr2 : r ≤ 1 - y 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hr3 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [hinner_single, mem_unitSquare_iff]
        constructor <;> intro h
        · linarith [h.1.1]
        · exact ⟨⟨by linarith, by linarith [(abs_lt.mp h0).2]⟩,
            ⟨by linarith [(abs_lt.mp h1z).1], by linarith [(abs_lt.mp h1z).2]⟩⟩
    rw [hνeq]; simp
  · have h1 : y 1 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hI1.1 fun h ↦ hyC ?_, lt_of_le_of_ne hI1.2 fun h ↦ hyC ?_⟩
      · right; left; ext k; fin_cases k <;> simp [hx, h.symm]
      · right; right; right; ext k; fin_cases k <;> simp [hx, h]
    let r := min (y 1) (min (1 - y 1) (1 / 2))
    have hr : 0 < r := lt_min h1.1 (lt_min (sub_pos.mpr h1.2) (by norm_num))
    have hνeq := hnorm_on_edge y (EuclideanSpace.single 0 1) 1 r hyR
      (hunit_e 0 1 (by norm_num)) (by rw [hinner_single, hx]; ring) hr fun z hz ↦ by
        obtain ⟨h0, h1z⟩ := hdist_coord z r hz
        have hr1 : r ≤ y 1 := min_le_left _ _
        have hr2 : r ≤ 1 - y 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hr3 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [hinner_single, mem_unitSquare_iff]
        constructor <;> intro h
        · linarith [h.1.2]
        · exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith⟩,
            ⟨by linarith [(abs_lt.mp h1z).1], by linarith [(abs_lt.mp h1z).2]⟩⟩
    rw [hνeq]; simp
  · have h0 : y 0 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hI0.1 fun h ↦ hyC ?_, lt_of_le_of_ne hI0.2 fun h ↦ hyC ?_⟩
      · left; ext k; fin_cases k <;> simp [hy, h.symm]
      · right; left; ext k; fin_cases k <;> simp [hy, h]
    let r := min (y 0) (min (1 - y 0) (1 / 2))
    have hr : 0 < r := lt_min h0.1 (lt_min (sub_pos.mpr h0.2) (by norm_num))
    have hνeq := hnorm_on_edge y (EuclideanSpace.single 1 (-1)) 0 r hyR
      (hunit_e 1 (-1) (by norm_num)) (by rw [hinner_single, hy]; ring) hr fun z hz ↦ by
        obtain ⟨h0z, h1z⟩ := hdist_coord z r hz
        have hr1 : r ≤ y 0 := min_le_left _ _
        have hr2 : r ≤ 1 - y 0 := (min_le_right _ _).trans (min_le_left _ _)
        have hr3 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [hinner_single, mem_unitSquare_iff]
        constructor <;> intro h
        · linarith [h.2.1]
        · exact ⟨⟨by linarith [(abs_lt.mp h0z).1], by linarith [(abs_lt.mp h0z).2]⟩,
            ⟨by linarith, by linarith [(abs_lt.mp h1z).2]⟩⟩
    rw [hνeq]; simp
  · have h0 : y 0 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hI0.1 fun h ↦ hyC ?_, lt_of_le_of_ne hI0.2 fun h ↦ hyC ?_⟩
      · right; right; left; ext k; fin_cases k <;> simp [hy, h.symm]
      · right; right; right; ext k; fin_cases k <;> simp [hy, h]
    let r := min (y 0) (min (1 - y 0) (1 / 2))
    have hr : 0 < r := lt_min h0.1 (lt_min (sub_pos.mpr h0.2) (by norm_num))
    have hνeq := hnorm_on_edge y (EuclideanSpace.single 1 1) 1 r hyR
      (hunit_e 1 1 (by norm_num)) (by rw [hinner_single, hy]; ring) hr fun z hz ↦ by
        obtain ⟨h0z, h1z⟩ := hdist_coord z r hz
        have hr1 : r ≤ y 0 := min_le_left _ _
        have hr2 : r ≤ 1 - y 0 := (min_le_right _ _).trans (min_le_left _ _)
        have hr3 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [hinner_single, mem_unitSquare_iff]
        constructor <;> intro h
        · linarith [h.2.2]
        · exact ⟨⟨by linarith [(abs_lt.mp h0z).1], by linarith [(abs_lt.mp h0z).2]⟩,
            ⟨by linarith [(abs_lt.mp h1z).1], by linarith⟩⟩
    rw [hνeq]; simp

/-- **Proposition 6.3 (`prop:nonuniqueness`)**: on `Ω = (0, 1)²` with lifting `ψ_b(x, y) = xy`,
both minima equal `2 / π`, every `ψ_a(x, y) = xy + a sin(π x) sin(π y)` (`0 ≤ a ≤ π⁻²`) attains
both minima, the peak collision intensity is `‖𝒞_a‖_{L^∞} = (2 / π) (1 + a π²)`, and the stream
functions and local collision intensities are pairwise distinct as `a` varies. -/
theorem proposition_6_3_nonuniqueness :
    let hΩ := admissibleDomain_unitSquare
    let ψb := smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (squareMinFamily 0)
      (contDiff_squareMinFamily 0).contDiffOn
    (∀ a ∈ Icc (0 : ℝ) (π ^ 2)⁻¹,
      let ψa := smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (squareMinFamily a)
        (contDiff_squareMinFamily a).contDiffOn
      let ga := (memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
        (contDiff_squareMinFamily a).contDiffOn).toLp (td2Classical (squareMinFamily a))
      ψa ∈ AdmissibleA unitSquare ψb ∧
      HasDistTD2L1 unitSquare ψa ga ∧
      denseEnergyL1 unitSquare ga = 2 / π ∧
      relaxedEnergy unitSquare ψa = 2 / π ∧
      (∀ ψ ∈ AdmissibleB unitSquare ψb, 2 / π ≤ relaxedEnergy unitSquare ψ) ∧
      (∀ ψ ∈ AdmissibleA unitSquare ψb, ∀ g : Lp R2 1 (volume.restrict (unitSquare : Set R2)),
        HasDistTD2L1 unitSquare ψ g → 2 / π ≤ denseEnergyL1 unitSquare g) ∧
      (∀ x ∈ (unitSquare : Set R2),
        localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a)) x =
          (2 / π) * (1 + a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1)))) ∧
    (∀ a ∈ Icc (0 : ℝ) (π ^ 2)⁻¹,
      sSup {y | ∃ x ∈ (unitSquare : Set R2),
        y = localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a)) x} =
        (2 / π) * (1 + a * π ^ 2)) ∧
    (∀ a₁ ∈ Icc (0 : ℝ) (π ^ 2)⁻¹, ∀ a₂ ∈ Icc (0 : ℝ) (π ^ 2)⁻¹, a₁ ≠ a₂ →
      (∃ x ∈ (unitSquare : Set R2), squareMinFamily a₁ x ≠ squareMinFamily a₂ x) ∧
      (∃ x ∈ (unitSquare : Set R2),
        localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a₁)) x ≠
        localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a₂)) x)) := by
  intro hΩ ψb
  have hZ_cd : ContDiffOn ℝ 2 (fun _ : R2 ↦ mkR2 1 0) univ := contDiff_const.contDiffOn
  have hZ_bd : ∀ x ∈ closure (unitSquare : Set R2), ‖mkR2 1 0‖ ≤ 1 := fun _ _ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [mkR2_apply_zero, mkR2_apply_one]
  have hZ_pde : ∀ x ∈ (unitSquare : Set R2), smoothELOp (fun _ ↦ mkR2 1 0) x = 0 := fun x _ ↦ by
    have hpd0 : ∀ (k : Fin 2) (c : ℝ), partialDeriv k (fun _ : R2 ↦ c) = fun _ ↦ 0 := fun k c ↦ by
      funext y; simp [partialDeriv]
    simp only [smoothELOp, partialDeriv2, mkR2_apply_zero, mkR2_apply_one, hpd0]; simp
  have hopt := (proposition_5_8_smooth_optimality hΩ isOpen_univ (subset_univ _)
    hZ_cd hZ_bd hZ_pde smoothBC_const_e0_unitSquare_ae).2
  have hpos_comp : ∀ a ∈ Icc (0 : ℝ) (π ^ 2)⁻¹, ∀ x : R2,
      0 ≤ 1 + a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1) := fun a ha x ↦ by
    have hπ2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    have haπ : a * π ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ha.2 hπ2.le
      rwa [inv_mul_cancel₀ hπ2.ne'] at this
    have hcc : |Real.cos (π * x 0) * Real.cos (π * x 1)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hprod : |a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1)| ≤ 1 := by
      rw [show a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1) =
          (a * π ^ 2) * (Real.cos (π * x 0) * Real.cos (π * x 1)) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg ha.1 hπ2.le)]
      exact (mul_le_mul haπ hcc (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [(abs_le.mp hprod).1]
  have hnorm_td2 : ∀ a ∈ Icc (0 : ℝ) (π ^ 2)⁻¹, ∀ x : R2,
      ‖td2Classical (squareMinFamily a) x‖ =
        2 * (1 + a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1)) := fun a ha x ↦ by
    rw [td2Classical_squareMinFamily, ← sq_eq_sq₀ (norm_nonneg _) (by linarith [hpos_comp a ha x]),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
    ring
  have hE_eq : ∀ a ∈ Icc (0 : ℝ) (π ^ 2)⁻¹,
      denseEnergyL1 unitSquare
        ((memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
          (contDiff_squareMinFamily a).contDiffOn).toLp (td2Classical (squareMinFamily a))) =
      2 / π := fun a ha ↦ by
    rw [denseEnergyL1_def]
    have hi : ∫ x in (unitSquare : Set R2),
        ‖((memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
          (contDiff_squareMinFamily a).contDiffOn).toLp (td2Classical (squareMinFamily a))) x‖ =
        ∫ x in (unitSquare : Set R2),
          (2 + 2 * a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
        (contDiff_squareMinFamily a).contDiffOn).coeFn_toLp] with x hx
      rw [hx, hnorm_td2 a ha x]; ring
    rw [hi, setIntegral_unitSquare (f := fun u v ↦
        2 + 2 * a * π ^ 2 * Real.cos (π * u) * Real.cos (π * v)) (by
      change ContinuousOn (fun p : ℝ × ℝ ↦
        2 + 2 * a * π ^ 2 * Real.cos (π * p.1) * Real.cos (π * p.2)) _
      exact (continuous_const.add (((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_fst))).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_snd))))).continuousOn)]
    have hcos_int : ∫ v in (0 : ℝ)..1, Real.cos (π * v) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) Real.pi_ne_zero]
      simp [integral_cos]
    have hinner : ∀ u : ℝ,
        ∫ v in (0 : ℝ)..1, (2 + 2 * a * π ^ 2 * Real.cos (π * u) * Real.cos (π * v)) = 2 := by
      intro u
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 1 := intervalIntegrable_const
      have hi2 : IntervalIntegrable
          (fun v : ℝ ↦ 2 * a * π ^ 2 * Real.cos (π * u) * Real.cos (π * v)) volume 0 1 :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos_int]
      simp
    simp_rw [hinner, intervalIntegral.integral_const]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    simp; field_simp
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ hne ↦ ?_⟩
  · intro ψa ga
    have hga : HasDistTD2L1 unitSquare ψa ga :=
      hasDistTD2L1_smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (squareMinFamily a)
        (contDiff_squareMinFamily a).contDiffOn
    have hdiff_w : ψa - ψb ∈ w1p0Submodule volume unitSquare 1 := by
      let g : R2 → ℝ := fun x ↦ a * Real.sin (π * x 0) * Real.sin (π * x 1)
      have hg_c : ContinuousOn g (closure (unitSquare : Set R2)) :=
        ((continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))).mul
          (Real.continuous_sin.comp
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
          ).continuousOn
      have hg_fr : ∀ x ∈ frontier (unitSquare : Set R2), g x = 0 := fun x hx ↦ by
        have hcl := closure_minimal (s := (unitSquare : Set R2))
          (t := {y : R2 | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 1})
          (fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩)
          ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
            (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)) hx.1
        have hor : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
          by_contra hnot; push Not at hnot
          exact hx.2 (by
            rw [unitSquare.isOpen.interior_eq]
            exact ⟨⟨lt_of_le_of_ne hcl.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hcl.1.2 hnot.2.1⟩,
              ⟨lt_of_le_of_ne hcl.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hcl.2.2 hnot.2.2.2⟩⟩)
        rcases hor with h | h | h | h <;> simp [g, h]
      have hval : W1p.value (ψa - ψb) =ᵐ[volume.restrict (unitSquare : Set R2)] g := by
        filter_upwards [W1p.value_sub_ae ψa ψb,
          value_smoothToW1p_ae hΩ.isBounded isOpen_univ (subset_univ _) (squareMinFamily a)
            (contDiff_squareMinFamily a).contDiffOn,
          value_smoothToW1p_ae hΩ.isBounded isOpen_univ (subset_univ _) (squareMinFamily 0)
            (contDiff_squareMinFamily 0).contDiffOn] with x hsub ha0 h00
        rw [hsub, Pi.sub_apply, ha0, h00]; simp [squareMinFamily, g]
      exact W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ.isBounded hg_c hg_fr hval
    have hψaA : ψa ∈ AdmissibleA unitSquare ψb := mem_admissibleA_iff.mpr ⟨⟨ga, hga⟩, hdiff_w⟩
    have hcs : vectorMeasurePairing unitSquare (fun _ ↦ mkR2 1 0) (td2Measure unitSquare ψa) =
        ((td2Measure unitSquare ψa).variation Set.univ).toReal := by
      rw [td2Measure_eq (hasDistTD2Measure_of_hasDistTD2L1 hga),
        vectorMeasurePairing_l1ToVectorMeasure hga continuousOn_const (fun _ _ ↦ by
          rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [mkR2_apply_zero, mkR2_apply_one])]
      have hvar_eq : ((l1ToVectorMeasure unitSquare ga).variation Set.univ).toReal =
          ∫ x in (unitSquare : Set R2), ‖ga x‖ := by
        have := relaxedEnergy_eq_denseEnergyL1 hga
        rw [relaxedEnergy_def, denseEnergyL1_def,
          td2Measure_eq (hasDistTD2Measure_of_hasDistTD2L1 hga)] at this
        exact mul_left_cancel₀ (by positivity : (1 / π : ℝ) ≠ 0) this
      rw [hvar_eq]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
        (contDiff_squareMinFamily a).contDiffOn).coeFn_toLp] with x hx
      rw [hx, hnorm_td2 a ha x, td2Classical_squareMinFamily,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [mkR2_apply_zero, mkR2_apply_one, star_trivial]; ring
    have hmin := hopt ψb ψa (admissibleA_subset_admissibleB hψaA) hcs
    refine ⟨hψaA, hga, hE_eq a ha, (relaxedEnergy_eq_denseEnergyL1 hga).trans (hE_eq a ha),
      fun ψ hψ ↦ by
        rw [← hE_eq a ha, ← relaxedEnergy_eq_denseEnergyL1 hga]; exact hmin.1 ψ hψ,
      fun ψ hψ g hg ↦ by
        rw [← hE_eq a ha]; exact hmin.2 ga hga ψ hψ g hg,
      fun x _ ↦ by
        rw [localCollisionIntensity_perpGrad_eq
          ((contDiff_squareMinFamily a).contDiffAt.of_le (by norm_num)),
          hnorm_td2 a ha x]; ring⟩
  · -- `sSup` equals `(2 / π) * (1 + a π²)`
    have hπ2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    have hloc : ∀ x, localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a)) x =
        (2 / π) * (1 + a * π ^ 2 * Real.cos (π * x 0) * Real.cos (π * x 1)) := fun x ↦ by
      rw [localCollisionIntensity_perpGrad_eq
        ((contDiff_squareMinFamily a).contDiffAt.of_le (by norm_num)),
        hnorm_td2 a ha x]; ring
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, mkR2 (1 / 2) (1 / 2), by
        rw [mem_unitSquare_iff]; simp only [mkR2_apply_zero, mkR2_apply_one, mem_Ioo]; norm_num,
        rfl⟩ ?_
      rintro _ ⟨x, _, rfl⟩
      rw [hloc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcc : Real.cos (π * x 0) * Real.cos (π * x 1) ≤ 1 :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      nlinarith [mul_nonneg ha.1 hπ2.le]
    · have hbdd : BddAbove {y | ∃ x ∈ (unitSquare : Set R2),
          y = localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a)) x} :=
        ⟨(2 / π) * (1 + a * π ^ 2), by
          rintro _ ⟨x, _, rfl⟩; rw [hloc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcc : Real.cos (π * x 0) * Real.cos (π * x 1) ≤ 1 :=
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
          nlinarith [mul_nonneg ha.1 hπ2.le]⟩
      have htend : Tendsto (fun n : ℕ ↦
          localCollisionIntensity (fun _ ↦ 1) (perpGradFn (squareMinFamily a))
            (mkR2 (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))))
          atTop (𝓝 ((2 / π) * (1 + a * π ^ 2))) := by
        simp_rw [hloc, mkR2_apply_zero, mkR2_apply_one]
        have h0 : Tendsto (fun n : ℕ ↦ π * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
            (tendsto_add_atTop_nat 2) |>.const_mul π
        have hc := (Real.continuous_cos.tendsto 0).comp h0
        simpa using (tendsto_const_nhds.mul
          (tendsto_const_nhds.add ((tendsto_const_nhds.mul hc).mul hc)))
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦
        le_csSup hbdd ⟨mkR2 (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)), by
          simp only [mem_unitSquare_iff, mkR2_apply_zero, mkR2_apply_one, mem_Ioo]
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          exact ⟨⟨by positivity, (div_lt_one hpos).mpr (by linarith)⟩,
            ⟨by positivity, (div_lt_one hpos).mpr (by linarith)⟩⟩, rfl⟩)
  · refine ⟨⟨mkR2 (1 / 2) (1 / 2), by
        rw [mem_unitSquare_iff]; simp only [mkR2_apply_zero, mkR2_apply_one, mem_Ioo]; norm_num,
        ?_⟩,
      ⟨mkR2 (1 / 4) (1 / 4), by
        rw [mem_unitSquare_iff]; simp only [mkR2_apply_zero, mkR2_apply_one, mem_Ioo]; norm_num,
        ?_⟩⟩
    · simp only [squareMinFamily, mkR2_apply_zero, mkR2_apply_one]
      have hs : Real.sin (π * (1 / 2)) = 1 := by
        rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
      rw [hs]; intro heq; apply hne; linarith
    · rw [localCollisionIntensity_perpGrad_eq
          ((contDiff_squareMinFamily a₁).contDiffAt.of_le (by norm_num)),
        localCollisionIntensity_perpGrad_eq
          ((contDiff_squareMinFamily a₂).contDiffAt.of_le (by norm_num)),
        hnorm_td2 a₁ ha₁, hnorm_td2 a₂ ha₂]
      simp only [mkR2_apply_zero, mkR2_apply_one]
      have hc : Real.cos (π * (1 / 4)) = √2 / 2 := by
        rw [show π * (1 / 4) = π / 4 by ring, Real.cos_pi_div_four]
      rw [hc]
      intro heq
      apply hne
      have hπ : 0 < π := Real.pi_pos
      have h2 : (√2 / 2) * (√2 / 2) = (1 / 2 : ℝ) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := mul_left_cancel₀ (by positivity : (1 / π : ℝ) ≠ 0) heq
      rw [mul_assoc (a₁ * π ^ 2), mul_assoc (a₂ * π ^ 2), h2] at h1
      have : (a₁ - a₂) * π ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sq_pos_of_pos hπ).ne')

/-! ### 4. Section 6.4: The Saddle Flow on an Open Disk -/

/-- The open disk `B(0, R) ⊂ ℝ²`. -/
def openDisk (R : ℝ) : Opens R2 := ⟨Metric.ball (0 : R2) R, Metric.isOpen_ball⟩

theorem mem_openDisk_iff {R : ℝ} {x : R2} :
    x ∈ (openDisk R : Set R2) ↔ ‖x‖ < R := by simp [openDisk]

/-- `openDisk R` (`R > 0`) satisfies Standing Assumption 2 (`AdmissibleDomain`). -/
theorem admissibleDomain_openDisk {R : ℝ} (hR : 0 < R) : AdmissibleDomain (openDisk R) := by
  have hne : (openDisk R : Set R2).Nonempty := ⟨0, Metric.mem_ball_self hR⟩
  have : ContractibleSpace (openDisk R : Set R2) :=
    (convex_ball (0 : R2) R).contractibleSpace hne
  exact ⟨hne, isBoundedLipschitzDomain_ball (by decide : 0 < 2) 0 hR,
    (convex_ball (0 : R2) R).isConnected hne, inferInstance⟩

/-- The disk saddle competitor family `ψ_t(x, y) = κ xy + t xy (R² - x² - y²)`. -/
@[expose]
def diskSaddleCompetitor (κ R t : ℝ) (x : R2) : ℝ :=
  κ * x 0 * x 1 + t * x 0 * x 1 * (R ^ 2 - x 0 ^ 2 - x 1 ^ 2)

theorem contDiff_diskSaddleCompetitor (κ R t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (diskSaddleCompetitor κ R t) := by
  have hc : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((contDiff_const.mul (hc 0)).mul (hc 1)).add
    ((((contDiff_const.mul (hc 0)).mul (hc 1))).mul
      ((contDiff_const.sub ((hc 0).pow 2)).sub ((hc 1).pow 2)))

theorem td2Classical_diskSaddleCompetitor (κ R t : ℝ) (x : R2) :
    td2Classical (diskSaddleCompetitor κ R t) x =
      mkR2 (2 * κ + 2 * t * (R ^ 2 - 3 * x 0 ^ 2 - 3 * x 1 ^ 2)) 0 := by
  have hp0 : ∀ y : R2, partialDeriv 0 (diskSaddleCompetitor κ R t) y =
      κ * y 1 + t * y 1 * (R ^ 2 - 3 * y 0 ^ 2 - y 1 ^ 2) := fun y ↦ by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hfd : HasFDerivAt (diskSaddleCompetitor κ R t) _ y :=
      ((h0.const_mul κ).mul h1).add ((((h0.const_mul t).mul h1).mul
        (((hasFDerivAt_const (R ^ 2) y).sub (h0.pow 2)).sub (h1.pow 2))))
    change fderiv ℝ (diskSaddleCompetitor κ R t) y (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp; ring
  have hp1 : ∀ y : R2, partialDeriv 1 (diskSaddleCompetitor κ R t) y =
      κ * y 0 + t * y 0 * (R ^ 2 - y 0 ^ 2 - 3 * y 1 ^ 2) := fun y ↦ by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hfd : HasFDerivAt (diskSaddleCompetitor κ R t) _ y :=
      ((h0.const_mul κ).mul h1).add ((((h0.const_mul t).mul h1).mul
        (((hasFDerivAt_const (R ^ 2) y).sub (h0.pow 2)).sub (h1.pow 2))))
    change fderiv ℝ (diskSaddleCompetitor κ R t) y (EuclideanSpace.single 1 1) = _
    rw [hfd.fderiv]; simp; ring
  have h01 : partialDeriv2 0 1 (diskSaddleCompetitor κ R t) x =
      κ + t * (R ^ 2 - 3 * x 0 ^ 2 - 3 * x 1 ^ 2) := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hfd0 := (h0.const_mul κ).add ((h0.const_mul t).mul
      (((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) x).sub (h0.pow 2)).sub ((h1.pow 2).const_mul 3)))
    have hfd := hfd0.congr_of_eventuallyEq (Eventually.of_forall hp1)
    change fderiv ℝ (partialDeriv 1 (diskSaddleCompetitor κ R t)) x
      (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp; ring
  have h00 : partialDeriv2 0 0 (diskSaddleCompetitor κ R t) x = -6 * t * x 0 * x 1 := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hfd0 := (h1.const_mul κ).add ((h1.const_mul t).mul
      (((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) x).sub ((h0.pow 2).const_mul 3)).sub (h1.pow 2)))
    have hfd := hfd0.congr_of_eventuallyEq (Eventually.of_forall hp0)
    change fderiv ℝ (partialDeriv 0 (diskSaddleCompetitor κ R t)) x
      (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp; ring
  have h11 : partialDeriv2 1 1 (diskSaddleCompetitor κ R t) x = -6 * t * x 0 * x 1 := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
    have hfd0 := (h0.const_mul κ).add ((h0.const_mul t).mul
      (((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) x).sub (h0.pow 2)).sub ((h1.pow 2).const_mul 3)))
    have hfd := hfd0.congr_of_eventuallyEq (Eventually.of_forall hp1)
    change fderiv ℝ (partialDeriv 1 (diskSaddleCompetitor κ R t)) x
      (EuclideanSpace.single 1 1) = _
    rw [hfd.fderiv]; simp; ring
  ext i; fin_cases i
  · simp [td2Classical, h01, mkR2_apply_zero]; ring
  · simp [td2Classical, h00, h11, mkR2_apply_one]

/-- Polar integral helper on `openDisk R` for radial functions `f (‖x‖²)`. -/
private lemma setIntegral_openDisk_radial {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ x in (openDisk R : Set R2), f (x 0 ^ 2 + x 1 ^ 2) =
      π * ∫ u in (0 : ℝ)..(R ^ 2), f u := by
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (euclid2ToProd.toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph).toMeasurableEquiv
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp ℝ ℝ).comp
      (show MeasurePreserving euclid2ToProd volume volume from euclid2ToProd.measurePreserving)
  have hpre : e ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} = (openDisk R : Set R2) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_openDisk_iff, e, euclid2ToProd]
    rw [← sq_lt_sq₀ (norm_nonneg x) hR.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hrew : ∫ x in (openDisk R : Set R2), f (x 0 ^ 2 + x 1 ^ 2) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
        f (p.1 ^ 2 + p.2 ^ 2) ∂(volume.prod volume) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]; rfl
  rw [hrew]
  have hpol := integral_comp_polarCoord_symm
    (f := ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}).indicator fun p ↦ f (p.1 ^ 2 + p.2 ^ 2))
  have hmeas_disk : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  rw [← Measure.volume_eq_prod, ← integral_indicator hmeas_disk]
  rw [← hpol]
  have hsimp : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2}).indicator (fun q ↦ f (q.1 ^ 2 + q.2 ^ 2))
        (polarCoord.symm p) =
      (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator (fun p ↦ p.1 * f (p.1 ^ 2)) p := fun p hp ↦ by
    have hpos : 0 < p.1 := hp.1
    have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp [polarCoord_symm_apply]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    by_cases hr : p.1 < R
    · have hm1 : polarCoord.symm p ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} := by
        change _ < R ^ 2; rw [hsq]; nlinarith
      have hm2 : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := ⟨⟨hpos, hr⟩, hp.2⟩
      rw [indicator_of_mem hm1, indicator_of_mem hm2, hsq, smul_eq_mul]
    · have hm1 : polarCoord.symm p ∉ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} := by
        change ¬ _ < R ^ 2; rw [hsq]; nlinarith
      have hm2 : p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := fun h ↦ hr h.1.2
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2, smul_zero]
  have hsub_t : Ioo (0 : ℝ) R ×ˢ Ioo (-π) π ⊆ polarCoord.target :=
    fun p hp ↦ ⟨hp.1.1, hp.2⟩
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hsimp,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_self_of_subset_right hsub_t, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint : Integrable (fun p : ℝ × ℝ ↦ p.1 * f (p.1 ^ 2))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact ((continuous_fst.mul (hf.comp (continuous_fst.pow 2))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_prod _ hint]
  simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_neg_eq_add, smul_eq_mul, integral_const_mul]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ π + π)]
  have hsub : ∫ r in Ioo (0 : ℝ) R, r * f (r ^ 2) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(R ^ 2), f u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r) (g := fun u : ℝ ↦ f u)
      (a := 0) (b := R) (fun r _ ↦ by simpa using hasDerivAt_pow 2 r)
      (continuous_const.mul continuous_id).continuousOn hf
    simp only [zero_pow two_ne_zero] at hcomp
    have h2 : ∫ r in (0 : ℝ)..R, ((fun u ↦ f u) ∘ fun r ↦ r ^ 2) r * (2 * r) =
        2 * ∫ r in (0 : ℝ)..R, r * f (r ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by dsimp only [Function.comp_apply]; ring
    linarith [hcomp, h2]
  rw [hsub]; ring

/-- **Section 6.4 (Disk saddle competitor)**: on `Ω = ball 0 R` (`R > 0`) with `κ > 0` and lifting
`ψ_b = κ xy`, the explicit competitor `ψ_{t_c}` with `t_c = 3 κ / (4 R²)` satisfies:
* `J[ψ_0] = 2 κ R²` and `‖𝒞_0‖_{L^∞} = 2 κ / π`;
* `𝒞_{t_c}(x) = (κ / (2π)) |7 - 9 ‖x‖² / R²|`, `J[ψ_{t_c}] = (53 / 36) κ R² = (53 / 72) J[ψ_0]`,
  and `‖𝒞_{t_c}‖_{L^∞} = 7 κ / (2π)`;
* `P₀ ψ_t = 0` for all `t ∈ ℝ`;
* `min_ℬ 𝒥 = inf_𝒜 J ≤ (53 / 36) κ R²`, so `ψ_0` is NOT a minimizer in `𝒜` or `ℬ`. -/
theorem section_6_4_disk_saddle_competitor {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    let hΩ := admissibleDomain_openDisk hR
    let ψb := smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R 0)
      (contDiff_diskSaddleCompetitor κ R 0).contDiffOn
    let g0 := (memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
      (contDiff_diskSaddleCompetitor κ R 0).contDiffOn).toLp
      (td2Classical (diskSaddleCompetitor κ R 0))
    let tc := 3 * κ / (4 * R ^ 2)
    let ψtc := smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R tc)
      (contDiff_diskSaddleCompetitor κ R tc).contDiffOn
    let gtc := (memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
      (contDiff_diskSaddleCompetitor κ R tc).contDiffOn).toLp
      (td2Classical (diskSaddleCompetitor κ R tc))
    ψtc ∈ AdmissibleA (openDisk R) ψb ∧
    denseEnergyL1 (openDisk R) g0 = 2 * κ * R ^ 2 ∧
    denseEnergyL1 (openDisk R) gtc = (53 / 36) * κ * R ^ 2 ∧
    denseEnergyL1 (openDisk R) gtc = (53 / 72) * denseEnergyL1 (openDisk R) g0 ∧
    (∀ x : R2,
      localCollisionIntensity (fun _ ↦ 1) (perpGradFn (diskSaddleCompetitor κ R tc)) x =
        (κ / (2 * π)) * |7 - 9 * (x 0 ^ 2 + x 1 ^ 2) / R ^ 2|) ∧
    (∀ t : ℝ, kernelProj (openDisk R)
      (smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R t)
        (contDiff_diskSaddleCompetitor κ R t).contDiffOn) = 0) ∧
    (∃ ψ_star ∈ AdmissibleB (openDisk R) ψb,
      (∀ ψ ∈ AdmissibleB (openDisk R) ψb,
        relaxedEnergy (openDisk R) ψ_star ≤ relaxedEnergy (openDisk R) ψ) ∧
      relaxedEnergy (openDisk R) ψ_star ≤ (53 / 36) * κ * R ^ 2 ∧
      relaxedEnergy (openDisk R) ψ_star < relaxedEnergy (openDisk R) ψb) := by
  intro hΩ ψb g0 tc ψtc gtc
  have hnorm0 : ∀ x : R2, ‖td2Classical (diskSaddleCompetitor κ R 0) x‖ = 2 * κ := fun x ↦ by
    rw [td2Classical_diskSaddleCompetitor]
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [mkR2_apply_zero, mkR2_apply_one, abs_of_pos hκ]
  have hnorm_tc : ∀ x : R2,
      ‖td2Classical (diskSaddleCompetitor κ R tc) x‖ =
        (κ / 2) * |7 - 9 * (x 0 ^ 2 + x 1 ^ 2) / R ^ 2| := fun x ↦ by
    rw [td2Classical_diskSaddleCompetitor]
    have heq : 2 * κ + 2 * tc * (R ^ 2 - 3 * x 0 ^ 2 - 3 * x 1 ^ 2) =
        (κ / 2) * (7 - 9 * (x 0 ^ 2 + x 1 ^ 2) / R ^ 2) := by
      dsimp only [tc]; field_simp; ring
    rw [heq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
    rw [zero_pow two_ne_zero, add_zero, mul_pow, mul_pow, sq_abs]
  have hE0 : denseEnergyL1 (openDisk R) g0 = 2 * κ * R ^ 2 := by
    rw [denseEnergyL1_def]
    have h1 : ∫ x in (openDisk R : Set R2), ‖g0 x‖ =
        ∫ x in (openDisk R : Set R2), (2 * κ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
        (contDiff_diskSaddleCompetitor κ R 0).contDiffOn).coeFn_toLp] with x hx
      rw [hx, hnorm0]
    rw [h1, setIntegral_openDisk_radial hR (f := fun _ ↦ 2 * κ) continuous_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hEtc : denseEnergyL1 (openDisk R) gtc = (53 / 36) * κ * R ^ 2 := by
    rw [denseEnergyL1_def]
    have h1 : ∫ x in (openDisk R : Set R2), ‖gtc x‖ =
        ∫ x in (openDisk R : Set R2),
          (κ / 2) * |7 - 9 * (x 0 ^ 2 + x 1 ^ 2) / R ^ 2| := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_td2Classical_of_contDiffOn hΩ.isBounded isOpen_univ (subset_univ _)
        (contDiff_diskSaddleCompetitor κ R tc).contDiffOn).coeFn_toLp] with x hx
      rw [hx, hnorm_tc]
    rw [h1, setIntegral_openDisk_radial hR (f := fun u ↦ (κ / 2) * |7 - 9 * u / R ^ 2|)
      (continuous_const.mul (continuous_abs.comp
        (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))))]
    rw [intervalIntegral.integral_const_mul]
    have hsplit_u : ∫ u in (0 : ℝ)..(R ^ 2), |7 - 9 * u / R ^ 2| =
        (∫ u in (0 : ℝ)..(7 * R ^ 2 / 9), (7 - 9 * u / R ^ 2)) +
        ∫ u in (7 * R ^ 2 / 9)..(R ^ 2), (9 * u / R ^ 2 - 7) := by
      have hc : Continuous (fun u : ℝ ↦ |7 - 9 * u / R ^ 2|) :=
        continuous_abs.comp
          (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (7 * R ^ 2 / 9)) (hc.intervalIntegrable (7 * R ^ 2 / 9) (R ^ 2))]
      congr 1
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (by positivity)] at hu
        exact abs_of_nonneg (by
          have : 9 * u / R ^ 2 ≤ 7 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith [hu.2])
          linarith)
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (by nlinarith [sq_pos_of_pos hR])] at hu
        rw [abs_of_nonpos (by
          have : 7 ≤ 9 * u / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by linarith [hu.1])
          linarith)]; ring
    have hi1 : ∫ u in (0 : ℝ)..(7 * R ^ 2 / 9), (7 - 9 * u / R ^ 2) = 49 * R ^ 2 / 18 := by
      have ha1 : IntervalIntegrable (fun _ : ℝ ↦ (7 : ℝ)) volume 0 (7 * R ^ 2 / 9) :=
        intervalIntegrable_const
      have ha2 : IntervalIntegrable (fun u : ℝ ↦ 9 * u / R ^ 2) volume 0 (7 * R ^ 2 / 9) :=
        ((continuous_const.mul continuous_id).div_const (R ^ 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub ha1 ha2, intervalIntegral.integral_const,
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
      field_simp; ring
    have hi2 : ∫ u in (7 * R ^ 2 / 9)..(R ^ 2), (9 * u / R ^ 2 - 7) = 4 * R ^ 2 / 18 := by
      have hb1 : IntervalIntegrable (fun u : ℝ ↦ 9 * u / R ^ 2) volume (7 * R ^ 2 / 9) (R ^ 2) :=
        ((continuous_const.mul continuous_id).div_const (R ^ 2)).intervalIntegrable _ _
      have hb2 : IntervalIntegrable (fun _ : ℝ ↦ (7 : ℝ)) volume (7 * R ^ 2 / 9) (R ^ 2) :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub hb1 hb2, intervalIntegral.integral_div,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      field_simp; ring
    rw [hsplit_u, hi1, hi2]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have htcA : ψtc ∈ AdmissibleA (openDisk R) ψb := by
    refine mem_admissibleA_iff.mpr
      ⟨⟨gtc, hasDistTD2L1_smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _)
        (diskSaddleCompetitor κ R tc) (contDiff_diskSaddleCompetitor κ R tc).contDiffOn⟩, ?_⟩
    let g : R2 → ℝ := fun x ↦ tc * x 0 * x 1 * (R ^ 2 - x 0 ^ 2 - x 1 ^ 2)
    have hg_c : ContinuousOn g (closure (openDisk R : Set R2)) :=
      ((((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mul
        ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2))).continuousOn
    have hg_fr : ∀ x ∈ frontier (openDisk R : Set R2), g x = 0 := fun x hx ↦ by
      have hsp : ‖x‖ = R := by
        have hle : ‖x‖ ≤ R := by
          have := closure_ball_subset_closedBall (x := (0 : R2)) (ε := R) hx.1
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        have hge : R ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          exact hx.2 (by rw [(openDisk R).isOpen.interior_eq]; exact mem_openDisk_iff.mpr hlt)
        exact le_antisymm hle hge
      have hsq : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 := by
        have := EuclideanSpace.norm_sq_eq x
        rw [Fin.sum_univ_two, hsp] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      dsimp only [g]; rw [show R ^ 2 - x 0 ^ 2 - x 1 ^ 2 = 0 by linarith]; ring
    have hval : W1p.value (ψtc - ψb) =ᵐ[volume.restrict (openDisk R : Set R2)] g := by
      filter_upwards [W1p.value_sub_ae ψtc ψb,
        value_smoothToW1p_ae hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R tc)
          (contDiff_diskSaddleCompetitor κ R tc).contDiffOn,
        value_smoothToW1p_ae hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R 0)
          (contDiff_diskSaddleCompetitor κ R 0).contDiffOn] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]; simp [diskSaddleCompetitor, g]
    exact W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ.isBounded hg_c hg_fr hval
  have hproj0 : ∀ t : ℝ, kernelProj (openDisk R)
      (smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R t)
        (contDiff_diskSaddleCompetitor κ R t).contDiffOn) = 0 := by
    intro t
    let ψt := smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _) (diskSaddleCompetitor κ R t)
      (contDiff_diskSaddleCompetitor κ R t).contDiffOn
    have hval := kernelProj_apply_disk hR (rfl : (openDisk R : Set R2) = Metric.ball 0 R) ψt
    have hint0 : ∫ y in (openDisk R : Set R2), W1p.value ψt y * diskKernelGen 0 R y = 0 := by
      have hcongr : ∫ y in (openDisk R : Set R2), W1p.value ψt y * diskKernelGen 0 R y =
          ∫ y in (openDisk R : Set R2), diskSaddleCompetitor κ R t y * diskKernelGen 0 R y :=
        integral_congr_ae ((value_smoothToW1p_ae hΩ.isBounded isOpen_univ (subset_univ _)
          (diskSaddleCompetitor κ R t) (contDiff_diskSaddleCompetitor κ R t).contDiffOn).mono
          fun y hy ↦ by dsimp only; rw [hy])
      rw [hcongr]
      -- Oddness under reflection `y ↦ (-y₀, y₁)` preserving `ball 0 R`!
      let refl : R2 ≃ₗᵢ[ℝ] R2 :=
        { toFun := fun y ↦ mkR2 (-y 0) (y 1)
          invFun := fun y ↦ mkR2 (-y 0) (y 1)
          left_inv := fun y ↦ by ext i; fin_cases i <;> simp
          right_inv := fun y ↦ by ext i; fin_cases i <;> simp
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp
          norm_map' := fun y ↦ by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp }
      have hmp := refl.measurePreserving
      have hpre : refl ⁻¹' (openDisk R : Set R2) = (openDisk R : Set R2) := by
        ext y
        change refl y ∈ (openDisk R : Set R2) ↔ y ∈ (openDisk R : Set R2)
        rw [mem_openDisk_iff, mem_openDisk_iff, refl.norm_map]
      have hneg : ∫ y in (openDisk R : Set R2),
          diskSaddleCompetitor κ R t y * diskKernelGen 0 R y =
          -∫ y in (openDisk R : Set R2),
            diskSaddleCompetitor κ R t y * diskKernelGen 0 R y := by
        have hch : ∫ y in (openDisk R : Set R2),
            diskSaddleCompetitor κ R t y * diskKernelGen 0 R y =
            ∫ y in (openDisk R : Set R2),
              diskSaddleCompetitor κ R t (refl y) * diskKernelGen 0 R (refl y) := by
          rw [← hmp.setIntegral_preimage_emb refl.toHomeomorph.measurableEmbedding, hpre]
        conv_lhs => rw [hch]
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [diskSaddleCompetitor, diskKernelGen, refl, LinearIsometryEquiv.coe_mk,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkR2_apply_zero, mkR2_apply_one,
          PiLp.zero_apply, sub_zero, neg_sq]
        ring
      linarith
    have hgrad_zero :
        W1p.value (kernelProj (openDisk R) ψt) =ᵐ[volume.restrict (openDisk R : Set R2)] 0 := by
      filter_upwards [hval] with y hy
      rw [hy, hint0, zero_div, zero_mul]; rfl
    have hval_zero : W1p.value (kernelProj (openDisk R) ψt) = 0 := by
      apply Lp.ext
      filter_upwards [hgrad_zero, Lp.coeFn_zero ℝ 1 (volume.restrict (openDisk R : Set R2))]
        with y hy hz
      rw [hy, hz]
    have hgrad_z : W1p.gradient (kernelProj (openDisk R) ψt) = 0 := by
      apply Lp.ext
      have h0_ae : W1p.value (kernelProj (openDisk R) ψt) =ᵐ[volume.restrict (openDisk R : Set R2)]
          (0 : R2 → ℝ) := by
        rw [hval_zero]; exact Lp.coeFn_zero ℝ 1 (volume.restrict (openDisk R : Set R2))
      exact Filter.EventuallyEq.trans (W1p.gradient_ae_eq_zero_of_value_ae_eq_zero le_rfl h0_ae)
        (Lp.coeFn_zero R2 1 (volume.restrict (openDisk R : Set R2))).symm
    exact W1p.ext (hval_zero.trans W1p.value_zero.symm) (hgrad_z.trans W1p.gradient_zero.symm)
  have hψb_fel : FiniteEnergyLifting (openDisk R) ψb :=
    finiteEnergyLifting_iff.mpr
      ⟨g0, hasDistTD2L1_smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _)
        (diskSaddleCompetitor κ R 0) (contDiff_diskSaddleCompetitor κ R 0).contDiffOn⟩
  obtain ⟨ψ_star, hψs_mem, hψs_min, _⟩ := (theorem_5_6_relaxation_identity hΩ hψb_fel).2
  have hg0 : HasDistTD2L1 (openDisk R) ψb g0 :=
    hasDistTD2L1_smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _)
      (diskSaddleCompetitor κ R 0) (contDiff_diskSaddleCompetitor κ R 0).contDiffOn
  have hgtc : HasDistTD2L1 (openDisk R) ψtc gtc :=
    hasDistTD2L1_smoothToW1p hΩ.isBounded isOpen_univ (subset_univ _)
      (diskSaddleCompetitor κ R tc) (contDiff_diskSaddleCompetitor κ R tc).contDiffOn
  have hle_tc : relaxedEnergy (openDisk R) ψ_star ≤ (53 / 36) * κ * R ^ 2 := by
    calc relaxedEnergy (openDisk R) ψ_star
        ≤ relaxedEnergy (openDisk R) ψtc := hψs_min ψtc (admissibleA_subset_admissibleB htcA)
      _ = denseEnergyL1 (openDisk R) gtc := relaxedEnergy_eq_denseEnergyL1 hgtc
      _ = (53 / 36) * κ * R ^ 2 := hEtc
  refine ⟨htcA, hE0, hEtc, by rw [hEtc, hE0]; ring, fun x ↦ ?_, hproj0,
    ψ_star, hψs_mem, hψs_min, hle_tc, ?_⟩
  · rw [localCollisionIntensity_perpGrad_eq
        ((contDiff_diskSaddleCompetitor κ R tc).contDiffAt.of_le (by norm_num)),
      hnorm_tc]; ring
  · rw [relaxedEnergy_eq_denseEnergyL1 hg0, hE0]
    nlinarith [sq_pos_of_pos hR]

end Papers.arxiv_2611_07837
