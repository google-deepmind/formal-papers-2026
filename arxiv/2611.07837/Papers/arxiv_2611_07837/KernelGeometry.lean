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

public import Papers.arxiv_2611_07837.StreamFunctionSetup

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Section 4.4: Geometry of the Zero-Trace Kernel of `TD²`

Formalizes Lemma 4.1 (`lem:dense_distributional_kernel`) and Proposition 4.2
(`prop:dense_kernel_geometry`) of `arXiv:2611.07837v2`:

* `quadKernelPoly α β γ δ`: the 4-parameter family `(α / 2) (x² + y²) + β x + γ y + δ`.
* `zeroTraceKernel Ω`: `𝒦₀ = {q ∈ W^{1,1}_0(Ω) : TD² q = 0}`.
* `diskKernelGen x₀ R`: `q₀(x, y) = ((x - x₀)² + (y - y₀)² - R²) / 2`.
* `lemma_4_1_distributional_kernel`: if `Ω ⊂ ℝ²` is open and connected and `u ∈ L¹_loc(Ω)`
  satisfies `TD² u = 0` in distributions, then `u =ᵐ quadKernelPoly α β γ δ` on `Ω`.
* `frontier_eq_zero_of_mem_w1p0_continuous`: on a bounded Lipschitz domain, any `q ∈ W^{1,1}_0(Ω)`
  agreeing a.e. with a `C¹` function `p` on `ℝ²` vanishes everywhere on `frontier Ω`.
* `proposition_4_2_kernel_geometry`: for a bounded connected Lipschitz domain `Ω`, `𝒦₀ = {0}`
  unless `Ω = ball x₀ R` (`R > 0`), in which case `𝒦₀ = span {q₀}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal Pointwise Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Quadratic Kernel Polynomials and Zero-Trace Kernel `𝒦₀` -/

/-- The 4-parameter quadratic kernel polynomial
`(α / 2) (x₁² + x₂²) + β x₁ + γ x₂ + δ` of `TD²`. -/
@[expose]
def quadKernelPoly (α β γ δ : ℝ) (x : R2) : ℝ :=
  (α / 2) * (x 0 ^ 2 + x 1 ^ 2) + β * x 0 + γ * x 1 + δ

/-- The disk zero-trace kernel generator
`q₀(x) = ((x₁ - x₀₁)² + (x₂ - x₀₂)² - R²) / 2`. -/
@[expose]
def diskKernelGen (x₀ : R2) (R : ℝ) (x : R2) : ℝ :=
  ((x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 - R ^ 2) / 2

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : R2 ↦ x i) := by
  have h : (fun x : R2 ↦ x i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) := funext fun _ ↦ rfl
  rw [h]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_quadKernelPoly (α β γ δ : ℝ) :
    ContDiff ℝ ∞ (quadKernelPoly α β γ δ) := by
  unfold quadKernelPoly
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  fun_prop

theorem contDiff_diskKernelGen (x₀ : R2) (R : ℝ) :
    ContDiff ℝ ∞ (diskKernelGen x₀ R) := by
  have heq : diskKernelGen x₀ R =
      quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1)) ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) := by
    funext x; unfold diskKernelGen quadKernelPoly; ring
  rw [heq]
  exact contDiff_quadKernelPoly _ _ _ _

theorem hasFDerivAt_quadKernelPoly (α β γ δ : ℝ) (x : R2) :
    HasFDerivAt (quadKernelPoly α β γ δ)
      (innerSL ℝ (mkR2 (α * x 0 + β) (α * x 1 + γ))) x := by
  let p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : HasFDerivAt (fun y : R2 ↦ y 0) p0 x := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : R2 ↦ y 1) p1 x := p1.hasFDerivAt
  have hsum := (((((h0.pow 2).add (h1.pow 2)).const_mul (α / 2)).add
    (h0.const_mul β)).add (h1.const_mul γ)).add_const δ
  have hlin : (α / 2) • ((2 • x 0 ^ (2 - 1)) • p0 + (2 • x 1 ^ (2 - 1)) • p1) +
        β • p0 + γ • p1 =
      innerSL ℝ (mkR2 (α * x 0 + β) (α * x 1 + γ)) := by
    ext v
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, p0, p1]
    ring
  rw [← hlin]
  convert hsum using 1
  funext y; dsimp only [Pi.add_apply]; unfold quadKernelPoly; ring

theorem partialDeriv_quadKernelPoly (α β γ δ : ℝ) (x : R2) (i : Fin 2) :
    partialDeriv i (quadKernelPoly α β γ δ) x =
      if i = 0 then α * x 0 + β else α * x 1 + γ := by
  unfold partialDeriv
  rw [(hasFDerivAt_quadKernelPoly α β γ δ x).fderiv]
  fin_cases i <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem partialDeriv2_quadKernelPoly (α β γ δ : ℝ) (x : R2) (i j : Fin 2) :
    partialDeriv2 i j (quadKernelPoly α β γ δ) x = if i = j then α else 0 := by
  let p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hf : partialDeriv j (quadKernelPoly α β γ δ) =
      fun y ↦ if j = 0 then α * y 0 + β else α * y 1 + γ :=
    funext fun y ↦ partialDeriv_quadKernelPoly α β γ δ y j
  unfold partialDeriv2
  rw [hf]
  fin_cases j <;> fin_cases i
  · have h := (p0.hasFDerivAt.const_mul α).add_const β (x := x)
    have hfn : (fun y : R2 ↦ if ((fun i ↦ i) ⟨0, by decide⟩ : Fin 2) = 0
        then α * y 0 + β else α * y 1 + γ) = fun y ↦ α * p0 y + β := by
      funext y; simp [p0]
    rw [hfn, h.fderiv]; simp [p0]
  · have h := (p0.hasFDerivAt.const_mul α).add_const β (x := x)
    have hfn : (fun y : R2 ↦ if ((fun i ↦ i) ⟨0, by decide⟩ : Fin 2) = 0
        then α * y 0 + β else α * y 1 + γ) = fun y ↦ α * p0 y + β := by
      funext y; simp [p0]
    rw [hfn, h.fderiv]; simp [p0]
  · have h := (p1.hasFDerivAt.const_mul α).add_const γ (x := x)
    have hfn : (fun y : R2 ↦ if ((fun i ↦ i) ⟨1, by decide⟩ : Fin 2) = 0
        then α * y 0 + β else α * y 1 + γ) = fun y ↦ α * p1 y + γ := by
      funext y; simp [p1]
    rw [hfn, h.fderiv]; simp [p1]
  · have h := (p1.hasFDerivAt.const_mul α).add_const γ (x := x)
    have hfn : (fun y : R2 ↦ if ((fun i ↦ i) ⟨1, by decide⟩ : Fin 2) = 0
        then α * y 0 + β else α * y 1 + γ) = fun y ↦ α * p1 y + γ := by
      funext y; simp [p1]
    rw [hfn, h.fderiv]; simp [p1]

theorem td2Classical_quadKernelPoly (α β γ δ : ℝ) (x : R2) :
    td2Classical (quadKernelPoly α β γ δ) x = 0 := by
  ext i
  fin_cases i <;> simp [td2Classical, partialDeriv2_quadKernelPoly]

/-- Smooth functions on an open set `Ω` with `TD² f = 0` classically also satisfy
`∫_Ω f · td2Test_k φ = 0` for all `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem dist_td2_eq_zero_of_quadKernelPoly (Ω : Opens R2) (α β γ δ : ℝ) :
    (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), quadKernelPoly α β γ δ x * td2Test0 Ω φ x = 0) ∧
    (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), quadKernelPoly α β γ δ x * td2Test1 Ω φ x = 0) := by
  have hIBP : ∀ (g : R2 → ℝ) (φ : 𝓓(Ω, ℝ)) (j : Fin 2),
      ContDiff ℝ ∞ g →
      ∫ x in (Ω : Set R2), g x * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1) =
        -∫ x in (Ω : Set R2), partialDeriv j g x * φ x := by
    intro g φ j hg
    let ej : R2 := EuclideanSpace.single j (1 : ℝ)
    have hweak := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (μ := volume) (Ω := Ω) (u := g) (u' := partialDeriv j g) (v := ej)
      (hg.continuous.locallyIntegrable.locallyIntegrableOn _)
      (by
        have hc : Continuous (partialDeriv j g) := by
          unfold partialDeriv
          exact (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp
            (hg.continuous_fderiv (by simp))
        exact hc.locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ by
        have hd := (hg.differentiable (by simp) x).hasFDerivAt
        exact hd.hasLineDerivAt ej)
    have hid := hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [smul_eq_mul] at hid
    have hl : ∫ x : R2, lineDeriv ℝ (φ : R2 → ℝ) x ej * g x =
        ∫ x in (Ω : Set R2), g x * lineDeriv ℝ (φ : R2 → ℝ) x ej := by
      have hz : ∀ x ∉ (Ω : Set R2), lineDeriv ℝ (φ : R2 → ℝ) x ej = 0 :=
        fun x hx ↦ TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)) ej
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set R2))
        (fun x hx ↦ by simp [hz x hx])]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hr : ∫ x : R2, φ x * partialDeriv j g x =
        ∫ x in (Ω : Set R2), partialDeriv j g x * φ x := by
      have hz : ∀ x ∉ (Ω : Set R2), (φ : R2 → ℝ) x = 0 :=
        fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set R2))
        (fun x hx ↦ by simp [hz x hx])]
      exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [hl, hr] at hid
    exact hid
  have hIBP2 : ∀ (φ : 𝓓(Ω, ℝ)) (j k : Fin 2),
      ∫ x in (Ω : Set R2), quadKernelPoly α β γ δ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single k 1))
            x (EuclideanSpace.single j 1) =
        ∫ x in (Ω : Set R2),
          partialDeriv2 k j (quadKernelPoly α β γ δ) x * φ x := by
    intro φ j k
    let ek : R2 := EuclideanSpace.single k (1 : ℝ)
    let ψ : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp ek φ
    have hψ : ((ψ : 𝓓(Ω, ℝ)) : R2 → ℝ) = fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y ek :=
      funext fun y ↦ TestFunction.lineDerivOp_apply φ ek y
    have h1 := hIBP (quadKernelPoly α β γ δ) ψ j (contDiff_quadKernelPoly α β γ δ)
    rw [hψ] at h1
    have hpd_smooth : ContDiff ℝ ∞ (partialDeriv j (quadKernelPoly α β γ δ)) := by
      have : partialDeriv j (quadKernelPoly α β γ δ) =
          fun y ↦ if j = 0 then α * y 0 + β else α * y 1 + γ :=
        funext fun y ↦ partialDeriv_quadKernelPoly α β γ δ y j
      rw [this]
      have h0 := contDiff_coord 0
      have h1' := contDiff_coord 1
      split_ifs <;> fun_prop
    have h2 := hIBP (partialDeriv j (quadKernelPoly α β γ δ)) φ k hpd_smooth
    rw [h1, h2, neg_neg]
    simp only [partialDeriv2, partialDeriv]
  constructor
  · intro φ
    unfold td2Test0
    simp_rw [show ∀ x, quadKernelPoly α β γ δ x *
        (2 * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
          x (EuclideanSpace.single 0 1)) =
        2 * (quadKernelPoly α β γ δ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
            x (EuclideanSpace.single 0 1)) by intro x; ring]
    rw [integral_const_mul, hIBP2 φ 0 1]
    simp [partialDeriv2_quadKernelPoly]
  · intro φ
    have hint : ∀ j k : Fin 2, IntegrableOn (fun x ↦ quadKernelPoly α β γ δ x *
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1)) Ω volume := by
      intro j k
      let ej : R2 := EuclideanSpace.single j (1 : ℝ)
      let ek : R2 := EuclideanSpace.single k (1 : ℝ)
      let η : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp ej (LineDeriv.lineDerivOp ek φ)
      have hrew : ((LineDeriv.lineDerivOp ek φ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
          fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y ek :=
        funext fun y ↦ TestFunction.lineDerivOp_apply φ ek y
      have hη : ((η : 𝓓(Ω, ℝ)) : R2 → ℝ) =
          fun x ↦ lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y ek) x ej :=
        funext fun x ↦ by
          change (LineDeriv.lineDerivOp ej (LineDeriv.lineDerivOp ek φ) : 𝓓(Ω, ℝ)) x = _
          rw [TestFunction.lineDerivOp_apply, hrew]
      have hcont : Continuous (fun x ↦ quadKernelPoly α β γ δ x * η x) :=
        (contDiff_quadKernelPoly α β γ δ).continuous.mul η.continuous
      have hcpt : HasCompactSupport (fun x ↦ quadKernelPoly α β γ δ x * η x) :=
        η.hasCompactSupport.mul_left
      have hi : Integrable (fun x ↦ quadKernelPoly α β γ δ x * η x) volume :=
        hcont.integrable_of_hasCompactSupport hcpt
      exact hi.integrableOn.congr_fun (fun x _ ↦ by
        change quadKernelPoly α β γ δ x * η x = _
        rw [congrFun hη x]) Ω.isOpen.measurableSet
    unfold td2Test1
    have hrew : (fun x ↦ quadKernelPoly α β γ δ x *
        (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
            x (EuclideanSpace.single 0 1) -
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
            x (EuclideanSpace.single 1 1))) =
        fun x ↦ quadKernelPoly α β γ δ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
            x (EuclideanSpace.single 0 1) -
        quadKernelPoly α β γ δ x *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
            x (EuclideanSpace.single 1 1) := by funext x; ring
    rw [hrew, integral_sub (hint 0 0) (hint 1 1), hIBP2 φ 0 0, hIBP2 φ 1 1]
    simp [partialDeriv2_quadKernelPoly]

/-- The zero-trace kernel submodule `𝒦₀ := {q ∈ W^{1,1}_0(Ω) : TD² q = 0}`. -/
def zeroTraceKernel (Ω : Opens R2) : Submodule ℝ (W1p volume Ω 1) where
  carrier := {q | q ∈ w1p0Submodule volume Ω 1 ∧ HasDistTD2Measure Ω q 0}
  zero_mem' := by
    have hbv0 : VectorMeasure.HasBoundedVariation (0 : VectorMeasure Ω R2) := by
      rw [VectorMeasure.hasBoundedVariation_iff, VectorMeasure.variation_zero]; simp
    have hcoord0 : ∀ i : Fin 2, coordSignedMeasure (0 : VectorMeasure Ω R2) i = 0 := by
      intro i; ext s _; simp [coordSignedMeasure_apply]
    refine ⟨Submodule.zero_mem _, hbv0, ?_, ?_⟩
    · intro φ
      have h0 : W1p.value (0 : W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set R2)] 0 := by
        rw [W1p.value_zero]; exact Lp.coeFn_zero ℝ 1 _
      have : ∫ x in (Ω : Set R2), W1p.value (0 : W1p volume Ω 1) x * td2Test0 Ω φ x = 0 := by
        calc _ = ∫ x in (Ω : Set R2), (0 : ℝ) * td2Test0 Ω φ x :=
              integral_congr_ae (h0.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
          _ = 0 := by simp
      rw [this, hcoord0 0]; change _ = ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; 0]; simp
    · intro φ
      have h0 : W1p.value (0 : W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set R2)] 0 := by
        rw [W1p.value_zero]; exact Lp.coeFn_zero ℝ 1 _
      have : ∫ x in (Ω : Set R2), W1p.value (0 : W1p volume Ω 1) x * td2Test1 Ω φ x = 0 := by
        calc _ = ∫ x in (Ω : Set R2), (0 : ℝ) * td2Test1 Ω φ x :=
              integral_congr_ae (h0.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
          _ = 0 := by simp
      rw [this, hcoord0 1]; change _ = ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; 0]; simp
  add_mem' {q₁ q₂} h₁ h₂ := by
    have hbv0 : VectorMeasure.HasBoundedVariation (0 : VectorMeasure Ω R2) := by
      rw [VectorMeasure.hasBoundedVariation_iff, VectorMeasure.variation_zero]; simp
    have hcoord0 : ∀ i : Fin 2, coordSignedMeasure (0 : VectorMeasure Ω R2) i = 0 := by
      intro i; ext s _; simp [coordSignedMeasure_apply]
    refine ⟨Submodule.add_mem _ h₁.1 h₂.1, hbv0, ?_, ?_⟩
    · intro φ
      have hadd := W1p.value_add q₁ q₂
      have hint_t : ∀ q : W1p volume Ω 1,
          IntegrableOn (fun x ↦ W1p.value q x * td2Test0 Ω φ x) Ω volume := by
        intro q
        let e0 : R2 := EuclideanSpace.single 0 (1 : ℝ)
        let e1 : R2 := EuclideanSpace.single 1 (1 : ℝ)
        let η : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp e0 (LineDeriv.lineDerivOp e1 φ)
        have hrew : ((LineDeriv.lineDerivOp e1 φ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
            fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y e1 :=
          funext fun y ↦ TestFunction.lineDerivOp_apply φ e1 y
        obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
        exact ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value q))).bdd_mul
          (η.continuous.const_mul 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            have := hC x
            rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2))).congr
          (ae_of_all _ fun x ↦ by
            dsimp only [td2Test0]
            have hηx : η x = lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y e1) x e0 := by
              change (LineDeriv.lineDerivOp e0 (LineDeriv.lineDerivOp e1 φ) : 𝓓(Ω, ℝ)) x = _
              rw [TestFunction.lineDerivOp_apply, hrew]
            rw [← hηx]; ring)
      calc ∫ x in (Ω : Set R2), W1p.value (q₁ + q₂) x * td2Test0 Ω φ x
          = ∫ x in (Ω : Set R2),
              (W1p.value q₁ x * td2Test0 Ω φ x + W1p.value q₂ x * td2Test0 Ω φ x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add (W1p.value q₁) (W1p.value q₂)] with x hx
            rw [hadd, hx, Pi.add_apply, add_mul]
        _ = (∫ x in (Ω : Set R2), W1p.value q₁ x * td2Test0 Ω φ x) +
              ∫ x in (Ω : Set R2), W1p.value q₂ x * td2Test0 Ω φ x :=
            integral_add (hint_t q₁) (hint_t q₂)
        _ = 0 := by rw [h₁.2.2.1 φ, h₂.2.2.1 φ, hcoord0 0]; simp
        _ = _ := by rw [hcoord0 0]; simp
    · intro φ
      have hadd := W1p.value_add q₁ q₂
      have hint_t : ∀ q : W1p volume Ω 1,
          IntegrableOn (fun x ↦ W1p.value q x * td2Test1 Ω φ x) Ω volume := by
        intro q
        let e0 : R2 := EuclideanSpace.single 0 (1 : ℝ)
        let e1 : R2 := EuclideanSpace.single 1 (1 : ℝ)
        let η0 : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp e0 (LineDeriv.lineDerivOp e0 φ)
        let η1 : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp e1 (LineDeriv.lineDerivOp e1 φ)
        let η : 𝓓(Ω, ℝ) := η0 - η1
        have hrew0 : ((LineDeriv.lineDerivOp e0 φ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
            fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y e0 :=
          funext fun y ↦ TestFunction.lineDerivOp_apply φ e0 y
        have hrew1 : ((LineDeriv.lineDerivOp e1 φ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
            fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y e1 :=
          funext fun y ↦ TestFunction.lineDerivOp_apply φ e1 y
        obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
        exact ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value q))).bdd_mul
          η.continuous.aestronglyMeasurable (ae_of_all _ hC)).congr
          (ae_of_all _ fun x ↦ by
            dsimp only [td2Test1]
            have hηx : η x =
                lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y e0) x e0 -
                lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y e1) x e1 := by
              change η0 x - η1 x = _
              rw [show η0 x = _ from by
                    change (LineDeriv.lineDerivOp e0 (LineDeriv.lineDerivOp e0 φ) : 𝓓(Ω, ℝ)) x = _
                    rw [TestFunction.lineDerivOp_apply, hrew0],
                  show η1 x = _ from by
                    change (LineDeriv.lineDerivOp e1 (LineDeriv.lineDerivOp e1 φ) : 𝓓(Ω, ℝ)) x = _
                    rw [TestFunction.lineDerivOp_apply, hrew1]]
            rw [← hηx, mul_comm])
      calc ∫ x in (Ω : Set R2), W1p.value (q₁ + q₂) x * td2Test1 Ω φ x
          = ∫ x in (Ω : Set R2),
              (W1p.value q₁ x * td2Test1 Ω φ x + W1p.value q₂ x * td2Test1 Ω φ x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add (W1p.value q₁) (W1p.value q₂)] with x hx
            rw [hadd, hx, Pi.add_apply, add_mul]
        _ = (∫ x in (Ω : Set R2), W1p.value q₁ x * td2Test1 Ω φ x) +
              ∫ x in (Ω : Set R2), W1p.value q₂ x * td2Test1 Ω φ x :=
            integral_add (hint_t q₁) (hint_t q₂)
        _ = 0 := by rw [h₁.2.2.2 φ, h₂.2.2.2 φ, hcoord0 1]; simp
        _ = _ := by rw [hcoord0 1]; simp
  smul_mem' c q hq := by
    have hbv0 : VectorMeasure.HasBoundedVariation (0 : VectorMeasure Ω R2) := by
      rw [VectorMeasure.hasBoundedVariation_iff, VectorMeasure.variation_zero]; simp
    have hcoord0 : ∀ i : Fin 2, coordSignedMeasure (0 : VectorMeasure Ω R2) i = 0 := by
      intro i; ext s _; simp [coordSignedMeasure_apply]
    refine ⟨Submodule.smul_mem _ c hq.1, hbv0, ?_, ?_⟩
    · intro φ
      have hsm := W1p.value_smul c q
      calc ∫ x in (Ω : Set R2), W1p.value (c • q) x * td2Test0 Ω φ x
          = ∫ x in (Ω : Set R2), c * (W1p.value q x * td2Test0 Ω φ x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c (W1p.value q)] with x hx
            rw [hsm, hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ = c * ∫ x in (Ω : Set R2), W1p.value q x * td2Test0 Ω φ x := integral_const_mul _ _
        _ = 0 := by rw [hq.2.2.1 φ, hcoord0 0]; simp
        _ = _ := by rw [hcoord0 0]; simp
    · intro φ
      have hsm := W1p.value_smul c q
      calc ∫ x in (Ω : Set R2), W1p.value (c • q) x * td2Test1 Ω φ x
          = ∫ x in (Ω : Set R2), c * (W1p.value q x * td2Test1 Ω φ x) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c (W1p.value q)] with x hx
            rw [hsm, hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ = c * ∫ x in (Ω : Set R2), W1p.value q x * td2Test1 Ω φ x := integral_const_mul _ _
        _ = 0 := by rw [hq.2.2.2 φ, hcoord0 1]; simp
        _ = _ := by rw [hcoord0 1]; simp

@[simp]
theorem mem_zeroTraceKernel_iff {Ω : Opens R2} {q : W1p volume Ω 1} :
    q ∈ zeroTraceKernel Ω ↔ q ∈ w1p0Submodule volume Ω 1 ∧ HasDistTD2Measure Ω q 0 :=
  Iff.rfl

/-! ### 2. Lemma 4.1: Distributional Kernel of `TD²` -/

/-- A continuous function on a nonempty open ball that vanishes a.e. vanishes identically on it. -/
private lemma eq_zero_on_ball_of_ae_eq_zero {f : R2 → ℝ} {x₀ : R2} {r : ℝ}
    (hf : ContinuousOn f (Metric.ball x₀ r))
    (hae : f =ᵐ[volume.restrict (Metric.ball x₀ r)] 0) :
    ∀ x ∈ Metric.ball x₀ r, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.mpr hne
  have hev : ∀ᶠ y in 𝓝 x, |f y| > |f x| / 2 := by
    have hcont : ContinuousAt f x := hf.continuousAt (isOpen_ball.mem_nhds hx)
    filter_upwards [hcont.abs.eventually (Ioi_mem_nhds (half_lt_self hpos))] with y hy
    exact hy
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp (hev.and (isOpen_ball.mem_nhds hx))
  have hmeas_pos : 0 < volume (Metric.ball x ρ) :=
    Metric.measure_ball_pos volume x hρ_pos
  have hzero : volume (Metric.ball x ρ) = 0 := by
    have hae' := ae_iff.mp hae
    rw [Measure.restrict_apply' isOpen_ball.measurableSet] at hae'
    refine measure_mono_null (fun y hy ↦ ?_) hae'
    have ⟨hgt, hyb⟩ := hρ hy
    exact ⟨by intro h; simp [h] at hgt; linarith, hyb⟩
  exact hmeas_pos.ne' hzero

/-- Uniqueness of the coefficients `(α, β, γ, δ)` of `quadKernelPoly` on a nonempty open ball. -/
private lemma quadKernelPoly_eq_of_ae_eq_on_ball {x₀ : R2} {r : ℝ} (hr : 0 < r)
    {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ}
    (hae : quadKernelPoly α₁ β₁ γ₁ δ₁ =ᵐ[volume.restrict (Metric.ball x₀ r)]
      quadKernelPoly α₂ β₂ γ₂ δ₂) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ ∧ δ₁ = δ₂ := by
  have hdiff_ae : quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂) =ᵐ[
      volume.restrict (Metric.ball x₀ r)] 0 := by
    filter_upwards [hae] with x hx
    change quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂) x = 0
    unfold quadKernelPoly at hx ⊢
    linarith
  have hzero := eq_zero_on_ball_of_ae_eq_zero
    (contDiff_quadKernelPoly _ _ _ _).continuous.continuousOn hdiff_ae
  have hev : quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂) =ᶠ[𝓝 x₀] 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hzero
  have hf1 : ∀ x ∈ Metric.ball x₀ r,
      partialDeriv 0 (quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂)) x = 0 := by
    intro x hx
    have h0 : fderiv ℝ (quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂)) x = 0 := by
      have : quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hzero
      exact (this.fderiv_eq).trans (by simp)
    simp [partialDeriv, h0]
  have hf1' : ∀ x ∈ Metric.ball x₀ r,
      partialDeriv 1 (quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂)) x = 0 := by
    intro x hx
    have h0 : fderiv ℝ (quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂)) x = 0 := by
      have : quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hzero
      exact (this.fderiv_eq).trans (by simp)
    simp [partialDeriv, h0]
  have hα : α₁ - α₂ = 0 := by
    have hev0 : partialDeriv 0 (quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂)) =ᶠ[𝓝 x₀]
        0 := Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hf1
    have h00 : partialDeriv2 0 0 (quadKernelPoly (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (δ₁ - δ₂)) x₀ = 0 :=
      by simp [partialDeriv2, hev0.fderiv_eq]
    simpa [partialDeriv2_quadKernelPoly] using h00
  have hβ : β₁ - β₂ = 0 := by
    have := hf1 x₀ (Metric.mem_ball_self hr)
    rw [partialDeriv_quadKernelPoly] at this
    simpa [hα] using this
  have hγ : γ₁ - γ₂ = 0 := by
    have := hf1' x₀ (Metric.mem_ball_self hr)
    rw [partialDeriv_quadKernelPoly] at this
    simpa [hα] using this
  have hδ : δ₁ - δ₂ = 0 := by
    have := hzero x₀ (Metric.mem_ball_self hr)
    unfold quadKernelPoly at this
    rw [hα, hβ, hγ] at this
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A `C¹` function on an open ball with zero Fréchet derivative is constant on the ball. -/
private lemma eq_const_on_ball_of_fderiv_eq_zero {f : R2 → ℝ} {x₀ : R2} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℝ f (Metric.ball x₀ r))
    (h0 : ∀ x ∈ Metric.ball x₀ r, fderiv ℝ f x = 0) :
    ∀ x ∈ Metric.ball x₀ r, f x = f x₀ := by
  intro x hx
  exact (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero hf
    (fun y hy ↦ by rw [fderivWithin_of_isOpen isOpen_ball hy]; exact h0 y hy)
    hx (Metric.mem_ball_self hr)

/-- A smooth function on an open ball with `TD² f = 0` classically is a `quadKernelPoly`. -/
private lemma smooth_td2_zero_eq_quadKernelPoly {f : R2 → ℝ} {x₀ : R2} {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ r))
    (h0 : ∀ x ∈ Metric.ball x₀ r, partialDeriv2 0 1 f x = 0)
    (h1 : ∀ x ∈ Metric.ball x₀ r, partialDeriv2 0 0 f x - partialDeriv2 1 1 f x = 0) :
    ∃ α β γ δ : ℝ, ∀ x ∈ Metric.ball x₀ r, f x = quadKernelPoly α β γ δ x := by
  have hpd_cd : ∀ j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv j f) (Metric.ball x₀ r) := by
    intro j
    have hfd := hf.fderiv_of_isOpen isOpen_ball (m := (⊤ : ℕ∞)) (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
      (n := (⊤ : ℕ∞))).comp_contDiffOn hfd
  have hpd2_cd : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv2 i j f) (Metric.ball x₀ r) := by
    intro i j
    have hfd := (hpd_cd j).fderiv_of_isOpen isOpen_ball (m := (⊤ : ℕ∞)) (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
      (n := (⊤ : ℕ∞))).comp_contDiffOn hfd
  have hpd2_comm : ∀ x ∈ Metric.ball x₀ r, ∀ i j : Fin 2,
      partialDeriv2 i j f x = partialDeriv2 j i f x := by
    intro x hx i j
    have hc : ContDiffAt ℝ 2 f x :=
      (hf.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
    have hsym := hc.isSymmSndFDerivAt (by simp)
    have hstep : ∀ a b : Fin 2,
        partialDeriv2 a b f x =
          (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1)) (EuclideanSpace.single b 1) := by
      intro a b
      have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
        (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1)) x
        (EuclideanSpace.single a 1) = _
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)) ∘
        fderiv ℝ f) x (EuclideanSpace.single a 1) = _
      rw [hcomp]
      rfl
    rw [hstep i j, hstep j i]
    exact hsym.eq _ _
  have hfderiv_zero_of_partials : ∀ (g : R2 → ℝ) (x : R2),
      DifferentiableAt ℝ g x → partialDeriv 0 g x = 0 → partialDeriv 1 g x = 0 →
      fderiv ℝ g x = 0 := by
    intro g x hg hp0 hp1
    ext v
    have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul]
    change v 0 * partialDeriv 0 g x + v 1 * partialDeriv 1 g x = 0
    rw [hp0, hp1]; ring
  have hpd3_comm : ∀ (j k l : Fin 2) (x : R2), x ∈ Metric.ball x₀ r →
      partialDeriv k (partialDeriv2 l j f) x = partialDeriv l (partialDeriv2 k j f) x := by
    intro j k l x hx
    have hc : ContDiffAt ℝ 2 (partialDeriv j f) x :=
      ((hpd_cd j).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
    have hsym := hc.isSymmSndFDerivAt (by simp)
    have hstep : ∀ a b : Fin 2,
        partialDeriv a (partialDeriv2 b j f) x =
          (fderiv ℝ (fderiv ℝ (partialDeriv j f)) x (EuclideanSpace.single a 1))
            (EuclideanSpace.single b 1) := by
      intro a b
      have hd : DifferentiableAt ℝ (fderiv ℝ (partialDeriv j f)) x :=
        (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)) ∘
        fderiv ℝ (partialDeriv j f)) x (EuclideanSpace.single a 1) = _
      rw [hcomp]; rfl
    rw [hstep k l, hstep l k]
    exact hsym.eq _ _
  have h01_eq_0 : ∀ x ∈ Metric.ball x₀ r, partialDeriv 0 (partialDeriv2 0 1 f) x = 0 ∧
      partialDeriv 1 (partialDeriv2 0 1 f) x = 0 := by
    intro x hx
    have hev : partialDeriv2 0 1 f =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) h0
    simp [partialDeriv, hev.fderiv_eq]
  have h10_eq_0 : ∀ x ∈ Metric.ball x₀ r, partialDeriv2 1 0 f x = 0 := fun x hx ↦
    (hpd2_comm x hx 1 0).trans (h0 x hx)
  have h10_d : ∀ x ∈ Metric.ball x₀ r, partialDeriv 0 (partialDeriv2 1 0 f) x = 0 ∧
      partialDeriv 1 (partialDeriv2 1 0 f) x = 0 := by
    intro x hx
    have hev : partialDeriv2 1 0 f =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) h10_eq_0
    simp [partialDeriv, hev.fderiv_eq]
  have h00_eq_11 : ∀ x ∈ Metric.ball x₀ r, partialDeriv2 0 0 f x = partialDeriv2 1 1 f x :=
    fun x hx ↦ sub_eq_zero.mp (h1 x hx)
  have h00_d : ∀ x ∈ Metric.ball x₀ r, fderiv ℝ (partialDeriv2 0 0 f) x = 0 := by
    intro x hx
    refine hfderiv_zero_of_partials _ x
      (((hpd2_cd 0 0).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)) ?_ ?_
    · have hev : partialDeriv2 0 0 f =ᶠ[𝓝 x] partialDeriv2 1 1 f :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) h00_eq_11
      rw [show partialDeriv 0 (partialDeriv2 0 0 f) x = partialDeriv 0 (partialDeriv2 1 1 f) x
        by simp [partialDeriv, hev.fderiv_eq]]
      rw [hpd3_comm 1 0 1 x hx]
      have hev2 : partialDeriv2 0 1 f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) h0
      simp [partialDeriv, hev2.fderiv_eq]
    · rw [hpd3_comm 0 1 0 x hx]
      exact (h10_d x hx).1
  have hα_const : ∀ x ∈ Metric.ball x₀ r, partialDeriv2 0 0 f x = partialDeriv2 0 0 f x₀ :=
    eq_const_on_ball_of_fderiv_eq_zero hr
      ((hpd2_cd 0 0).differentiableOn (by simp)) h00_d
  set α := partialDeriv2 0 0 f x₀
  have hpd0_lin : ∀ x ∈ Metric.ball x₀ r,
      partialDeriv 0 f x - α * x 0 = partialDeriv 0 f x₀ - α * x₀ 0 := by
    refine eq_const_on_ball_of_fderiv_eq_zero hr ?_ ?_
    · exact ((hpd_cd 0).differentiableOn (by simp)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable.const_mul α).differentiableOn)
    · intro x hx
      let g : R2 → ℝ := fun y ↦ partialDeriv 0 f y - α * y 0
      have hd0 : DifferentiableAt ℝ (partialDeriv 0 f) x :=
        ((hpd_cd 0).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have hd1 : DifferentiableAt ℝ (fun y : R2 ↦ α * y 0) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt.const_mul α)
      have hfd : fderiv ℝ g x = fderiv ℝ (partialDeriv 0 f) x -
          α • EuclideanSpace.proj (𝕜 := ℝ) 0 := by
        have h := (hd0.hasFDerivAt.sub
          (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).const_mul α)).fderiv
        exact h
      ext v
      have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
          v 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
      rw [hfd, hv, map_add, map_smul, map_smul]
      simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply]
      have hpe00 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) =
          1 := by simp [EuclideanSpace.proj]
      have hpe01 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (EuclideanSpace.single 1 (1 : ℝ)) =
          0 := by simp [EuclideanSpace.proj]
      rw [hpe00, hpe01]
      change v 0 * (partialDeriv2 0 0 f x - α * 1) +
        v 1 * (partialDeriv2 1 0 f x - α * 0) = 0
      rw [hα_const x hx, h10_eq_0 x hx]; ring
  have hpd1_lin : ∀ x ∈ Metric.ball x₀ r,
      partialDeriv 1 f x - α * x 1 = partialDeriv 1 f x₀ - α * x₀ 1 := by
    refine eq_const_on_ball_of_fderiv_eq_zero hr ?_ ?_
    · exact ((hpd_cd 1).differentiableOn (by simp)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).differentiable.const_mul α).differentiableOn)
    · intro x hx
      let g : R2 → ℝ := fun y ↦ partialDeriv 1 f y - α * y 1
      have hd0 : DifferentiableAt ℝ (partialDeriv 1 f) x :=
        ((hpd_cd 1).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have hfd : fderiv ℝ g x = fderiv ℝ (partialDeriv 1 f) x -
          α • EuclideanSpace.proj (𝕜 := ℝ) 1 := by
        have h := (hd0.hasFDerivAt.sub
          (((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).const_mul α)).fderiv
        exact h
      ext v
      have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
          v 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
      rw [hfd, hv, map_add, map_smul, map_smul]
      simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply]
      have hpe10 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) =
          0 := by simp [EuclideanSpace.proj]
      have hpe11 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (EuclideanSpace.single 1 (1 : ℝ)) =
          1 := by simp [EuclideanSpace.proj]
      rw [hpe10, hpe11]
      change v 0 * (partialDeriv2 0 1 f x - α * 0) +
        v 1 * (partialDeriv2 1 1 f x - α * 1) = 0
      rw [h0 x hx, ← h00_eq_11 x hx, hα_const x hx]; ring
  set β := partialDeriv 0 f x₀ - α * x₀ 0
  set γ := partialDeriv 1 f x₀ - α * x₀ 1
  have hrem_const : ∀ x ∈ Metric.ball x₀ r,
      f x - quadKernelPoly α β γ 0 x = f x₀ - quadKernelPoly α β γ 0 x₀ := by
    refine eq_const_on_ball_of_fderiv_eq_zero hr ?_ ?_
    · exact (hf.differentiableOn (by simp)).sub
        ((contDiff_quadKernelPoly α β γ 0).differentiable (by simp)).differentiableOn
    · intro x hx
      have hd_f := (hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have hfd := (hd_f.hasFDerivAt.sub (hasFDerivAt_quadKernelPoly α β γ 0 x)).fderiv
      change fderiv ℝ (fun y ↦ f y - quadKernelPoly α β γ 0 y) x = 0
      rw [show (fun y ↦ f y - quadKernelPoly α β γ 0 y) = f - quadKernelPoly α β γ 0 from rfl, hfd]
      ext v
      have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
          v 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
      rw [hv, map_add, map_smul, map_smul]
      simp only [sub_apply, smul_eq_mul,
        innerSL_apply_apply, EuclideanSpace.inner_single_right, mkR2_apply_zero, mkR2_apply_one,
        one_mul]
      change v 0 * (partialDeriv 0 f x - (α * x 0 + β)) +
        v 1 * (partialDeriv 1 f x - (α * x 1 + γ)) = 0
      have h0x := hpd0_lin x hx
      have h1x := hpd1_lin x hx
      have he0 : partialDeriv 0 f x - (α * x 0 + β) = 0 := by dsimp only [β]; linarith
      have he1 : partialDeriv 1 f x - (α * x 1 + γ) = 0 := by dsimp only [γ]; linarith
      rw [he0, he1]; ring
  refine ⟨α, β, γ, f x₀ - quadKernelPoly α β γ 0 x₀, fun x hx ↦ ?_⟩
  have := hrem_const x hx
  unfold quadKernelPoly at this ⊢
  linarith

/-- **Lemma 4.1 (`lem:dense_distributional_kernel`)**: if `Ω ⊂ ℝ²` is open and connected and
`u ∈ L¹_loc(Ω)` satisfies `TD² u = 0` in the sense of distributions, then there exist constants
`α, β, γ, δ ∈ ℝ` such that `u =ᵐ quadKernelPoly α β γ δ` on `Ω`. -/
theorem lemma_4_1_distributional_kernel {Ω : Opens R2} (hconn : IsConnected (Ω : Set R2))
    {u : R2 → ℝ} (hloc : LocallyIntegrableOn u (Ω : Set R2) volume)
    (h0 : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), u x * td2Test0 Ω φ x = 0)
    (h1 : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), u x * td2Test1 Ω φ x = 0) :
    ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict (Ω : Set R2)] quadKernelPoly α β γ δ := by
  -- Step 1: On every open ball `ball x₀ r` with `closedBall x₀ (2 * r) ⊆ Ω`,
  -- mollifications `u_δ` are smooth and satisfy `TD² u_δ = 0` classically, hence lie in
  -- the 4D polynomial subspace `span {½(x²+y²), x, y, 1}`.
  have hlocal : ∀ (x₀ : R2) (r : ℝ), 0 < r → Metric.closedBall x₀ (2 * r) ⊆ (Ω : Set R2) →
      ∃ α β γ δ : ℝ, u =ᵐ[volume.restrict (Metric.ball x₀ r)] quadKernelPoly α β γ δ := by
    intro x₀ r hr hcb
    let μB : Measure R2 := volume.restrict (Metric.ball x₀ r)
    have hfinB : IsFiniteMeasure μB :=
      ⟨by simpa [μB] using (isBounded_ball (x := x₀) (r := r)).measure_lt_top (μ := volume)⟩
    have hK_int : IntegrableOn u (Metric.closedBall x₀ (2 * r)) volume :=
      hloc.integrableOn_compact_subset hcb (isCompact_closedBall x₀ (2 * r))
    let uK : R2 → ℝ := (Metric.closedBall x₀ (2 * r)).indicator u
    have huK_int : Integrable uK volume := hK_int.integrable_indicator measurableSet_closedBall
    -- Basis functions in `L¹(μB)`
    have hmem_poly : ∀ (α β γ δ : ℝ), MemLp (quadKernelPoly α β γ δ) 1 μB := by
      intro α β γ δ
      obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
        (contDiff_quadKernelPoly α β γ δ).continuous.continuousOn
      exact MemLp.of_bound
        (contDiff_quadKernelPoly α β γ δ).continuous.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
          hC x (Metric.ball_subset_closedBall hx))
    let f0 : Lp ℝ 1 μB := (hmem_poly 1 0 0 0).toLp _
    let f1 : Lp ℝ 1 μB := (hmem_poly 0 1 0 0).toLp _
    let f2 : Lp ℝ 1 μB := (hmem_poly 0 0 1 0).toLp _
    let f3 : Lp ℝ 1 μB := (hmem_poly 0 0 0 1).toLp _
    let S : Submodule ℝ (Lp ℝ 1 μB) := Submodule.span ℝ {f0, f1, f2, f3}
    have hS_fin : Module.Finite ℝ S :=
      Module.Finite.span_of_finite ℝ (Set.toFinite _)
    have hS_closed : IsClosed (S : Set (Lp ℝ 1 μB)) :=
      Submodule.isClosed_of_finiteDimensional S
    -- Smooth bump sequence `φ_n` with `rOut = r / (n + 2)`
    let φ : ℕ → ContDiffBump (0 : R2) := fun n ↦
      ⟨r / (2 * (n + 2 : ℝ)), r / (n + 2 : ℝ), by positivity,
        div_lt_div_of_pos_left hr (by positivity) (by linarith)⟩
    let u_n : ℕ → R2 → ℝ := fun n ↦
      uK ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume
    -- Each `u_n` is smooth on `ℝ²` and satisfies `TD² u_n = 0` classically on `ball x₀ r`.
    have hu_n_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (u_n n) := fun n ↦
      ((φ n).hasCompactSupport_normed).contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ).flip huK_int.locallyIntegrable
        ((φ n).contDiff_normed (n := (⊤ : ℕ∞)))
    have hu_n_poly : ∀ n : ℕ,
        ∃ α β γ δ : ℝ, ∀ x ∈ Metric.ball x₀ r, u_n n x = quadKernelPoly α β γ δ x := by
      intro n
      have hδ_lt : (φ n).rOut < r := by
        change r / (n + 2 : ℝ) < r
        exact div_lt_self hr (by linarith : (1 : ℝ) < (n + 2 : ℝ))
      -- Helper: build a test function `y ↦ (φ n).normed volume (x - y)` in `𝓓(Ω, ℝ)`
      have hshift_mem : ∀ x ∈ Metric.ball x₀ r,
          ∀ y ∈ tsupport (fun z ↦ (φ n).normed volume (x - z)),
            y ∈ Metric.closedBall x₀ (2 * r) := by
        intro x hx y hy
        have hsub : x - y ∈ Metric.closedBall (0 : R2) (φ n).rOut := by
          have : tsupport (((φ n).normed volume) ∘ (fun z : R2 ↦ x - z)) ⊆
              (fun z : R2 ↦ x - z) ⁻¹' tsupport ((φ n).normed volume) :=
            tsupport_comp_subset_preimage _ (continuous_const.sub continuous_id)
          have hmem := this hy
          rw [Set.mem_preimage, (φ n).tsupport_normed_eq] at hmem
          exact hmem
        have hdist_xy : dist x y ≤ (φ n).rOut := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hsub
        rw [Metric.mem_closedBall]
        calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
          _ = dist x y + dist x x₀ := by rw [dist_comm y x]
          _ ≤ (φ n).rOut + r := add_le_add hdist_xy (Metric.mem_ball.mp hx).le
          _ ≤ 2 * r := by linarith
      have hshift_supp : ∀ x ∈ Metric.ball x₀ r,
          tsupport (fun z ↦ (φ n).normed volume (x - z)) ⊆ (Ω : Set R2) :=
        fun x hx y hy ↦ hcb (hshift_mem x hx y hy)
      have hshift_cpt : ∀ x : R2,
          HasCompactSupport (fun z ↦ (φ n).normed volume (x - z)) := by
        intro x
        exact ((φ n).hasCompactSupport_normed).comp_homeomorph
          ((Homeomorph.neg R2).trans (Homeomorph.addLeft x))
      have hshift_cd : ∀ x : R2,
          ContDiff ℝ ∞ (fun z ↦ (φ n).normed volume (x - z)) := fun x ↦
        ((φ n).contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
      -- Second partial derivative of `u_n n` expressed as pairing with `∂_{ij}` of shifted bump
      have hpd2_conv : ∀ (x : R2) (i j : Fin 2),
          partialDeriv2 i j (u_n n) x =
            ∫ y, uK y *
              lineDeriv ℝ
                (fun z ↦ lineDeriv ℝ (fun w ↦ (φ n).normed volume (x - w)) z
                  (EuclideanSpace.single j 1))
                y (EuclideanSpace.single i 1) := by
        intro x i j
        let ei : R2 := EuclideanSpace.single i (1 : ℝ)
        let ej : R2 := EuclideanSpace.single j (1 : ℝ)
        let ρ : R2 → ℝ := (φ n).normed volume
        have hρ_cd : ContDiff ℝ ∞ ρ := (φ n).contDiff_normed (n := (⊤ : ℕ∞))
        have hρ_cpt : HasCompactSupport ρ := (φ n).hasCompactSupport_normed
        have hpd1_eq : ∀ z : R2, partialDeriv j (u_n n) z =
            ∫ y, uK y * lineDeriv ℝ ρ (z - y) ej := by
          intro z
          have hd := (hρ_cpt.hasFDerivAt_convolution_right
            (ContinuousLinearMap.lsmul ℝ ℝ).flip huK_int.locallyIntegrable
            (hρ_cd.of_le (by simp)) z).fderiv
          rw [partialDeriv, hd, convolution_def]
          have hclm_int : Integrable (fun y ↦ uK y • fderiv ℝ ρ (z - y)) volume := by
            obtain ⟨C, hC⟩ := (hρ_cpt.fderiv ℝ).exists_bound_of_continuous
              (hρ_cd.continuous_fderiv (by simp))
            exact (huK_int.norm.const_mul C).mono'
              (huK_int.aestronglyMeasurable.smul
                ((hρ_cd.continuous_fderiv (by simp)).comp
                  (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                rw [norm_smul]
                exact (mul_le_mul_of_nonneg_left (hC (z - y)) (norm_nonneg _)).trans_eq
                  (mul_comm _ _))
          have hstep : (∫ y, ((ContinuousLinearMap.lsmul ℝ ℝ).flip.precompR R2) (uK y)
              (fderiv ℝ ρ (z - y))) ej = ∫ y, (uK y • fderiv ℝ ρ (z - y)) ej := by
            have hcongr : (fun y ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).flip.precompR R2) (uK y)
                (fderiv ℝ ρ (z - y))) = fun y ↦ uK y • fderiv ℝ ρ (z - y) := by
              funext y; ext v; simp [ContinuousLinearMap.precompR_apply, mul_comm]
            rw [hcongr]
            exact ((ContinuousLinearMap.apply ℝ ℝ ej).integral_comp_comm hclm_int).symm
          rw [hstep]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hfd_eq : fderiv ℝ ρ (z - y) ej = lineDeriv ℝ ρ (z - y) ej :=
            (hρ_cd.differentiable (by simp) (z - y)).lineDeriv_eq_fderiv.symm
          simp [hfd_eq]
        have hpd2_eq : partialDeriv2 i j (u_n n) x =
            ∫ y, uK y * lineDeriv ℝ (fun w ↦ lineDeriv ℝ ρ w ej) (x - y) ei := by
          let σ : R2 → ℝ := fun w ↦ lineDeriv ℝ ρ w ej
          have hσ_eq : σ = fun w ↦ fderiv ℝ ρ w ej :=
            funext fun w ↦ (hρ_cd.differentiable (by simp) w).lineDeriv_eq_fderiv
          have hσ_cd : ContDiff ℝ ∞ σ := by
            rw [hσ_eq]
            exact (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp (hρ_cd.fderiv_right (by simp))
          have hσ_cpt : HasCompactSupport σ := by
            refine (hρ_cpt.fderiv ℝ).mono fun w hw ↦ ?_
            intro hzero; apply hw
            have : fderiv ℝ ρ w = 0 := by simpa [Function.mem_support] using hzero
            simp [σ, hσ_eq, this]
          have hrew : partialDeriv j (u_n n) =
              uK ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] σ := by
            funext z; rw [hpd1_eq z, convolution_def]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            simp [σ, mul_comm]
          have hd := (hσ_cpt.hasFDerivAt_convolution_right
            (ContinuousLinearMap.lsmul ℝ ℝ).flip huK_int.locallyIntegrable
            (hσ_cd.of_le (by simp)) x).fderiv
          rw [partialDeriv2, hrew, hd, convolution_def]
          have hclm_int : Integrable (fun y ↦ uK y • fderiv ℝ σ (x - y)) volume := by
            obtain ⟨C, hC⟩ := (hσ_cpt.fderiv ℝ).exists_bound_of_continuous
              (hσ_cd.continuous_fderiv (by simp))
            exact (huK_int.norm.const_mul C).mono'
              (huK_int.aestronglyMeasurable.smul
                ((hσ_cd.continuous_fderiv (by simp)).comp
                  (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                rw [norm_smul]
                exact (mul_le_mul_of_nonneg_left (hC (x - y)) (norm_nonneg _)).trans_eq
                  (mul_comm _ _))
          have hstep : (∫ y, ((ContinuousLinearMap.lsmul ℝ ℝ).flip.precompR R2) (uK y)
              (fderiv ℝ σ (x - y))) ei = ∫ y, (uK y • fderiv ℝ σ (x - y)) ei := by
            have hcongr : (fun y ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).flip.precompR R2) (uK y)
                (fderiv ℝ σ (x - y))) = fun y ↦ uK y • fderiv ℝ σ (x - y) := by
              funext y; ext v; simp [ContinuousLinearMap.precompR_apply, mul_comm]
            rw [hcongr]
            exact ((ContinuousLinearMap.apply ℝ ℝ ei).integral_comp_comm hclm_int).symm
          rw [hstep]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hfd_eq : fderiv ℝ σ (x - y) ei = lineDeriv ℝ σ (x - y) ei :=
            (hσ_cd.differentiable (by simp) (x - y)).lineDeriv_eq_fderiv.symm
          simp [hfd_eq, σ]
        rw [hpd2_eq]
        -- Chain rule twice for `w ↦ ρ (x - w)` flips sign twice: `(-1) * (-1) = +1`.
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have h1_line : ∀ z : R2,
            lineDeriv ℝ (fun w ↦ ρ (x - w)) z ej = -(lineDeriv ℝ ρ (x - z) ej) := by
          intro z
          have hf1 := ((hρ_cd.differentiable (by simp) (x - z)).hasFDerivAt.comp z
            ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).hasLineDerivAt ej
          have hf2 := (hρ_cd.differentiable (by simp) (x - z)).lineDeriv_eq_fderiv (v := ej)
          have hf1' : lineDeriv ℝ (fun w ↦ ρ (x - w)) z ej =
              (fderiv ℝ ρ (x - z) ∘SL (0 - ContinuousLinearMap.id ℝ R2)) ej := hf1.lineDeriv
          rw [hf1', hf2]
          simp
        have h2_eq : (fun z ↦ lineDeriv ℝ (fun w ↦ ρ (x - w)) z ej) =
            fun z ↦ -(lineDeriv ℝ ρ (x - z) ej) := funext h1_line
        rw [h2_eq]
        let σ : R2 → ℝ := fun w ↦ lineDeriv ℝ ρ w ej
        have hσ_cd : ContDiff ℝ ∞ σ := by
          have : σ = fun w ↦ fderiv ℝ ρ w ej :=
            funext fun w ↦ (hρ_cd.differentiable (by simp) w).lineDeriv_eq_fderiv
          rw [this]
          exact (ContinuousLinearMap.apply ℝ ℝ ej).contDiff.comp (hρ_cd.fderiv_right (by simp))
        have hf2 := (((hσ_cd.differentiable (by simp) (x - y)).hasFDerivAt.comp y
          ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).neg).hasLineDerivAt ei
        have hfl := hf2.lineDeriv
        dsimp only [Function.comp_def, Pi.neg_apply] at hfl
        have hld_eq : lineDeriv ℝ (fun z ↦ -σ (x - z)) y ei = lineDeriv ℝ σ (x - y) ei := by
          have hfl' : lineDeriv ℝ (fun z ↦ -σ (x - z)) y ei =
              (-fderiv ℝ σ (x - y) ∘SL (0 - ContinuousLinearMap.id ℝ R2)) ei := hfl
          rw [hfl', (hσ_cd.differentiable (by simp) (x - y)).lineDeriv_eq_fderiv]; simp
        dsimp only
        rw [show (fun z ↦ -lineDeriv ℝ ρ (x - z) ej) = fun z ↦ -σ (x - z) from rfl, hld_eq]
      -- Conclude `partialDeriv2 0 1 (u_n n) = 0` and `(∂_00 - ∂_11) (u_n n) = 0` on `ball x₀ r`
      refine smooth_td2_zero_eq_quadKernelPoly hr (hu_n_smooth n).contDiffOn ?_ ?_
      · intro x hx
        let ψ : 𝓓(Ω, ℝ) := ⟨fun z ↦ (φ n).normed volume (x - z), hshift_cd x,
          hshift_cpt x, hshift_supp x hx⟩
        have htest := h0 ψ
        have hrew_int : ∫ y in (Ω : Set R2), u y * td2Test0 Ω ψ y =
            2 * partialDeriv2 0 1 (u_n n) x := by
          rw [hpd2_conv x 0 1]
          have hsupp_eq : ∫ y, uK y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 1 1))
                y (EuclideanSpace.single 0 1) =
            ∫ y in (Ω : Set R2), u y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 1 1))
                y (EuclideanSpace.single 0 1) := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set R2))]
            · refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
              by_cases hmem : y ∈ Metric.closedBall x₀ (2 * r)
              · simp [uK, hmem]
              · have hnot : y ∉ tsupport (ψ : R2 → ℝ) := fun h ↦ hmem (hshift_mem x hx y h)
                let e1 : R2 := EuclideanSpace.single 1 (1 : ℝ)
                have hnot1 : y ∉ tsupport (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z e1) := by
                  intro h
                  have hsub : tsupport (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z e1) ⊆
                      tsupport (ψ : R2 → ℝ) := by
                    have hrew1 : (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z e1) =
                        (LineDeriv.lineDerivOp e1 ψ : 𝓓(Ω, ℝ)) :=
                      funext fun z ↦ (TestFunction.lineDerivOp_apply ψ e1 z).symm
                    rw [hrew1]
                    exact TestFunction.tsupport_lineDerivOp_subset ψ e1
                  exact hnot (hsub h)
                have hzero : lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z e1)
                    y (EuclideanSpace.single 0 1) = 0 :=
                  TauCeti.lineDeriv_of_notMem_tsupport hnot1 _
                dsimp only [uK]
                rw [Set.indicator_of_notMem hmem, hzero, mul_zero, mul_zero]
            · intro y hy
              have hnot : y ∉ Metric.closedBall x₀ (2 * r) := fun h ↦ hy (hcb h)
              simp [uK, hnot]
          rw [show (∫ y, uK y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (fun w ↦ (φ n).normed volume (x - w)) z
                (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 0 1)) =
            ∫ y, uK y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z
                (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 0 1) from rfl, hsupp_eq]
          unfold td2Test0
          simp_rw [show ∀ y, u y *
              (2 * lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 1 1))
                y (EuclideanSpace.single 0 1)) =
              2 * (u y * lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z
                (EuclideanSpace.single 1 1)) y (EuclideanSpace.single 0 1)) by intro y; ring]
          exact integral_const_mul _ _
        linarith
      · intro x hx
        let ψ : 𝓓(Ω, ℝ) := ⟨fun z ↦ (φ n).normed volume (x - z), hshift_cd x,
          hshift_cpt x, hshift_supp x hx⟩
        have htest := h1 ψ
        have hrew_part : ∀ (j : Fin 2),
            ∫ y in (Ω : Set R2), u y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single j 1))
                y (EuclideanSpace.single j 1) =
            partialDeriv2 j j (u_n n) x := by
          intro j
          rw [hpd2_conv x j j]
          symm
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set R2))]
          · refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
            by_cases hmem : y ∈ Metric.closedBall x₀ (2 * r)
            · simp [uK, ψ, hmem]
            · have hnot : y ∉ tsupport (ψ : R2 → ℝ) := fun h ↦ hmem (hshift_mem x hx y h)
              let ej : R2 := EuclideanSpace.single j (1 : ℝ)
              have hnot1 : y ∉ tsupport (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z ej) := by
                intro h
                have hrew1 : (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z ej) =
                    (LineDeriv.lineDerivOp ej ψ : 𝓓(Ω, ℝ)) :=
                  funext fun z ↦ (TestFunction.lineDerivOp_apply ψ ej z).symm
                rw [hrew1] at h
                exact hnot (TestFunction.tsupport_lineDerivOp_subset ψ ej h)
              have hzero : lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z ej) y ej = 0 :=
                TauCeti.lineDeriv_of_notMem_tsupport hnot1 _
              dsimp only [uK]
              rw [Set.indicator_of_notMem hmem, hzero, mul_zero, zero_mul]
          · intro y hy
            have hnot : y ∉ Metric.closedBall x₀ (2 * r) := fun h ↦ hy (hcb h)
            simp [uK, hnot]
        have hint_j : ∀ j : Fin 2, IntegrableOn (fun y ↦ u y *
            lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single j 1))
              y (EuclideanSpace.single j 1)) Ω volume := by
          intro j
          let ej : R2 := EuclideanSpace.single j (1 : ℝ)
          let η : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp ej (LineDeriv.lineDerivOp ej ψ)
          have hrew1 : ((LineDeriv.lineDerivOp ej ψ : 𝓓(Ω, ℝ)) : R2 → ℝ) =
              fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z ej :=
            funext fun z ↦ TestFunction.lineDerivOp_apply ψ ej z
          have hη : ∀ y, η y = lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z ej) y ej := by
            intro y
            change (LineDeriv.lineDerivOp ej (LineDeriv.lineDerivOp ej ψ) : 𝓓(Ω, ℝ)) y = _
            rw [TestFunction.lineDerivOp_apply, hrew1]
          have hsub : tsupport (η : R2 → ℝ) ⊆ Metric.closedBall x₀ (2 * r) := by
            have h1s := TestFunction.tsupport_lineDerivOp_subset (LineDeriv.lineDerivOp ej ψ) ej
            have h2s := TestFunction.tsupport_lineDerivOp_subset ψ ej
            exact h1s.trans (h2s.trans (hshift_mem x hx))
          obtain ⟨C, hC⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
          have hi_cb : IntegrableOn (fun y ↦ u y * η y) (Metric.closedBall x₀ (2 * r)) volume :=
            (hK_int.bdd_mul η.continuous.aestronglyMeasurable (ae_of_all _ hC)).congr
              (ae_of_all _ fun y ↦ mul_comm _ _)
          have hi_all : Integrable (fun y ↦ u y * η y) volume := by
            refine (hi_cb.integrable_indicator measurableSet_closedBall).congr
              (ae_of_all _ fun y ↦ ?_)
            by_cases hm : y ∈ Metric.closedBall x₀ (2 * r)
            · simp [hm]
            · have hz : η y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hm (hsub h))
              simp [hm, hz]
          exact hi_all.integrableOn.congr_fun (fun y _ ↦ by dsimp only; rw [hη y])
            Ω.isOpen.measurableSet
        unfold td2Test1 at htest
        have hrew : (fun y ↦ u y *
            (lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 0 1))
                y (EuclideanSpace.single 0 1) -
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 1 1))
                y (EuclideanSpace.single 1 1))) =
            fun y ↦ u y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 0 1))
                y (EuclideanSpace.single 0 1) -
            u y *
              lineDeriv ℝ (fun z ↦ lineDeriv ℝ (ψ : R2 → ℝ) z (EuclideanSpace.single 1 1))
                y (EuclideanSpace.single 1 1) := by funext y; ring
        rw [hrew, integral_sub (hint_j 0) (hint_j 1), hrew_part 0, hrew_part 1] at htest
        exact htest
    -- Each `u_n` lies in the closed 4D subspace `S ⊆ L¹(μB)`.
    have hmem_un : ∀ n : ℕ, MemLp (u_n n) 1 μB := fun n ↦ by
      obtain ⟨α, β, γ, δ, hpoly⟩ := hu_n_poly n
      exact (hmem_poly α β γ δ).ae_eq
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ (hpoly x hx).symm)
    have hun_mem_S : ∀ n : ℕ, (hmem_un n).toLp (u_n n) ∈ S := by
      intro n
      obtain ⟨α, β, γ, δ, hpoly⟩ := hu_n_poly n
      have heq_lp : (hmem_un n).toLp (u_n n) = α • f0 + β • f1 + γ • f2 + δ • f3 := by
        apply Lp.ext
        filter_upwards [(hmem_un n).coeFn_toLp,
          Lp.coeFn_add (α • f0 + β • f1 + γ • f2) (δ • f3),
          Lp.coeFn_add (α • f0 + β • f1) (γ • f2),
          Lp.coeFn_add (α • f0) (β • f1),
          Lp.coeFn_smul α f0, Lp.coeFn_smul β f1, Lp.coeFn_smul γ f2, Lp.coeFn_smul δ f3,
          (hmem_poly 1 0 0 0).coeFn_toLp, (hmem_poly 0 1 0 0).coeFn_toLp,
          (hmem_poly 0 0 1 0).coeFn_toLp, (hmem_poly 0 0 0 1).coeFn_toLp,
          ae_restrict_mem measurableSet_ball] with x hx h1 h2 h3 hs0 hs1 hs2 hs3
            hf0 hf1 hf2 hf3 hxb
        rw [hx, hpoly x hxb, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply,
          hs0, hs1, hs2, hs3]
        simp only [Pi.smul_apply, smul_eq_mul, f0, f1, f2, f3]
        rw [hf0, hf1, hf2, hf3]
        unfold quadKernelPoly
        ring
      rw [heq_lp]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ α (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ β (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ γ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ δ (Submodule.subset_span (by simp))
    -- `u_n → uK` in `L¹(ℝ²)` hence in `L¹(μB)`.
    have hmem_u : MemLp u 1 μB := by
      refine memLp_one_iff_integrable.mpr ?_
      exact hK_int.mono_set (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)))
    have htend_uK : Tendsto (fun n ↦ eLpNorm (u_n n - uK) 1 volume) atTop (𝓝 0) := by
      have hrOut_tend : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
        simpa [φ] using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      -- `‖uK ⋆ ρ_n - uK‖₁ → 0` via `C_c` density + Young's `L¹` bound + uniform convergence
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      by_cases htop : ε = ⊤
      · exact Eventually.of_forall fun n ↦ by simp [htop]
      · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
        let η := ENNReal.ofReal (ε.toReal / 3)
        have hη_ne : η ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        obtain ⟨g, hg_cpt, hg_sub, hg_cont, hg_mem⟩ :=
          (memLp_one_iff_integrable.mpr huK_int).exists_hasCompactSupport_eLpNorm_sub_le
            (by simp) hη_ne
        have hg_unif : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
        have hg_tend := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hrOut_tend
          hg_unif
        let K : Set R2 := Metric.closedBall (0 : R2) r + tsupport g
        have hK_cpt : IsCompact K := (isCompact_closedBall 0 r).add hg_cpt
        have hK_lt : volume K < ⊤ := hK_cpt.measure_lt_top
        have hK_vol_pos : 0 < (volume K).toReal + 1 := by
          linarith [ENNReal.toReal_nonneg (a := volume K)]
        have hδ_pos : 0 < ε.toReal / (3 * ((volume K).toReal + 1)) := by positivity
        filter_upwards [Metric.tendstoUniformly_iff.mp hg_tend _ hδ_pos] with n hn
        have hL1_conv : ∀ f : R2 → ℝ, Integrable f volume →
            eLpNorm (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume)
              1 volume ≤ eLpNorm f 1 volume := by
          intro f hf
          have hρ_int : Integrable ((φ n).normed volume) volume := (φ n).integrable_normed
          have hρ_e1 : eLpNorm ((φ n).normed volume) 1 volume = 1 := by
            rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable]
            have hnn : (fun x ↦ ‖(φ n).normed volume x‖ₑ) =
                fun x ↦ ENNReal.ofReal ((φ n).normed volume x) := by
              funext x; rw [← ofReal_norm, Real.norm_of_nonneg ((φ n).nonneg_normed x)]
            rw [hnn, ← ofReal_integral_eq_lintegral_ofReal hρ_int
              (ae_of_all _ (φ n).nonneg_normed), (φ n).integral_normed, ENNReal.ofReal_one]
          have hy := eLpNorm_convolution_le (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := f) (g := (φ n).normed volume)
            (p := 1) hf.aestronglyMeasurable hρ_int.aestronglyMeasurable le_rfl
          have hnorm_L : ‖((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
            have hle : ‖((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
              rw [one_mul]
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ ?_
              simp [norm_mul, mul_comm]
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hle
          calc _ ≤ ‖((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
                  eLpNorm f 1 volume * eLpNorm ((φ n).normed volume) 1 volume := hy
            _ ≤ 1 * eLpNorm f 1 volume * 1 := by rw [hρ_e1]; gcongr
            _ = eLpNorm f 1 volume := by simp
        have hρ_cont_n : Continuous ((φ n).normed volume) :=
          ((φ n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
        have hconv_sub : u_n n - g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
              (φ n).normed volume =
            (uK - g) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume := by
          funext x
          obtain ⟨B, hB⟩ := (φ n).hasCompactSupport_normed.exists_bound_of_continuous hρ_cont_n
          have hi1 : Integrable (fun y ↦ uK y * (φ n).normed volume (x - y)) volume :=
            (huK_int.norm.const_mul B).mono'
              (huK_int.aestronglyMeasurable.mul
                (hρ_cont_n.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hB (x - y)) (norm_nonneg _))
          have hi2 : Integrable (fun y ↦ g y * (φ n).normed volume (x - y)) volume :=
            ((memLp_one_iff_integrable.mp hg_mem).norm.const_mul B).mono'
              (hg_cont.aestronglyMeasurable.mul
                (hρ_cont_n.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (ae_of_all _ fun y ↦ by
                rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hB (x - y)) (norm_nonneg _))
          simp only [Pi.sub_apply, u_n, convolution_def, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rw [show (∫ t, (φ n).normed volume (x - t) * uK t) =
              ∫ t, uK t * (φ n).normed volume (x - t) from
            integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _),
            show (∫ t, (φ n).normed volume (x - t) * g t) =
              ∫ t, g t * (φ n).normed volume (x - t) from
            integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _),
            ← integral_sub hi1 hi2]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
        have hcomm : g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume =
            (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
          funext x
          simp only [convolution_def, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          have := integral_sub_left_eq_self (μ := volume)
            (fun t ↦ (φ n).normed volume t * g (x - t)) x
          refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans this
          simp [mul_comm]
        have hg_conv_sub :
            eLpNorm (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume - g)
              1 volume ≤ ENNReal.ofReal (ε.toReal / 3) := by
          have hsupp : ∀ x ∉ K, (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
              (φ n).normed volume - g) x = 0 := by
            intro x hx
            have hg0 : g x = 0 := by
              refine image_eq_zero_of_notMem_tsupport fun h ↦ hx ?_
              exact ⟨0, Metric.mem_closedBall_self hr.le, x, h, by simp⟩
            have hc0 : ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
              refine image_eq_zero_of_notMem_tsupport fun h ↦ hx ?_
              have hsub := ContDiffBump.tsupport_normed_convolution_subset (μ := volume)
                (ρ := φ n) (g := g) h
              rcases hsub with ⟨a, ha, b, hb, hab⟩
              refine ⟨a, Metric.closedBall_subset_closedBall ?_ ha, b, hb, hab⟩
              change r / (n + 2 : ℝ) ≤ r
              exact div_le_self hr.le (by linarith)
            rw [Pi.sub_apply, hcomm, hc0, hg0, sub_zero]
          have hbound : ∀ x,
              ‖(g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume - g) x‖ ≤
                ε.toReal / (3 * ((volume K).toReal + 1)) := by
            intro x
            rw [Pi.sub_apply, hcomm, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
            exact (hn x).le
          calc eLpNorm (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
                  (φ n).normed volume - g) 1 volume
              = eLpNorm (K.indicator (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
                  (φ n).normed volume - g)) 1 volume :=
                eLpNorm_congr_ae (ae_of_all _ fun x ↦ by
                  by_cases hx : x ∈ K
                  · rw [Set.indicator_of_mem hx]
                  · rw [Set.indicator_of_notMem hx, hsupp x hx])
            _ ≤ ENNReal.ofReal (ε.toReal / (3 * ((volume K).toReal + 1))) * volume K := by
                have hgc_meas : AEStronglyMeasurable
                    (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
                      (φ n).normed volume - g) volume :=
                  (((φ n).hasCompactSupport_normed).contDiff_convolution_right
                    (ContinuousLinearMap.lsmul ℝ ℝ).flip
                    (memLp_one_iff_integrable.mp hg_mem).locallyIntegrable
                    ((φ n).contDiff_normed (n := (⊤ : ℕ∞)))).continuous.aestronglyMeasurable.sub
                    hg_cont.aestronglyMeasurable
                rw [eLpNorm_one_eq_lintegral_eNorm (hgc_meas.indicator hK_cpt.measurableSet)]
                calc _ ≤ ∫⁻ x in K, ENNReal.ofReal (ε.toReal / (3 * ((volume K).toReal + 1))) := by
                      rw [← lintegral_indicator hK_cpt.measurableSet]
                      refine lintegral_mono fun x ↦ ?_
                      by_cases hx : x ∈ K
                      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ofReal_norm]
                        exact ENNReal.ofReal_le_ofReal (hbound x)
                      · simp [Set.indicator_of_notMem hx]
                  _ = _ := by simp
            _ ≤ ENNReal.ofReal (ε.toReal / 3) := by
                have hvol_eq : volume K = ENNReal.ofReal (volume K).toReal :=
                  (ENNReal.ofReal_toReal hK_lt.ne).symm
                conv_lhs => rhs; rw [hvol_eq]
                rw [← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hpos1 : (volume K).toReal + 1 ≠ 0 := hK_vol_pos.ne'
                calc ε.toReal / (3 * ((volume K).toReal + 1)) * (volume K).toReal
                    = (ε.toReal / 3) * ((volume K).toReal / ((volume K).toReal + 1)) := by
                      field_simp
                  _ ≤ (ε.toReal / 3) * 1 := mul_le_mul_of_nonneg_left
                      ((div_le_one hK_vol_pos).mpr (by linarith)) (by linarith)
                  _ = ε.toReal / 3 := mul_one _
        calc eLpNorm (u_n n - uK) 1 volume
            = eLpNorm ((u_n n - g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
                (φ n).normed volume) +
              (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume - g) +
              (g - uK)) 1 volume := by congr 1; funext x; simp [Pi.sub_apply]
          _ ≤ eLpNorm (u_n n - g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
                (φ n).normed volume) 1 volume +
              eLpNorm (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume - g)
                1 volume +
              eLpNorm (g - uK) 1 volume := by
              have hm1 : AEStronglyMeasurable
                  (u_n n - g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
                    (φ n).normed volume) volume :=
                (hu_n_smooth n).continuous.aestronglyMeasurable.sub
                  (((φ n).hasCompactSupport_normed).contDiff_convolution_right
                    (ContinuousLinearMap.lsmul ℝ ℝ).flip
                    (memLp_one_iff_integrable.mp hg_mem).locallyIntegrable
                    ((φ n).contDiff_normed (n := (⊤ : ℕ∞)))).continuous.aestronglyMeasurable
              have hm2 : AEStronglyMeasurable
                  (g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume - g)
                  volume :=
                (((φ n).hasCompactSupport_normed).contDiff_convolution_right
                  (ContinuousLinearMap.lsmul ℝ ℝ).flip
                  (memLp_one_iff_integrable.mp hg_mem).locallyIntegrable
                  ((φ n).contDiff_normed (n := (⊤ : ℕ∞)))).continuous.aestronglyMeasurable.sub
                  hg_cont.aestronglyMeasurable
              have hm3 : AEStronglyMeasurable (g - uK) volume :=
                hg_cont.aestronglyMeasurable.sub huK_int.aestronglyMeasurable
              exact (eLpNorm_add_le (μ := volume) (p := 1) le_rfl).trans
                (add_le_add_left (eLpNorm_add_le (μ := volume) (p := 1) le_rfl) _)
          _ ≤ eLpNorm (uK - g) 1 volume + ENNReal.ofReal (ε.toReal / 3) +
                eLpNorm (uK - g) 1 volume := by
              rw [hconv_sub, eLpNorm_sub_comm g uK]
              gcongr
              exact hL1_conv _ (huK_int.sub (memLp_one_iff_integrable.mp hg_mem))
          _ ≤ η + η + η := add_le_add (add_le_add hg_sub le_rfl) hg_sub
          _ = ENNReal.ofReal ε.toReal := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
          _ = ε := ENNReal.ofReal_toReal htop
    have htend_lp : Tendsto (fun n ↦ (hmem_un n).toLp (u_n n)) atTop (𝓝 (hmem_u.toLp u)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
      filter_upwards [ENNReal.tendsto_nhds_zero.mp htend_uK ε hε] with n hn
      have heq_u : (u_n n - u : R2 → ℝ) =ᵐ[μB] (u_n n - uK) := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hxb
        have hm : x ∈ Metric.closedBall x₀ (2 * r) :=
          Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith)) hxb
        simp [Pi.sub_apply, uK, hm]
      exact (eLpNorm_congr_ae heq_u).le.trans
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn)
    have hu_mem_S : hmem_u.toLp u ∈ S :=
      hS_closed.mem_of_tendsto htend_lp (Eventually.of_forall hun_mem_S)
    -- Unpack membership in `span {f0, f1, f2, f3}`
    rw [Submodule.mem_span_insert] at hu_mem_S
    obtain ⟨α, v₁, hv₁, hEq0⟩ := hu_mem_S
    rw [Submodule.mem_span_insert] at hv₁
    obtain ⟨β, v₂, hv₂, hEq1⟩ := hv₁
    rw [Submodule.mem_span_insert] at hv₂
    obtain ⟨γ, v₃, hv₃, hEq2⟩ := hv₂
    rw [Submodule.mem_span_singleton] at hv₃
    obtain ⟨δ, hEq3⟩ := hv₃
    refine ⟨α, β, γ, δ, ?_⟩
    have htotal : hmem_u.toLp u = α • f0 + β • f1 + γ • f2 + δ • f3 := by
      rw [hEq0, hEq1, hEq2, ← hEq3]; abel
    have htotal_ae : (hmem_u.toLp u : R2 → ℝ) =ᵐ[μB]
        ((α • f0 + β • f1 + γ • f2 + δ • f3 : Lp ℝ 1 μB) : R2 → ℝ) := by
      rw [htotal]
    filter_upwards [hmem_u.coeFn_toLp, htotal_ae,
      Lp.coeFn_add (α • f0 + β • f1 + γ • f2) (δ • f3),
      Lp.coeFn_add (α • f0 + β • f1) (γ • f2),
      Lp.coeFn_add (α • f0) (β • f1),
      Lp.coeFn_smul α f0, Lp.coeFn_smul β f1, Lp.coeFn_smul γ f2, Lp.coeFn_smul δ f3,
      (hmem_poly 1 0 0 0).coeFn_toLp, (hmem_poly 0 1 0 0).coeFn_toLp,
      (hmem_poly 0 0 1 0).coeFn_toLp, (hmem_poly 0 0 0 1).coeFn_toLp] with x hu htot
        h1' h2' h3' hs0 hs1 hs2 hs3 hf0 hf1 hf2 hf3
    rw [← hu, htot, h1', Pi.add_apply, h2', Pi.add_apply, h3', Pi.add_apply,
      hs0, hs1, hs2, hs3]
    simp only [Pi.smul_apply, smul_eq_mul, f0, f1, f2, f3]
    rw [hf0, hf1, hf2, hf3]
    unfold quadKernelPoly
    ring
  -- Step 2: Patch local quadratic polynomials globally via connectedness.
  classical
  have hball_exists : ∀ x ∈ (Ω : Set R2),
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ (Ω : Set R2) := by
    intro x hx
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    refine ⟨ε / 4, by linarith, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hε_sub
  let coeff : R2 → ℝ × ℝ × ℝ × ℝ := fun x ↦
    if hx : x ∈ (Ω : Set R2) then
      let r := (hball_exists x hx).choose
      let h := hlocal x r (hball_exists x hx).choose_spec.1 (hball_exists x hx).choose_spec.2
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose)
    else (0, 0, 0, 0)
  have hcoeff_ae : ∀ x (hx : x ∈ (Ω : Set R2)),
      u =ᵐ[volume.restrict (Metric.ball x (hball_exists x hx).choose)]
        quadKernelPoly (coeff x).1 (coeff x).2.1 (coeff x).2.2.1 (coeff x).2.2.2 := by
    intro x hx
    simp only [coeff, dite_eq_left hx]
    exact (hlocal x (hball_exists x hx).choose
      (hball_exists x hx).choose_spec.1 (hball_exists x hx).choose_spec.2).choose_spec
        |>.choose_spec.choose_spec.choose_spec
  have hcoeff_loc : ∀ x (hx : x ∈ (Ω : Set R2)), ∀ y ∈ (Ω : Set R2),
      y ∈ Metric.ball x (hball_exists x hx).choose → coeff y = coeff x := by
    intro x hx y hy hyb
    let rx := (hball_exists x hx).choose
    let ry := (hball_exists y hy).choose
    have hrx : 0 < rx := (hball_exists x hx).choose_spec.1
    have hry : 0 < ry := (hball_exists y hy).choose_spec.1
    let ρ := min (rx - dist y x) ry
    have hρ : 0 < ρ := lt_min (sub_pos.mpr (Metric.mem_ball.mp hyb)) hry
    have hsub_x : Metric.ball y ρ ⊆ Metric.ball x rx := fun z hz ↦ by
      rw [Metric.mem_ball]
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < ρ + dist y x := by linarith [Metric.mem_ball.mp hz]
        _ ≤ (rx - dist y x) + dist y x := by linarith [min_le_left (rx - dist y x) ry]
        _ = rx := sub_add_cancel rx _
    have hsub_y : Metric.ball y ρ ⊆ Metric.ball y ry :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hae_x := ae_restrict_of_ae_restrict_of_subset hsub_x (hcoeff_ae x hx)
    have hae_y := ae_restrict_of_ae_restrict_of_subset hsub_y (hcoeff_ae y hy)
    have hae_eq : quadKernelPoly (coeff y).1 (coeff y).2.1 (coeff y).2.2.1 (coeff y).2.2.2 =ᵐ[
        volume.restrict (Metric.ball y ρ)]
        quadKernelPoly (coeff x).1 (coeff x).2.1 (coeff x).2.2.1 (coeff x).2.2.2 := by
      filter_upwards [hae_y, hae_x] with z hzy hzx
      exact hzy.symm.trans hzx
    have heq := quadKernelPoly_eq_of_ae_eq_on_ball hρ hae_eq
    rcases heq with ⟨hα, hβ, hγ, hδ⟩
    ext <;> assumption
  obtain ⟨p, hp⟩ := hconn.nonempty
  set c := coeff p
  have hclopen : IsClopen {x : Ω | coeff x.1 = c} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      let rx := (hball_exists x.1 x.2).choose
      have hrx : 0 < rx := (hball_exists x.1 x.2).choose_spec.1
      have hopen : IsOpen ((Subtype.val : Ω → R2) ⁻¹' Metric.ball x.1 rx) :=
        isOpen_ball.preimage continuous_subtype_val
      filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hrx)] with y hy
      change coeff y.1 ≠ c
      rw [hcoeff_loc x.1 x.2 y.1 y.2 hy]
      exact hx
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      let rx := (hball_exists x.1 x.2).choose
      have hrx : 0 < rx := (hball_exists x.1 x.2).choose_spec.1
      have hopen : IsOpen ((Subtype.val : Ω → R2) ⁻¹' Metric.ball x.1 rx) :=
        isOpen_ball.preimage continuous_subtype_val
      filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hrx)] with y hy
      rw [hcoeff_loc x.1 x.2 y.1 y.2 hy]
      exact hx
  have : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hconn
  have hall_const : ∀ x ∈ (Ω : Set R2), coeff x = c := by
    have huniv : {x : Ω | coeff x.1 = c} = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left (by
        intro h; have : (⟨p, hp⟩ : Ω) ∈ (∅ : Set Ω) := h ▸ rfl; exact this)
    intro x hx
    exact show (⟨x, hx⟩ : Ω) ∈ {y : Ω | coeff y.1 = c} from huniv.symm ▸ trivial
  -- Step 3: Cover `Ω` by countably many balls `ball x (r_x)` (Lindelöf in `ℝ²`).
  have hcover : (Ω : Set R2) ⊆ ⋃ x : Ω, Metric.ball x.1 (hball_exists x.1 x.2).choose :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hball_exists x hx).choose_spec.1⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun x : Ω ↦ Metric.ball x.1 (hball_exists x.1 x.2).choose)
      (fun x ↦ isOpen_ball)
  refine ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, ?_⟩
  have hnull_i : ∀ x : Ω,
      volume ((Ω : Set R2) ∩ Metric.ball x.1 (hball_exists x.1 x.2).choose ∩
        {y | u y ≠ quadKernelPoly c.1 c.2.1 c.2.2.1 c.2.2.2 y}) = 0 := by
    intro x
    have hc := hall_const x.1 x.2
    have hlocal_x := hcoeff_ae x.1 x.2
    rw [hc] at hlocal_x
    have hnull := ae_iff.mp hlocal_x
    rw [Measure.restrict_apply'] at hnull
    · refine measure_mono_null (fun y hy ↦ ?_) hnull
      exact ⟨hy.2, hy.1.2⟩
    · exact isOpen_ball.measurableSet
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
  refine measure_mono_null (fun y hy ↦ ?_) (measure_biUnion_null_iff ht_cnt |>.mpr
    (fun x _ ↦ hnull_i x))
  have hyΩ : y ∈ (Ω : Set R2) := hy.2
  have ⟨x, hxt, hyb⟩ := mem_iUnion₂.mp (ht_cov.symm ▸ hcover hyΩ)
  exact mem_iUnion₂.mpr ⟨x, hxt, ⟨hyΩ, hyb⟩, hy.1⟩


end Papers.arxiv_2611_07837
