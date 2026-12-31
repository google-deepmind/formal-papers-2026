/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2608_22122.DeterministicLimit

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Final-Size Comparison, Harmonic Normalization Remark, and Conditional Survival

This module formalizes Section 3.4 (`thm:final_size`, Remark on harmonic-mean threshold
matching) and Section 3.5 (individual conditional infection time, survival probability, and
hazard) of Izyumtseva, KhudaBukhsh, Gomes, and Rempala (`arXiv:2608.22122`):

- Uniqueness `finalPressure_unique` of the nonnegative root of `a = (τ/γ)[1 - r₀ - s₀ G(a)]`.
- Proposition (`thm:final_size`): `finalPressure_le_homogeneous`, `finalRemoved_le_homogeneous`,
  and strict reduction `finalPressure_lt_homogeneous`, `finalRemoved_lt_homogeneous` under
  `𝔼[Λ] = 1` and `μ ≠ δ₁`.
- Section 3.4 Remark: `harmonicSusceptibilityRate`, AM-HM inequality `λ* ≤ 𝔼[Λ]`, divergence of
  `𝔼[1 / Λ]` under a zero atom or `Gamma(α, κ)` with `α ≤ 1`, closed form
  `harmonicSusceptibilityRate (gammaMeasure α κ) = (α - 1) / κ` (`α > 1`), and an explicit
  reversal example (`gammaMeasure 2 2`) where matching `λ*` yields a strictly smaller final size.
- Section 3.5: extended-real `conditionalInfectionTime` in `[0, ∞]`, survival probability
  `ℙ(T > t | Λ = λ) = exp(-λ A(t))`, and conditional hazard `h_λ(t) = τ λ ι(t)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

section FinalSizeComparison

private noncomputable def finalSizeResidual (μ : Measure ℝ) (τ γ s₀ r₀ a : ℝ) : ℝ :=
  τ * (1 - r₀ - s₀ * susceptibilityLaplace μ a) - γ * a

private lemma finalSizeResidual_concave {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hs₀ : 0 ≤ s₀) :
    ConcaveOn ℝ (Ici 0) (finalSizeResidual μ τ γ s₀ r₀) := by
  refine ⟨convex_Ici 0, fun a ha b hb u v hu hv huv ↦ ?_⟩
  have hab0 : 0 ≤ u * a + v * b := add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)
  have hG_conv : susceptibilityLaplace μ (u * a + v * b) ≤
      u * susceptibilityLaplace μ a + v * susceptibilityLaplace μ b := by
    rw [susceptibilityLaplace_def, susceptibilityLaplace_def, susceptibilityLaplace_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_exp_neg_mul hμ ha).const_mul u)
        ((integrable_exp_neg_mul hμ hb).const_mul v)]
    refine integral_mono_ae (integrable_exp_neg_mul hμ hab0)
      (((integrable_exp_neg_mul hμ ha).const_mul u).add
        ((integrable_exp_neg_mul hμ hb).const_mul v)) ?_
    filter_upwards with x
    have hexp := convexOn_exp.2 (mem_univ (-a * x)) (mem_univ (-b * x)) hu hv huv
    have harg : u * (-a * x) + v * (-b * x) = -(u * a + v * b) * x := by ring
    simp only [smul_eq_mul, harg] at hexp
    exact hexp
  simp only [finalSizeResidual, smul_eq_mul]
  have h1 : u * (τ * (1 - r₀) - γ * a) + v * (τ * (1 - r₀) - γ * b) =
      τ * (1 - r₀) - γ * (u * a + v * b) := by
    calc
      u * (τ * (1 - r₀) - γ * a) + v * (τ * (1 - r₀) - γ * b) =
          (u + v) * (τ * (1 - r₀)) - γ * (u * a + v * b) := by ring
      _ = τ * (1 - r₀) - γ * (u * a + v * b) := by rw [huv, one_mul]
  nlinarith [mul_nonneg hτ hs₀]

private lemma finalSizeResidual_pos_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {τ γ s₀ r₀ a₀ a : ℝ} (hτ : 0 < τ) (hs₀ : 0 ≤ s₀)
    (hι₀ : 0 < 1 - s₀ - r₀) (ha₀ : 0 < a₀) (hroot : finalSizeResidual μ τ γ s₀ r₀ a₀ = 0)
    (ha : 0 ≤ a) (hlt : a < a₀) :
    0 < finalSizeResidual μ τ γ s₀ r₀ a := by
  let v : ℝ := a / a₀
  let u : ℝ := 1 - v
  have hv0 : 0 ≤ v := div_nonneg ha ha₀.le
  have hv1 : v < 1 := (div_lt_one ha₀).mpr hlt
  have hu0 : 0 < u := sub_pos.mpr hv1
  have huv : u + v = 1 := sub_add_cancel 1 v
  have ha_eq : u * 0 + v * a₀ = a := by
    simp only [u, v, mul_zero, zero_add]
    exact div_mul_cancel₀ a ha₀.ne'
  have hconc := (finalSizeResidual_concave hμ hτ.le hs₀ (γ := γ) (r₀ := r₀)).2
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha₀.le) hu0.le hv0 huv
  simp only [smul_eq_mul] at hconc
  rw [ha_eq, hroot, mul_zero, add_zero] at hconc
  have hg0 : 0 < finalSizeResidual μ τ γ s₀ r₀ 0 := by
    simp only [finalSizeResidual, susceptibilityLaplace_zero, mul_one, mul_zero, sub_zero]
    nlinarith
  exact lt_of_lt_of_le (mul_pos hu0 hg0) hconc

private lemma finalSizeResidual_neg_of_gt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {τ γ s₀ r₀ a₀ a : ℝ} (hτ : 0 < τ) (hs₀ : 0 ≤ s₀)
    (hι₀ : 0 < 1 - s₀ - r₀) (ha₀ : 0 < a₀) (hroot : finalSizeResidual μ τ γ s₀ r₀ a₀ = 0)
    (hgt : a₀ < a) :
    finalSizeResidual μ τ γ s₀ r₀ a < 0 := by
  have hapos : 0 < a := lt_trans ha₀ hgt
  let v : ℝ := a₀ / a
  let u : ℝ := 1 - v
  have hv0 : 0 < v := div_pos ha₀ hapos
  have hv1 : v < 1 := (div_lt_one hapos).mpr hgt
  have hu0 : 0 < u := sub_pos.mpr hv1
  have huv : u + v = 1 := sub_add_cancel 1 v
  have ha₀_eq : u * 0 + v * a = a₀ := by
    simp only [u, v, mul_zero, zero_add]
    exact div_mul_cancel₀ a₀ hapos.ne'
  have hconc := (finalSizeResidual_concave hμ hτ.le hs₀ (γ := γ) (r₀ := r₀)).2
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hapos.le) hu0.le hv0.le huv
  simp only [smul_eq_mul] at hconc
  rw [ha₀_eq, hroot] at hconc
  have hg0 : 0 < finalSizeResidual μ τ γ s₀ r₀ 0 := by
    simp only [finalSizeResidual, susceptibilityLaplace_zero, mul_one, mul_zero, sub_zero]
    nlinarith
  nlinarith

/-- Uniqueness of the nonnegative root `A_∞` of the final-size equation
`a = (τ / γ) [1 - r₀ - s₀ G(a)]`. -/
theorem finalPressure_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ a : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    (ha : 0 ≤ a)
    (heq : a = (τ / γ) * (1 - r₀ - s₀ * susceptibilityLaplace μ a)) :
    a = finalPressure μ τ γ s₀ r₀ := by
  have hA_pos := (finalPressure_pos_and_le hμ hm1 hτ hγ hs₀ hι₀).1
  have hA_eq := finalPressure_eq hμ hm1 hτ hγ hs₀ hι₀
  have hroot_A : finalSizeResidual μ τ γ s₀ r₀ (finalPressure μ τ γ s₀ r₀) = 0 := by
    simp only [finalSizeResidual]
    field_simp [hγ.ne'] at hA_eq ⊢
    linarith
  have hroot_a : finalSizeResidual μ τ γ s₀ r₀ a = 0 := by
    simp only [finalSizeResidual]
    field_simp [hγ.ne'] at heq ⊢
    linarith
  rcases lt_trichotomy a (finalPressure μ τ γ s₀ r₀) with hlt | rfl | hgt
  · linarith [finalSizeResidual_pos_of_lt hμ hτ hs₀.le hι₀ hA_pos hroot_A ha hlt]
  · rfl
  · linarith [finalSizeResidual_neg_of_gt hμ hτ hs₀.le hι₀ hA_pos hroot_A hgt]

/-- Jensen's lower bound `G(a) ≥ exp (-a)` when `𝔼[Λ] = 1` and `a ≥ 0`. -/
theorem susceptibilityLaplace_ge_exp_neg_of_mean_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) ≤ susceptibilityLaplace μ a := by
  have hint_lin : Integrable (fun x : ℝ ↦ Real.exp (-a) * (1 - a * (x - 1))) μ :=
    ((integrable_const (1 : ℝ)).sub ((hm1.sub (integrable_const 1)).const_mul a)).const_mul _
  have hsub1 : ∫ x : ℝ, (1 - a * (x - 1)) ∂μ =
      (∫ _ : ℝ, (1 : ℝ) ∂μ) - ∫ x : ℝ, a * (x - 1) ∂μ :=
    integral_sub (integrable_const (1 : ℝ)) ((hm1.sub (integrable_const 1)).const_mul a)
  have hsub2 : ∫ x : ℝ, (x - 1) ∂μ = (∫ x : ℝ, x ∂μ) - ∫ _ : ℝ, (1 : ℝ) ∂μ :=
    integral_sub hm1 (integrable_const (1 : ℝ))
  have hcalc : ∫ x : ℝ, Real.exp (-a) * (1 - a * (x - 1)) ∂μ = Real.exp (-a) := by
    rw [integral_const_mul, hsub1, integral_const_mul, hsub2]
    simp [hmean]
  rw [← hcalc]
  refine integral_mono_ae hint_lin (integrable_exp_neg_mul hμ ha) ?_
  filter_upwards with x
  have h1 := Real.add_one_le_exp (-a * (x - 1))
  have hexp : Real.exp (-a) * Real.exp (-a * (x - 1)) = Real.exp (-a * x) := by
    rw [← Real.exp_add]
    ring_nf
  nlinarith [Real.exp_pos (-a)]

/-- Strict Jensen inequality `G(a) > exp (-a)` for `a > 0` when `𝔼[Λ] = 1` and `μ ≠ δ₁`. -/
theorem susceptibilityLaplace_gt_exp_neg_of_ne_dirac_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    (hne : μ ≠ Measure.dirac 1) {a : ℝ} (ha : 0 < a) :
    Real.exp (-a) < susceptibilityLaplace μ a := by
  have hge := susceptibilityLaplace_ge_exp_neg_of_mean_one hμ hm1 hmean ha.le
  refine lt_of_le_of_ne hge fun heq ↦ hne ?_
  let h : ℝ → ℝ := fun x ↦ Real.exp (-a * x) - Real.exp (-a) * (1 - a * (x - 1))
  have hh_int : Integrable h μ :=
    (integrable_exp_neg_mul hμ ha.le).sub
      (((integrable_const (1 : ℝ)).sub ((hm1.sub (integrable_const 1)).const_mul a)).const_mul _)
  have hh_nn : ∀ x : ℝ, 0 ≤ h x := by
    intro x
    have h1 := Real.add_one_le_exp (-a * (x - 1))
    have hexp : Real.exp (-a) * Real.exp (-a * (x - 1)) = Real.exp (-a * x) := by
      rw [← Real.exp_add]
      ring_nf
    dsimp only [h]
    nlinarith [Real.exp_pos (-a)]
  have hsub1 : ∫ x : ℝ, (1 - a * (x - 1)) ∂μ =
      (∫ _ : ℝ, (1 : ℝ) ∂μ) - ∫ x : ℝ, a * (x - 1) ∂μ :=
    integral_sub (integrable_const (1 : ℝ)) ((hm1.sub (integrable_const 1)).const_mul a)
  have hsub2 : ∫ x : ℝ, (x - 1) ∂μ = (∫ x : ℝ, x ∂μ) - ∫ _ : ℝ, (1 : ℝ) ∂μ :=
    integral_sub hm1 (integrable_const (1 : ℝ))
  have hh_sub : ∫ x, h x ∂μ = (∫ x, Real.exp (-a * x) ∂μ) -
      ∫ x, Real.exp (-a) * (1 - a * (x - 1)) ∂μ :=
    integral_sub (integrable_exp_neg_mul hμ ha.le)
      (((integrable_const (1 : ℝ)).sub ((hm1.sub (integrable_const 1)).const_mul a)).const_mul _)
  have hh_zero : ∫ x, h x ∂μ = 0 := by
    rw [hh_sub, ← susceptibilityLaplace_def, ← heq, integral_const_mul, hsub1,
      integral_const_mul, hsub2]
    simp [hmean]
  have hae : ∀ᵐ x ∂μ, h x = 0 :=
    (integral_eq_zero_iff_of_nonneg hh_nn hh_int).mp hh_zero
  have hsub : ({1}ᶜ : Set ℝ) ⊆ {x | h x ≠ 0} := by
    intro x hx hmem
    rw [mem_compl_iff, mem_singleton_iff] at hx
    have harg : -a * (x - 1) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha.ne') (sub_ne_zero.mpr hx)
    have h1 := Real.add_one_lt_exp harg
    have hexp : Real.exp (-a) * Real.exp (-a * (x - 1)) = Real.exp (-a * x) := by
      rw [← Real.exp_add]
      ring_nf
    have hpos : 0 < h x := by
      dsimp only [h]
      nlinarith [Real.exp_pos (-a)]
    exact hpos.ne' hmem
  have hnull : μ ({1}ᶜ) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  ext s hs
  by_cases h1 : (1 : ℝ) ∈ s
  · have hcompl : μ (sᶜ) = 0 :=
      measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr h1)) hnull
    have hsum := measure_add_measure_compl (μ := μ) hs
    rw [measure_univ, hcompl, add_zero] at hsum
    simp [Measure.dirac_apply_of_mem h1, hsum]
  · have hsub' : μ s = 0 := measure_mono_null (subset_compl_singleton_iff.mpr h1) hnull
    simp [Measure.dirac_apply, h1, hsub']

/-- Trajectory comparison `A(t) ≤ A^hom(t)` for all `t ≥ 0` when `𝔼[Λ] = 1`
(Proof of `thm:final_size`). -/
theorem detPressure_le_homogeneous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    detPressure μ τ γ s₀ r₀ t ≤ detPressure (Measure.dirac 1) τ γ s₀ r₀ t := by
  have hμ_hom : (Measure.dirac (1 : ℝ)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hm1_hom : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by norm_num)
  by_cases ht0 : t = 0
  · subst ht0
    simp [detPressure_zero hμ hm1 hτ hγ hs₀ r₀, detPressure_zero hμ_hom hm1_hom hτ hγ hs₀ r₀]
  · have hv := lipschitzWith_pressureVectorField hμ_hom hm1_hom hτ hγ hs₀ r₀
    exact ODE.ode_comparison_le_of_le (NNReal.coe_nonneg _)
      ((continuousOn_detPressure hμ hm1 hτ hγ hs₀).mono Icc_subset_Ici_self)
      ((continuousOn_detPressure hμ_hom hm1_hom hτ hγ hs₀).mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivAt_detPressure hμ hm1 hτ hγ hs₀ hinit hs.1)
      (fun s hs ↦ hasDerivAt_detPressure hμ_hom hm1_hom hτ hγ hs₀ hinit hs.1)
      (fun _ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        have hlip := hv.dist_le_mul y₁ y₂
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
        exact hlip)
      (fun s hs ↦ by
        have hnn := detPressure_nonneg hμ hm1 hτ hγ hs₀ hinit hs.1.le
        have hdirac : susceptibilityLaplace (Measure.dirac 1) (detPressure μ τ γ s₀ r₀ s) =
            Real.exp (-detPressure μ τ γ s₀ r₀ s) := by
          rw [susceptibilityLaplace_def, integral_dirac]
          simp
        rw [pressureVectorField_def, max_eq_left hnn, hdirac]
        have hj := susceptibilityLaplace_ge_exp_neg_of_mean_one hμ hm1 hmean hnn
        nlinarith [mul_nonneg hτ hs₀])
      (fun s hs ↦ by
        have hnn := detPressure_nonneg hμ_hom hm1_hom hτ hγ hs₀ hinit hs.1.le
        rw [pressureVectorField_def, max_eq_left hnn])
      (by simp [detPressure_zero hμ hm1 hτ hγ hs₀ r₀, detPressure_zero hμ_hom hm1_hom hτ hγ hs₀ r₀])
      t ⟨ht, le_rfl⟩

/-- Proposition (`thm:final_size`), weak part: `A_∞ ≤ A_∞^hom` when `𝔼[Λ] = 1`. -/
theorem finalPressure_le_homogeneous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    finalPressure μ τ γ s₀ r₀ ≤ finalPressure (Measure.dirac 1) τ γ s₀ r₀ := by
  have hμ_hom : (Measure.dirac (1 : ℝ)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hm1_hom : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by norm_num)
  have hlim1 := tendsto_detPressure_atTop hμ hm1 hτ hγ hs₀ hι₀
  have hlim2 := tendsto_detPressure_atTop hμ_hom hm1_hom hτ hγ hs₀ hι₀
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact detPressure_le_homogeneous hμ hm1 hmean hτ.le hγ.le hs₀.le (by linarith) ht

/-- Proposition (`thm:final_size`), weak removed proportion inequality: `r_∞ ≤ r_∞^hom`. -/
theorem finalRemoved_le_homogeneous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    finalRemoved μ τ γ s₀ r₀ ≤ finalRemoved (Measure.dirac 1) τ γ s₀ r₀ := by
  have hle := finalPressure_le_homogeneous hμ hm1 hmean hτ hγ hs₀ hι₀
  rw [finalRemoved_def, finalRemoved_def]
  nlinarith [div_pos hγ hτ]

/-- Proposition (`thm:final_size`), strict part: if `μ ≠ δ₁` and `ι₀ > 0`, then
`A_∞ < A_∞^hom`. -/
theorem finalPressure_lt_homogeneous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    (hne : μ ≠ Measure.dirac 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    finalPressure μ τ γ s₀ r₀ < finalPressure (Measure.dirac 1) τ γ s₀ r₀ := by
  have hμ_hom : (Measure.dirac (1 : ℝ)) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hm1_hom : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by norm_num)
  let A_het := finalPressure μ τ γ s₀ r₀
  let A_hom := finalPressure (Measure.dirac 1) τ γ s₀ r₀
  have hA_het_pos : 0 < A_het := (finalPressure_pos_and_le hμ hm1 hτ hγ hs₀ hι₀).1
  have hA_hom_pos : 0 < A_hom := (finalPressure_pos_and_le hμ_hom hm1_hom hτ hγ hs₀ hι₀).1
  have hA_het_eq := finalPressure_eq hμ hm1 hτ hγ hs₀ hι₀
  have hA_hom_eq := finalPressure_eq hμ_hom hm1_hom hτ hγ hs₀ hι₀
  have hroot_hom : finalSizeResidual (Measure.dirac 1) τ γ s₀ r₀ A_hom = 0 := by
    simp only [finalSizeResidual]
    field_simp [hγ.ne'] at hA_hom_eq ⊢
    linarith
  have hstrict_G := susceptibilityLaplace_gt_exp_neg_of_ne_dirac_one hμ hm1 hmean hne hA_het_pos
  have hres_pos : 0 < finalSizeResidual (Measure.dirac 1) τ γ s₀ r₀ A_het := by
    have hL : susceptibilityLaplace (Measure.dirac 1) A_het = Real.exp (-A_het) := by
      rw [susceptibilityLaplace_def, integral_dirac]
      simp
    simp only [finalSizeResidual, hL]
    have hhet0 : τ * (1 - r₀ - s₀ * susceptibilityLaplace μ A_het) - γ * A_het = 0 := by
      field_simp [hγ.ne'] at hA_het_eq ⊢
      linarith
    nlinarith [mul_pos hτ hs₀]
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hres_eq : finalSizeResidual (Measure.dirac 1) τ γ s₀ r₀ A_het =
        finalSizeResidual (Measure.dirac 1) τ γ s₀ r₀ A_hom := by
      dsimp only [A_het, A_hom]
      rw [heq]
    rw [hres_eq, hroot_hom] at hres_pos
    exact lt_irrefl 0 hres_pos
  · dsimp only [A_het, A_hom] at hres_pos hgt
    exact not_lt_of_gt
      (finalSizeResidual_neg_of_gt hμ_hom hτ hs₀.le hι₀ hA_hom_pos hroot_hom hgt) hres_pos

/-- Proposition (`thm:final_size`), strict removed proportion inequality: `r_∞ < r_∞^hom`. -/
theorem finalRemoved_lt_homogeneous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ) (hmean : ∫ x, x ∂μ = 1)
    (hne : μ ≠ Measure.dirac 1)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀) :
    finalRemoved μ τ γ s₀ r₀ < finalRemoved (Measure.dirac 1) τ γ s₀ r₀ := by
  have hlt := finalPressure_lt_homogeneous hμ hm1 hmean hne hτ hγ hs₀ hι₀
  rw [finalRemoved_def, finalRemoved_def]
  nlinarith [div_pos hγ hτ]

end FinalSizeComparison

section RemarkAndSurvival

/-- The Section 3.4 Remark takes the inverse moment in the extended sense. -/
@[expose] noncomputable def harmonicSusceptibilityRate (μ : Measure ℝ) : ℝ :=
  ((∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂μ)⁻¹).toReal

/-- Unfolding uses the extended inverse in both places. -/
theorem harmonicSusceptibilityRate_def (μ : Measure ℝ) :
    harmonicSusceptibilityRate μ = ((∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂μ)⁻¹).toReal :=
  rfl

/-- On strictly positive marks a.e. the ordinary real formula agrees. -/
theorem harmonicSusceptibilityRate_eq_of_ae_pos {μ : Measure ℝ} (h : ∀ᵐ x ∂μ, 0 < x) :
    harmonicSusceptibilityRate μ = (∫ x : ℝ, x⁻¹ ∂μ)⁻¹ := by
  have he : (∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂μ) =
      ∫⁻ x : ℝ, ENNReal.ofReal x⁻¹ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx using (ENNReal.ofReal_inv_of_pos hx).symm
  have hn : (0 : ℝ → ℝ) ≤ᵐ[μ] fun x ↦ x⁻¹ := h.mono fun _ hx ↦ (inv_pos.mpr hx).le
  rw [harmonicSusceptibilityRate, he,
    integral_eq_lintegral_of_nonneg_ae hn (by fun_prop), ENNReal.toReal_inv]

/-- AM-HM inequality `λ* = (𝔼[1 / Λ])⁻¹ ≤ 𝔼[Λ]` for a.e. positive susceptibility marks. -/
theorem harmonicSusceptibilityRate_le_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hm1 : Integrable id μ) (hinv : Integrable (fun x : ℝ ↦ x⁻¹) μ) :
    harmonicSusceptibilityRate μ ≤ ∫ x, x ∂μ := by
  have hmean_pos : 0 < ∫ x, x ∂μ := by
    by_contra! hle0
    have h0 : ∫ x, x ∂μ = 0 :=
      le_antisymm hle0 (integral_nonneg_of_ae (hpos.mono fun x hx ↦ hx.le))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun x hx ↦ hx.le) hm1).mp h0
    obtain ⟨x, hx1, hx2⟩ := (hpos.and hae0).exists
    exact hx1.ne' hx2
  have hinv_pos : 0 < ∫ x : ℝ, x⁻¹ ∂μ := by
    by_contra! hle0
    have h0 : ∫ x : ℝ, x⁻¹ ∂μ = 0 :=
      le_antisymm hle0 (integral_nonneg_of_ae (hpos.mono fun x hx ↦ (inv_pos.mpr hx).le))
    have hae0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun x hx ↦ (inv_pos.mpr hx).le) hinv).mp h0
    obtain ⟨x, hx1, hx2⟩ := (hpos.and hae0).exists
    exact (inv_pos.mpr hx1).ne' hx2
  have hinv_le : (∫ x, x ∂μ)⁻¹ ≤ ∫ x : ℝ, x⁻¹ ∂μ := by
    have hprod : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, x ∂μ) + 2 * t + (∫ x : ℝ, x⁻¹ ∂μ) := by
      intro t
      have hadd1 : ∫ x : ℝ, (t ^ 2 * x + 2 * t + x⁻¹) ∂μ =
          (∫ x : ℝ, (t ^ 2 * x + 2 * t) ∂μ) + ∫ x : ℝ, x⁻¹ ∂μ :=
        integral_add ((hm1.const_mul (t ^ 2)).add (integrable_const (2 * t))) hinv
      have hadd2 : ∫ x : ℝ, (t ^ 2 * x + 2 * t) ∂μ =
          (∫ x : ℝ, t ^ 2 * x ∂μ) + ∫ _ : ℝ, (2 * t) ∂μ :=
        integral_add (hm1.const_mul (t ^ 2)) (integrable_const (2 * t))
      have hquad : ∫ x : ℝ, (t ^ 2 * x + 2 * t + x⁻¹) ∂μ =
          t ^ 2 * (∫ x, x ∂μ) + 2 * t + (∫ x : ℝ, x⁻¹ ∂μ) := by
        rw [hadd1, hadd2, integral_const_mul]
        simp
      rw [← hquad]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos] with x hx
      have hsq : 0 ≤ (t * x + 1) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
      have hid : t ^ 2 * x + 2 * t + x⁻¹ = (t * x + 1) ^ 2 / x := by
        field_simp [hx.ne']
        ring
      rw [hid]
      exact hsq
    have heval := hprod (-(∫ x, x ∂μ)⁻¹)
    have hsimp : (-(∫ x, x ∂μ)⁻¹) ^ 2 * (∫ x, x ∂μ) + 2 * (-(∫ x, x ∂μ)⁻¹) +
        (∫ x : ℝ, x⁻¹ ∂μ) = (∫ x : ℝ, x⁻¹ ∂μ) - (∫ x, x ∂μ)⁻¹ := by
      field_simp [hmean_pos.ne']
      ring
    rw [hsimp] at heval
    linarith
  rw [harmonicSusceptibilityRate_eq_of_ae_pos hpos]
  exact (inv_le_comm₀ hinv_pos hmean_pos).mpr hinv_le

/-- Remark (`main.tex:738, 760-763`): when `ℙ(Λ = 0) > 0`, the extended-real expectation
`𝔼[1 / Λ] = ∫⁻ x, (ENNReal.ofReal x)⁻¹ ∂μ` equals `∞`. -/
theorem lintegral_inv_eq_top_of_singleton_zero_pos {μ : Measure ℝ} (h0 : 0 < μ {0}) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂μ) = ⊤ := by
  have hge : ⊤ ≤ ∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂μ := by
    calc
      ⊤ = ⊤ * μ {0} := (ENNReal.top_mul h0.ne').symm
      _ = ∫⁻ _ in ({0} : Set ℝ), (⊤ : ℝ≥0∞) ∂μ := by rw [setLIntegral_const]
      _ = ∫⁻ x in ({0} : Set ℝ), (ENNReal.ofReal x)⁻¹ ∂μ :=
        setLIntegral_congr_fun (measurableSet_singleton 0) fun x hx ↦ by
          rw [mem_singleton_iff.mp hx, ENNReal.ofReal_zero, ENNReal.inv_zero]
      _ ≤ ∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂μ := setLIntegral_le_lintegral _ _
  exact top_unique hge

/-- The rate vanishes if zero has positive probability (main.tex:760–764). -/
theorem harmonicSusceptibilityRate_eq_zero_of_singleton_zero_pos {μ : Measure ℝ}
    (h0 : 0 < μ {0}) : harmonicSusceptibilityRate μ = 0 := by
  simp [harmonicSusceptibilityRate, lintegral_inv_eq_top_of_singleton_zero_pos h0]

/-- Remark (`main.tex:764-766`): for `Λ ~ Gamma(α, κ)` with `0 < α ≤ 1`, `1 / Λ` is not
integrable. -/
theorem not_integrable_inv_gammaMeasure_of_le_one {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hκ : 0 < κ) :
    ¬ Integrable (fun x : ℝ ↦ x⁻¹) (gammaMeasure α κ) := by
  have hiff := integrable_inv_pow_gammaMeasure_iff hα0 hκ 1
  simp only [pow_one, Nat.cast_one] at hiff
  rw [hiff]
  linarith

/-- Remark (`main.tex:764-766`): for `Λ ~ Gamma(α, κ)` with `0 < α ≤ 1`,
`𝔼[1 / Λ] = ∫⁻ x, (ENNReal.ofReal x)⁻¹ ∂(gammaMeasure α κ) = ∞`. -/
theorem lintegral_inv_gammaMeasure_eq_top_of_le_one {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hκ : 0 < κ) :
    (∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂(gammaMeasure α κ)) = ⊤ := by
  by_contra hne
  have hlt : (∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂(gammaMeasure α κ)) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hle : (∫⁻ x : ℝ, ENNReal.ofReal (x⁻¹) ∂(gammaMeasure α κ)) ≤
      ∫⁻ x : ℝ, (ENNReal.ofReal x)⁻¹ ∂(gammaMeasure α κ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos_gammaMeasure α κ] with x hx
    rw [ENNReal.ofReal_inv_of_pos hx]
  have hint : Integrable (fun x : ℝ ↦ x⁻¹) (gammaMeasure α κ) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (by filter_upwards [ae_pos_gammaMeasure α κ] with x hx; exact inv_nonneg.mpr hx.le)]
    exact hle.trans_lt hlt
  exact not_integrable_inv_gammaMeasure_of_le_one hα0 hα1 hκ hint

/-- Closed-form harmonic mean rate `λ* = (α - 1) / κ` for `Gamma(α, κ)` when `α > 1`. -/
theorem harmonicSusceptibilityRate_gammaMeasure {α κ : ℝ} (hα : 1 < α) (hκ : 0 < κ) :
    harmonicSusceptibilityRate (gammaMeasure α κ) = (α - 1) / κ := by
  have hint : ∫ x : ℝ, x⁻¹ ∂(gammaMeasure α κ) = κ / (α - 1) := by
    have hpow := integral_inv_pow_gammaMeasure hκ 1 (by simpa using hα)
    simp only [pow_one, Nat.cast_one] at hpow
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hgamma : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
      have hadd := Real.Gamma_add_one hα1.ne'
      rwa [sub_add_cancel] at hadd
    have hgpos : Real.Gamma (α - 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
    calc
      ∫ x : ℝ, x⁻¹ ∂(gammaMeasure α κ) = κ * Real.Gamma (α - 1) / Real.Gamma α := hpow
      _ = κ * Real.Gamma (α - 1) / ((α - 1) * Real.Gamma (α - 1)) := by rw [hgamma]
      _ = κ / (α - 1) := by field_simp [hgpos, hα1.ne']
  rw [harmonicSusceptibilityRate_eq_of_ae_pos (ae_pos_gammaMeasure α κ), hint, inv_div]

/-- Remark (`main.tex:756-760`): Matching the mean Sellke threshold (`λ* = (𝔼[1 / Λ])⁻¹`) rather
than the mean susceptibility `𝔼[Λ]` can reverse Proposition `thm:final_size`. Specifically, for
`Λ ~ Gamma(2, 2)` (`𝔼[Λ] = 1`, `λ* = 1/2`), `τ = γ = 1`, `s₀ = 9/10`, `r₀ = 0`, the
harmonic-mean homogeneous model satisfies `A_∞^harm < A_∞^het` and `r_∞^harm < r_∞^het`. -/
theorem exists_finalRemoved_lt_heterogeneous_of_harmonic :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Iio 0) = 0 ∧ Integrable id μ ∧ (∫ x, x ∂μ = 1) ∧
      ∃ (τ γ s₀ r₀ : ℝ), 0 < τ ∧ 0 < γ ∧ 0 < s₀ ∧ 0 < 1 - s₀ - r₀ ∧
        finalPressure (Measure.dirac (harmonicSusceptibilityRate μ)) τ γ s₀ r₀ <
          finalPressure μ τ γ s₀ r₀ ∧
        finalRemoved (Measure.dirac (harmonicSusceptibilityRate μ)) τ γ s₀ r₀ <
          finalRemoved μ τ γ s₀ r₀ := by
  let μ : Measure ℝ := gammaMeasure 2 2
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure two_pos two_pos
  have hμ : μ (Iio 0) = 0 :=
    measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx)) (ae_iff.mp (ae_pos_gammaMeasure 2 2))
  have hm1 : Integrable id μ := by
    convert integrable_pow_gammaMeasure two_pos two_pos 1 using 1
    ext x
    simp
  have hmean : ∫ x, x ∂μ = 1 := by
    simp [μ, integral_id_gammaMeasure two_pos two_pos]
  have hharm : harmonicSusceptibilityRate μ = 1 / 2 := by
    rw [harmonicSusceptibilityRate_gammaMeasure (by norm_num) two_pos]
    norm_num
  let τ : ℝ := 1
  let γ : ℝ := 1
  let s₀ : ℝ := 9 / 10
  let r₀ : ℝ := 0
  have hτ : 0 < τ := one_pos
  have hγ : 0 < γ := one_pos
  have hs₀ : 0 < s₀ := by norm_num
  have hι₀ : 0 < 1 - s₀ - r₀ := by norm_num
  let μ_harm : Measure ℝ := Measure.dirac (harmonicSusceptibilityRate μ)
  have hμ_harm : μ_harm (Iio 0) = 0 := by
    dsimp only [μ_harm]
    rw [hharm, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hm1_harm : Integrable id μ_harm := integrable_dirac (by norm_num)
  have hG_het : susceptibilityLaplace μ (1 / 5) = 100 / 121 := by
    rw [susceptibilityLaplace_eq_mgf_neg, mgf_id_gammaMeasure two_pos two_pos (by norm_num)]
    norm_num
  have hres_het_pos : 0 < finalSizeResidual μ τ γ s₀ r₀ (1 / 5) := by
    rw [finalSizeResidual, hG_het]
    norm_num [τ, γ, s₀, r₀]
  have hA_het_pos := (finalPressure_pos_and_le hμ hm1 hτ hγ hs₀ hι₀).1
  have hA_het_eq := finalPressure_eq hμ hm1 hτ hγ hs₀ hι₀
  have hroot_het : finalSizeResidual μ τ γ s₀ r₀ (finalPressure μ τ γ s₀ r₀) = 0 := by
    simp only [finalSizeResidual]
    field_simp [hγ.ne'] at hA_het_eq ⊢
    linarith
  have hlt_het : (1 / 5 : ℝ) < finalPressure μ τ γ s₀ r₀ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq] at hres_het_pos
      exact lt_irrefl 0 (hres_het_pos.trans_eq hroot_het)
    · exact absurd hres_het_pos
        (not_lt_of_gt (finalSizeResidual_neg_of_gt hμ hτ hs₀.le hι₀ hA_het_pos hroot_het hgt))
  have hG_harm : susceptibilityLaplace μ_harm (1 / 5) = Real.exp (-(1 / 10 : ℝ)) := by
    simp only [μ_harm, hharm, susceptibilityLaplace_def, integral_dirac]
    congr 1
    ring
  have hres_harm_neg : finalSizeResidual μ_harm τ γ s₀ r₀ (1 / 5) < 0 := by
    have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    rw [finalSizeResidual, hG_harm]
    nlinarith [show (0 : ℝ) < s₀ * τ by norm_num [s₀, τ]]
  have hA_harm_pos := (finalPressure_pos_and_le hμ_harm hm1_harm hτ hγ hs₀ hι₀).1
  have hA_harm_eq := finalPressure_eq hμ_harm hm1_harm hτ hγ hs₀ hι₀
  have hroot_harm : finalSizeResidual μ_harm τ γ s₀ r₀ (finalPressure μ_harm τ γ s₀ r₀) = 0 := by
    simp only [finalSizeResidual]
    field_simp [hγ.ne'] at hA_harm_eq ⊢
    linarith
  have hlt_harm : finalPressure μ_harm τ γ s₀ r₀ < (1 / 5 : ℝ) := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hres_harm_neg
      exact lt_irrefl 0 (hroot_harm.symm.trans_lt hres_harm_neg)
    · exact absurd hres_harm_neg
        (not_lt_of_gt (finalSizeResidual_pos_of_lt hμ_harm hτ hs₀.le hι₀ hA_harm_pos hroot_harm
          (by norm_num) hlt))
  have hA_lt : finalPressure μ_harm τ γ s₀ r₀ < finalPressure μ τ γ s₀ r₀ :=
    lt_trans hlt_harm hlt_het
  have hr_lt : finalRemoved μ_harm τ γ s₀ r₀ < finalRemoved μ τ γ s₀ r₀ := by
    rw [finalRemoved_def, finalRemoved_def]
    nlinarith [div_pos hγ hτ]
  exact ⟨μ, hprob, hμ, hm1, hmean, τ, γ, s₀, r₀, hτ, hγ, hs₀, hι₀, hA_lt, hr_lt⟩

/-- Section 3.5: Individual limiting infection time
`T(ω) = inf {t ≥ 0 | A(t) ≥ Q(ω)}` taking values in `[0, ∞]`, returning `⊤` when `Q(ω) > A_∞`
(including completely resistant individuals with `Q(ω) = ⊤`). -/
@[expose] noncomputable def conditionalInfectionTime {Ω : Type*} (μ : Measure ℝ)
    (τ γ s₀ r₀ : ℝ) (Q : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ Q ω ≤ ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t)})

/-- Definitional unfolding of `conditionalInfectionTime`. -/
theorem conditionalInfectionTime_def {Ω : Type*} (μ : Measure ℝ) (τ γ s₀ r₀ : ℝ)
    (Q : Ω → ℝ≥0∞) (ω : Ω) :
    conditionalInfectionTime μ τ γ s₀ r₀ Q ω =
      sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧
        Q ω ≤ ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t)}) :=
  rfl

/-- Exact threshold characterization `{T > t} = {Q > A(t)}` for all `t ≥ 0`. -/
theorem ofReal_lt_conditionalInfectionTime_iff {Ω : Type*} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    (Q : Ω → ℝ≥0∞) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < conditionalInfectionTime μ τ γ s₀ r₀ Q ω ↔
      ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t) < Q ω := by
  have hinit : s₀ + r₀ ≤ 1 := by linarith
  let A := detPressure μ τ γ s₀ r₀
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ Q ω ≤ ENNReal.ofReal (A s)}
  rw [conditionalInfectionTime_def]
  change ENNReal.ofReal t < sInf (ENNReal.ofReal '' S) ↔ ENNReal.ofReal (A t) < Q ω
  constructor
  · intro hlt
    by_contra! hle
    have hsInf : sInf (ENNReal.ofReal '' S) ≤ ENNReal.ofReal t := sInf_le ⟨t, ⟨ht, hle⟩, rfl⟩
    exact (not_lt_of_ge hsInf) hlt
  · intro hlt
    rcases S.eq_empty_or_nonempty with hS | ⟨s₀', hs₀'⟩
    · rw [hS, Set.image_empty, sInf_empty]
      exact ENNReal.ofReal_lt_top
    · have hQ_ne_top : Q ω ≠ ⊤ := (hs₀'.2.trans_lt ENNReal.ofReal_lt_top).ne
      let q : ℝ := (Q ω).toReal
      have hq_eq : ENNReal.ofReal q = Q ω := ENNReal.ofReal_toReal hQ_ne_top
      have hAt_nn : 0 ≤ A t := detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht
      have hAt_lt_q : A t < q := by
        rw [← hq_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hAt_nn] at hlt
        exact hlt
      have hcont : ContinuousWithinAt A (Ici 0) t :=
        continuousOn_detPressure hμ hm1 hτ.le hγ hs₀.le t ht
      obtain ⟨δ, hδ, hA_δ⟩ :=
        Metric.continuousWithinAt_iff.mp hcont (q - A t) (sub_pos.mpr hAt_lt_q)
      let t' : ℝ := t + δ / 2
      have ht_lt_t' : t < t' := lt_add_of_pos_right t (half_pos hδ)
      have ht'_nn : 0 ≤ t' := ht.trans ht_lt_t'.le
      have hAt'_lt_q : A t' < q := by
        have hdist : dist t' t < δ := by
          dsimp only [t']
          rw [Real.dist_eq, abs_of_pos (by linarith [half_pos hδ])]
          linarith
        have hAdiff := hA_δ ht'_nn hdist
        rw [Real.dist_eq, abs_lt] at hAdiff
        linarith
      have hmono := (strictMonoOn_detPressure hμ hm1 hτ hγ hs₀ hι₀).monotoneOn
      have ht'_le_sInf : ENNReal.ofReal t' ≤ sInf (ENNReal.ofReal '' S) := by
        refine le_sInf ?_
        rintro _ ⟨s, hs, rfl⟩
        have hq_le_As : q ≤ A s := by
          have hs_nn : 0 ≤ A s := detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit hs.1
          have hq_le := hs.2
          rw [← hq_eq] at hq_le
          exact (ENNReal.ofReal_le_ofReal_iff hs_nn).mp hq_le
        have ht'_lt_s : t' < s := by
          by_contra! hle
          have hAs_le := hmono hs.1 ht'_nn hle
          linarith
        exact ENNReal.ofReal_le_ofReal ht'_lt_s.le
      have ht_lt_ofReal : ENNReal.ofReal t < ENNReal.ofReal t' :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht ht_lt_t')).mpr ht_lt_t'
      exact lt_of_lt_of_le ht_lt_ofReal ht'_le_sInf

/-- An individual with threshold `Q(ω) > A_∞` is never infected (`T(ω) = ⊤`). -/
theorem conditionalInfectionTime_eq_top_of_gt_finalPressure {Ω : Type*} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    (Q : Ω → ℝ≥0∞) (ω : Ω)
    (hQ : ENNReal.ofReal (finalPressure μ τ γ s₀ r₀) < Q ω) :
    conditionalInfectionTime μ τ γ s₀ r₀ Q ω = ⊤ := by
  have hbdd : BddAbove (detPressure μ τ γ s₀ r₀ '' Ici 0) := by
    refine ⟨τ * (1 - r₀) / γ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact detPressure_le hμ hm1 hτ.le hγ hs₀.le (by linarith) ht
  have hempty : {t : ℝ | 0 ≤ t ∧ Q ω ≤ ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t)} = ∅ := by
    ext t
    simp only [mem_empty_iff_false, iff_false, mem_ofPred_eq, not_and, not_le]
    intro ht
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ht, rfl⟩)) hQ
  rw [conditionalInfectionTime_def, hempty, Set.image_empty, sInf_empty]

/-- Section 3.5 (`main.tex:846-852`): Conditional survival probability
`ℙ(T > t | Λ = λ) = exp(-λ A(t))` for `Q ~ Exp(λ)` and `t ≥ 0`. -/
theorem conditionalSurvival_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Ω → ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam)
    (hQ : HasLaw Q ((expMeasure lam).map ENNReal.ofReal) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | ENNReal.ofReal t < conditionalInfectionTime μ τ γ s₀ r₀ Q ω} =
      ENNReal.ofReal (Real.exp (-lam * detPressure μ τ γ s₀ r₀ t)) := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hinit : s₀ + r₀ ≤ 1 := by linarith
  have hAnn := detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht
  have hset_eq : {ω | ENNReal.ofReal t < conditionalInfectionTime μ τ γ s₀ r₀ Q ω} =
      {ω | ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t) < Q ω} := by
    ext ω
    exact ofReal_lt_conditionalInfectionTime_iff hμ hm1 hτ hγ hs₀ hι₀ Q ω ht
  rw [hset_eq]
  have hmap : P {ω | ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t) < Q ω} =
      ((expMeasure lam).map ENNReal.ofReal) (Ioi (ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t))) := by
    rw [← hQ.map_eq, Measure.map_apply_of_aemeasurable hQ.aemeasurable measurableSet_Ioi]
    rfl
  rw [hmap, Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
  have hpre : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t)) =
      Ioi (detPressure μ τ γ s₀ r₀ t) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor
    · intro hlt
      by_contra! hle
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) hlt
    · intro hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hAnn hlt)).mpr hlt
  rw [hpre]
  have huniv := measure_add_measure_compl (μ := expMeasure lam)
    (measurableSet_Iic (a := detPressure μ τ γ s₀ r₀ t))
  rw [measure_univ, compl_Iic] at huniv
  have hcdf : cdf (expMeasure lam) (detPressure μ τ γ s₀ r₀ t) =
      1 - Real.exp (-lam * detPressure μ τ γ s₀ r₀ t) := by
    simp [cdf_expMeasure_eq hlam, not_lt.mpr hAnn]
  have hIic : (expMeasure lam) (Iic (detPressure μ τ γ s₀ r₀ t)) =
      ENNReal.ofReal (1 - Real.exp (-lam * detPressure μ τ γ s₀ r₀ t)) := by
    rw [← hcdf, cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hIic] at huniv
  have hsub := ENNReal.sub_eq_of_eq_add_rev ENNReal.ofReal_ne_top huniv.symm
  have hexp_le : Real.exp (-lam * detPressure μ τ γ s₀ r₀ t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [← hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hexp_le)]
  ring_nf

/-- Section 3.5 (`main.tex:846-852`), integral form:
`ℙ(T > t | Λ = λ) = exp(-τ λ ∫₀ᵗ ι(u) du)` for `Q ~ Exp(λ)` and `t ≥ 0`. -/
theorem conditionalSurvival_eq_exp_integral_infectious {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Ω → ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam)
    (hQ : HasLaw Q ((expMeasure lam).map ENNReal.ofReal) P)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | ENNReal.ofReal t < conditionalInfectionTime μ τ γ s₀ r₀ Q ω} =
      ENNReal.ofReal
        (Real.exp (-τ * lam * ∫ u in (0 : ℝ)..t, detInfectious μ τ γ s₀ r₀ u)) := by
  rw [conditionalSurvival_eq_exp hlam hQ hμ hm1 hτ hγ hs₀ hι₀ ht,
    detPressure_eq_integral_infectious hμ hm1 hτ hγ hs₀.le (by linarith) ht]
  ring_nf

/-- Section 3.5 (`main.tex:858`): Conditional infection hazard `h_λ(t) = λ A'(t) = τ λ ι(t)`. -/
theorem hasDerivAt_conditionalHazard {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀) (hinit : s₀ + r₀ ≤ 1)
    (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ lam * detPressure μ τ γ s₀ r₀ s)
      (τ * lam * detInfectious μ τ γ s₀ r₀ t) t := by
  refine ((hasDerivAt_detPressure_eq_tau_mul hμ hm1 hτ hγ hs₀ hinit ht).const_mul lam).congr_deriv
    ?_
  ring

end RemarkAndSurvival

end Papers.arxiv_2608_22122
