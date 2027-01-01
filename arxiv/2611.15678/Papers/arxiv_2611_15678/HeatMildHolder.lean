/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.ViscousMaxPrinciple
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Heat Duhamel Mild Solution and Gradient Hölder Estimate (`Lemma 6.5`)

This module defines the rescaled heat Duhamel mild solution `heatMildSol` for `h_t - ε Δh = Γ`,
`h(·, 0) = 0`, and establishes its supremum, sup-gradient, and spatial `C^{0, σ}` gradient
Hölder estimates (`norm_heatMildSol_le`, `exists_norm_spatialGradVec_heatMildSol_le`,
`lemma_6_5_heat_gradient_holder`, `GGKTZ_revised.tex:1857`).
-/

namespace Papers.arxiv_2611_15678

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ContDiff Convolution InnerProductSpace NNReal

public section

noncomputable section

/-! ### Heat Duhamel Mild Solution and `Lemma 6.5` -/

/-- Rescaled heat Duhamel mild solution for `h_t - ε Δh = Γ`, `h(·, 0) = 0`. -/
@[expose] def heatMildSol {n : ℕ} (ε : ℝ) (Γ : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  TauCeti.heatDuhamelPotential (fun s y ↦ ε⁻¹ * Γ y (s / ε)) (ε * t) x

theorem heatMildSol_def {n : ℕ} (ε : ℝ) (Γ : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    heatMildSol ε Γ x t =
      TauCeti.heatDuhamelPotential (fun s y ↦ ε⁻¹ * Γ y (s / ε)) (ε * t) x :=
  rfl

@[simp]
theorem heatMildSol_zero {n : ℕ} (ε : ℝ) (Γ : Euc n → ℝ → ℝ) (x : Euc n) :
    heatMildSol ε Γ x 0 = 0 := by
  simp [heatMildSol]

/-- Clamp a time value to `[0, T]`. -/
@[expose] def clampTime (T r : ℝ) : ℝ := max 0 (min T r)

theorem continuous_clampTime (T : ℝ) : Continuous (clampTime T) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (r : ℝ) :
    clampTime T r ∈ Set.Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem clampTime_eq_of_mem_Icc {T r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    clampTime T r = r := by
  simp [clampTime, min_eq_right hr.2, max_eq_right hr.1]

theorem heatDuhamelPotential_congr_Ioo {n : ℕ} {g₁ g₂ : ℝ → Euc n → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ s ∈ Set.Ioo 0 τ, ∀ y : Euc n, g₁ s y = g₂ s y) (x : Euc n) :
    TauCeti.heatDuhamelPotential g₁ τ x = TauCeti.heatDuhamelPotential g₂ τ x := by
  by_cases hτ0 : τ = 0
  · subst hτ0; simp
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_ne : ∀ᵐ s ∂volume, s ≠ τ := ae_iff.mpr (by simp [measure_singleton])
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 τ → s ∈ Set.Ioo 0 τ := by
      filter_upwards [hae_ne] with s hsne hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hsne⟩
    filter_upwards [hae] with s hs hIoc
    rw [Set.uIoc_of_le hτ] at hIoc
    have hg_eq : g₁ s = g₂ s := funext (h s (hs hIoc))
    rw [hg_eq]

theorem continuous_rescaledClamped {n : ℕ} {T ε : ℝ} (hT : 0 ≤ T) (_hε : ε ≠ 0)
    {Γ : Euc n → ℝ → ℝ} (hΓ_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T)) :
    Continuous (Function.uncurry fun s (y : Euc n) ↦ ε⁻¹ * Γ y (clampTime T (s / ε))) := by
  have hcomp : ContinuousOn
      (fun p : ℝ × Euc n ↦ Function.uncurry Γ (p.2, clampTime T (p.1 / ε))) Set.univ :=
    hΓ_cont.comp (Continuous.continuousOn (continuous_snd.prodMk
      ((continuous_clampTime T).comp (continuous_fst.div_const ε))))
      fun p _ ↦ ⟨trivial, clampTime_mem_Icc hT _⟩
  exact continuous_const.mul (continuousOn_univ.mp hcomp)

theorem rescaled_mem_Icc {T ε t s : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Icc 0 T)
    (hs : s ∈ Set.Ioo 0 (ε * t)) : s / ε ∈ Set.Icc 0 T :=
  ⟨div_nonneg hs.1.le hε.le, (div_le_iff₀ hε).mpr
    ((hs.2.le.trans (mul_le_mul_of_nonneg_left ht.2 hε.le)).trans_eq (mul_comm ε T))⟩

theorem norm_heatMildSol_le {n : ℕ} {T ε : ℝ} (hε : 0 < ε) {Γ : Euc n → ℝ → ℝ}
    (hΓ : HasBoundedSpatialDerivs n T 0 Γ) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |heatMildSol ε Γ x t| ≤ spatialNorm n T 0 Γ * t := by
  let M := spatialNorm n T 0 Γ
  have hbd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
      ‖ε⁻¹ * Γ y (s / ε)‖ ≤ ε⁻¹ * M := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have hnorm := norm_le_spatialNorm hΓ y (rescaled_mem_Icc hε ht hs)
    rw [Real.norm_eq_abs] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hε).le
  have hnorm := TauCeti.norm_heatDuhamelPotential_le (mul_nonneg hε.le ht.1) hbd x
  rw [heatMildSol_def]
  rw [Real.norm_eq_abs] at hnorm
  calc
    |TauCeti.heatDuhamelPotential (fun s y ↦ ε⁻¹ * Γ y (s / ε)) (ε * t) x|
      ≤ ε⁻¹ * M * (ε * t) := hnorm
    _ = M * t := by field_simp [hε.ne']

/-- Sup gradient bound `‖D (heatMildSol ε Γ)(x, t)‖ ≤ C ε^{-1/2} √t |Γ|_0`. -/
theorem exists_norm_spatialGradVec_heatMildSol_le (n : ℕ) :
    ∃ C > 0, ∀ {T ε : ℝ}, 0 < T → 0 < ε → ∀ {Γ : Euc n → ℝ → ℝ},
      ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T) →
      HasBoundedSpatialDerivs n T 0 Γ → ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖spatialGradVec (heatMildSol ε Γ) x t‖ ≤
        C * ε ^ (-1 / 2 : ℝ) * √t * spatialNorm n T 0 Γ := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := Euc n) (F := ℝ)
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, hC_pos, fun {T ε} hT hε {Γ} hΓ_cont hΓ_bd x t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : spatialGradVec (heatMildSol ε Γ) x 0 = 0 := by
      ext i
      simp only [spatialGradVec_apply, PiLp.zero_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
        heatMildSol_zero]
      change (fderiv ℝ (fun _ : Euc n ↦ (0 : ℝ)) x) _ = 0
      simp
    rw [h0, norm_zero, Real.sqrt_zero, mul_zero, zero_mul]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
    let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
    have hg_meas : StronglyMeasurable (Function.uncurry g) :=
      (continuous_rescaledClamped hT.le hε.ne' hΓ_cont).stronglyMeasurable
    have hg_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
        ‖g s y‖ ≤ ε⁻¹ * spatialNorm n T 0 Γ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hnorm := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
        rw [Real.norm_eq_abs] at hnorm
        exact mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hε).le
    have hfd_bd := hC₀ hg_meas hg_bd hεt_pos x
    have hcongr_fn : (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) := by
      ext y
      exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
        simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
    rw [norm_spatialGradVec_eq_fderiv, hcongr_fn]
    have hsqrt : ε⁻¹ * √(ε * t) = ε ^ (-1 / 2 : ℝ) * √t := by
      rw [Real.sqrt_mul hε.le, ← mul_assoc]
      have hε_eq : ε⁻¹ * √ε = ε ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one ε, Real.sqrt_eq_rpow, ← Real.rpow_add hε]
        congr 1; norm_num
      rw [hε_eq]
    calc
      ‖fderiv ℝ (TauCeti.heatDuhamelPotential g (ε * t)) x‖
        ≤ C₀ * (ε⁻¹ * spatialNorm n T 0 Γ) * √(ε * t) := hfd_bd
      _ ≤ C * (ε⁻¹ * spatialNorm n T 0 Γ) * √(ε * t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (inv_pos.mpr hε).le (spatialNorm_nonneg _ _ _ _)))
            (Real.sqrt_nonneg _)
      _ = C * (ε⁻¹ * √(ε * t)) * spatialNorm n T 0 Γ := by ring
      _ = C * ε ^ (-1 / 2 : ℝ) * √t * spatialNorm n T 0 Γ := by rw [hsqrt]; ring

private lemma rpow_interp_local {a A B σ : ℝ} (ha : 0 ≤ a) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hA : a ≤ A) (hB : a ≤ B) :
    a ≤ A ^ (1 - σ) * B ^ σ := by
  by_cases ha0 : a = 0
  · subst ha0; exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hpow := mul_le_mul (Real.rpow_le_rpow ha hA (sub_nonneg.mpr hσ1))
      (Real.rpow_le_rpow ha hB hσ0) (Real.rpow_nonneg ha _) (Real.rpow_nonneg hA0 _)
    have heq : a = a ^ (1 - σ) * a ^ σ := by
      rw [← Real.rpow_add hapos, sub_add_cancel, Real.rpow_one]
    rw [heq]; exact hpow

/-- **Heat gradient Hölder estimate (`Lemma 6.5`, `GGKTZ_revised.tex:1857`)**:
for `0 < ε ≤ 1`, `σ ∈ [0, 1)`, and `0 < T`, if `Γ` is jointly continuous and bounded on
`ℝⁿ × [0, T]`, then `|D(heatMildSol ε Γ)|_{0, σ} ≤ C ε^{-(1 + σ)/2} |Γ|_0`. -/
theorem lemma_6_5_heat_gradient_holder (n : ℕ) {T σ : ℝ} (hT : 0 < T)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {Γ : Euc n → ℝ → ℝ},
      ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T) →
      HasBoundedSpatialDerivs n T 0 Γ →
      HasFiniteSpatialHolder n T 0 σ (spatialGradVec (heatMildSol ε Γ)) ∧
        spatialHolderNorm n T 0 σ (spatialGradVec (heatMildSol ε Γ)) ≤
          C * ε ^ (-(1 + σ) / 2) * spatialNorm n T 0 Γ := by
  obtain ⟨C₀, hC₀_pos, hsup⟩ := exists_norm_spatialGradVec_heatMildSol_le n
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Euc n) 1
  obtain ⟨C₂, hC₂⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Euc n) 2
  let K₁ : ℝ := max C₁ 1
  let K₂ : ℝ := max C₂ 1
  let H_const : ℝ := (2 * K₁) ^ (1 - σ) * K₂ ^ σ * (T ^ ((1 - σ) / 2) / ((1 - σ) / 2))
  let C : ℝ := C₀ * √T + H_const + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {ε} hε hε1 {Γ} hΓ_cont hΓ_bd ↦ ?_⟩
  let M : ℝ := spatialNorm n T 0 Γ
  have hM0 : 0 ≤ M := spatialNorm_nonneg _ _ _ _
  have hε_mono : ε ^ (-1 / 2 : ℝ) ≤ ε ^ (-(1 + σ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hbd0 : HasBoundedSpatialDerivs n T 0 (spatialGradVec (heatMildSol ε Γ)) := by
    rw [hasBoundedSpatialDerivs_iff]
    refine ⟨fun t ht ↦ ?_, C₀ * √T * ε ^ (-(1 + σ) / 2) * M, fun α hα x t ht ↦ ?_⟩
    · have hcont : Continuous (fun y ↦ fderiv ℝ (heatMildSol ε Γ · t) y) := by
        by_cases ht0 : t = 0
        · subst ht0
          have h0 : (fun y : Euc n ↦ fderiv ℝ (fun z ↦ heatMildSol ε Γ z 0) y) = fun _ ↦ 0 := by
            ext y v; simp only [heatMildSol_zero]; change fderiv ℝ (fun _ ↦ (0 : ℝ)) y v = 0; simp
          rw [h0]; exact continuous_const
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
          let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
          have hcongr_fn :
              (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) := by
            ext y
            exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
              simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
          rw [hcongr_fn]
          have hg_meas : StronglyMeasurable (Function.uncurry g) :=
            (continuous_rescaledClamped hT.le hε.ne' hΓ_cont).stronglyMeasurable
          have hg_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
              ‖g s y‖ ≤ ε⁻¹ * M :=
            ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
              have hnorm := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
              rw [Real.norm_eq_abs] at hnorm
              exact mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hε).le
          exact ((TauCeti.contDiff_heatDuhamelPotential hg_meas hg_bd hεt_pos).continuous_fderiv
            (by norm_num))
      rw [Nat.cast_zero, contDiff_zero]
      have hvec_cont : Continuous (fun y : Euc n ↦ spatialGradVec (heatMildSol ε Γ) y t) := by
        simp_rw [spatialGradVec_def, PaperLib.Analysis.PDE.partialDeriv_apply]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp hcont)
      exact hvec_cont
    · have hα0 : α = 0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero]
      have hs := hsup hT hε hΓ_cont hΓ_bd x t ht
      calc
        ‖spatialGradVec (heatMildSol ε Γ) x t‖
          ≤ C₀ * ε ^ (-1 / 2 : ℝ) * √t * M := hs
        _ ≤ C₀ * ε ^ (-(1 + σ) / 2) * √t * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hε_mono hC₀_pos.le) (Real.sqrt_nonneg _)) hM0
        _ ≤ C₀ * ε ^ (-(1 + σ) / 2) * √T * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2)
              (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hε.le _))) hM0
        _ = C₀ * √T * ε ^ (-(1 + σ) / 2) * M := by ring
  have hsup_bd : ∀ α ∈ MultiIndex.degreeLeFinset n 0, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖spatialPartial α (spatialGradVec (heatMildSol ε Γ)) x t‖ ≤
        C₀ * √T * ε ^ (-(1 + σ) / 2) * M := fun α hα x t ht ↦ by
    have hα0 : α = 0 := multiIndex_eq_zero_of_degree_eq_zero
      (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
    subst hα0; rw [spatialPartial_zero]
    calc
      ‖spatialGradVec (heatMildSol ε Γ) x t‖ ≤ C₀ * ε ^ (-1 / 2 : ℝ) * √t * M :=
        hsup hT hε hΓ_cont hΓ_bd x t ht
      _ ≤ C₀ * ε ^ (-(1 + σ) / 2) * √t * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε_mono hC₀_pos.le) (Real.sqrt_nonneg _)) hM0
      _ ≤ C₀ * √T * ε ^ (-(1 + σ) / 2) * M := by
          have hsq : C₀ * ε ^ (-(1 + σ) / 2) * √t * M ≤
              C₀ * ε ^ (-(1 + σ) / 2) * √T * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2)
              (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hε.le _))) hM0
          linarith
  by_cases hσ_eq0 : σ = 0
  · subst hσ_eq0
    refine ⟨(hasFiniteSpatialHolder_iff _).mpr ⟨hbd0, fun hne ↦ absurd rfl hne⟩, ?_⟩
    rw [spatialHolderNorm_zero_exp]
    have hsp := spatialNorm_le (by positivity) hsup_bd
    calc
      spatialNorm n T 0 (spatialGradVec (heatMildSol ε Γ))
        ≤ C₀ * √T * ε ^ (-(1 + (0 : ℝ)) / 2) * M := hsp
      _ ≤ C * ε ^ (-(1 + (0 : ℝ)) / 2) * M := by
          gcongr
          dsimp only [C]
          have hH0 : 0 ≤ H_const := by positivity
          linarith
  · have hsemi : ∀ α ∈ MultiIndex.degreeLeFinset n 0, ∀ x₁ x₂ : Euc n,
        ∀ t ∈ Set.Icc (0 : ℝ) T, x₁ ≠ x₂ → ‖x₁ - x₂‖ ≤ 1 →
        ‖spatialPartial α (spatialGradVec (heatMildSol ε Γ)) x₁ t -
          spatialPartial α (spatialGradVec (heatMildSol ε Γ)) x₂ t‖ ≤
          (H_const * ε ^ (-(1 + σ) / 2) * M) * ‖x₁ - x₂‖ ^ σ := by
      intro α hα x₁ x₂ t ht _hne _h12
      have hα0 : α = 0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero, spatialPartial_zero]
      by_cases ht0 : t = 0
      · subst ht0
        have hz : ∀ y : Euc n, spatialGradVec (heatMildSol ε Γ) y 0 = 0 := fun y ↦ by
          ext i
          simp only [spatialGradVec_apply, PiLp.zero_apply,
            PaperLib.Analysis.PDE.partialDeriv_apply,
            heatMildSol_zero]
          change fderiv ℝ (fun _ ↦ (0 : ℝ)) y _ = 0; simp
        rw [hz x₁, hz x₂, sub_self, norm_zero]
        positivity
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
        let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
        have hcongr_fn :
            (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) := by
          ext y
          exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
            simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
        have hgrad_diff_norm :
            ‖spatialGradVec (heatMildSol ε Γ) x₁ t - spatialGradVec (heatMildSol ε Γ) x₂ t‖ ≤
              ‖iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₁ -
                iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₂‖ := by
          have hv : ∀ ξ : Euc n,
              fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₁ ξ -
                fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₂ ξ =
                ⟪spatialGradVec (heatMildSol ε Γ) x₁ t -
                  spatialGradVec (heatMildSol ε Γ) x₂ t, ξ⟫_ℝ := fun ξ ↦ by
            have ha : ⟪spatialGradVec (heatMildSol ε Γ) x₁ t, ξ⟫_ℝ =
                ⟪ξ, spatialGradVec (heatMildSol ε Γ) x₁ t⟫_ℝ := real_inner_comm _ _
            have hb : ⟪spatialGradVec (heatMildSol ε Γ) x₂ t, ξ⟫_ℝ =
                ⟪ξ, spatialGradVec (heatMildSol ε Γ) x₂ t⟫_ℝ := real_inner_comm _ _
            rw [inner_sub_left, ha, hb,
              inner_spatialGradVec_eq_fderiv, inner_spatialGradVec_eq_fderiv]
          have hnorm_fd : ‖spatialGradVec (heatMildSol ε Γ) x₁ t -
              spatialGradVec (heatMildSol ε Γ) x₂ t‖ =
              ‖fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₁ -
                fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₂‖ := by
            refine le_antisymm ?_ ?_
            · by_cases hz : spatialGradVec (heatMildSol ε Γ) x₁ t -
                  spatialGradVec (heatMildSol ε Γ) x₂ t = 0
              · simp [hz]
              · have hpos : 0 < ‖spatialGradVec (heatMildSol ε Γ) x₁ t -
                    spatialGradVec (heatMildSol ε Γ) x₂ t‖ := norm_pos_iff.mpr hz
                have h1 : ‖spatialGradVec (heatMildSol ε Γ) x₁ t -
                      spatialGradVec (heatMildSol ε Γ) x₂ t‖ ^ 2 ≤
                    ‖fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₁ -
                      fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₂‖ *
                    ‖spatialGradVec (heatMildSol ε Γ) x₁ t -
                      spatialGradVec (heatMildSol ε Γ) x₂ t‖ := by
                  calc
                    ‖spatialGradVec (heatMildSol ε Γ) x₁ t -
                        spatialGradVec (heatMildSol ε Γ) x₂ t‖ ^ 2
                      = ⟪spatialGradVec (heatMildSol ε Γ) x₁ t -
                          spatialGradVec (heatMildSol ε Γ) x₂ t,
                          spatialGradVec (heatMildSol ε Γ) x₁ t -
                          spatialGradVec (heatMildSol ε Γ) x₂ t⟫_ℝ :=
                          (real_inner_self_eq_norm_sq _).symm
                    _ = (fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₁ -
                          fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₂)
                          (spatialGradVec (heatMildSol ε Γ) x₁ t -
                            spatialGradVec (heatMildSol ε Γ) x₂ t) := by
                          rw [sub_apply, hv]
                    _ ≤ ‖(fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₁ -
                          fderiv ℝ (fun y ↦ heatMildSol ε Γ y t) x₂)
                          (spatialGradVec (heatMildSol ε Γ) x₁ t -
                            spatialGradVec (heatMildSol ε Γ) x₂ t)‖ := Real.le_norm_self _
                    _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
                rw [sq] at h1
                exact le_of_mul_le_mul_right h1 hpos
            · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
              rw [sub_apply, hv ξ, Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _
          rw [hnorm_fd, hcongr_fn]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
          rw [sub_apply,
            ← iteratedFDeriv_one_apply (f := TauCeti.heatDuhamelPotential g (ε * t))
              (x := x₁) (fun _ ↦ v),
            ← iteratedFDeriv_one_apply (f := TauCeti.heatDuhamelPotential g (ε * t))
              (x := x₂) (fun _ ↦ v)]
          change ‖(iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₁ -
              iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₂)
              (fun _ ↦ v)‖ ≤ _
          have h := (iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₁ -
            iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₂).le_opNorm
            (fun _ ↦ v)
          simpa only [Fin.prod_univ_one] using h
        have hg_meas : StronglyMeasurable (Function.uncurry g) :=
          (continuous_rescaledClamped hT.le hε.ne' hΓ_cont).stronglyMeasurable
        have hg_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
            ‖g s y‖ ≤ ε⁻¹ * M :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
            have hnorm := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
            rw [Real.norm_eq_abs] at hnorm
            exact mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hε).le
        have hiter := TauCeti.iteratedFDeriv_heatDuhamelPotential hg_meas hg_bd hεt_pos
          (k := 1) le_rfl
        have hsub_int :
            iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₁ -
              iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x₂ =
              ∫ s in (0 : ℝ)..(ε * t),
                (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
                  iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂) := by
          have hi₁ := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution
            hg_meas hg_bd hεt_pos le_rfl x₁
          have hi₂ := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution
            hg_meas hg_bd hεt_pos le_rfl x₂
          rw [hiter, intervalIntegral.integral_sub hi₁ hi₂]
        let K_int : ℝ := (2 * K₁) ^ (1 - σ) * K₂ ^ σ * (ε⁻¹ * M) * ‖x₁ - x₂‖ ^ σ
        have hslice_bd : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (ε * t)),
            ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
              iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖ ≤
              K_int * (ε * t - s) ^ (-(1 + σ) / 2) := by
          have hae_ne : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (ε * t)), s ≠ ε * t :=
            ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
          filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioc] with s hs_ne hs_ioc
          have hr_pos : 0 < ε * t - s := sub_pos.mpr (lt_of_le_of_ne hs_ioc.2 hs_ne)
          have hgs_bd : ∀ᵐ y : Euc n, ‖g s y‖ ≤ ε⁻¹ * M := ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
            have hnorm := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
            rw [Real.norm_eq_abs] at hnorm
            exact mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hε).le
          have h1 : ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
              iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖ ≤
              (2 * K₁ * (ε⁻¹ * M)) * (ε * t - s) ^ (-1 / 2 : ℝ) := by
            have hb₁ := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr_pos hgs_bd 1 x₁
            have hb₂ := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr_pos hgs_bd 1 x₂
            have hk₁ := hC₁ (ε * t - s) hr_pos
            have hk1' : ∫ z : Euc n, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s)) z‖ ≤
                K₁ * (ε * t - s) ^ (-1 / 2 : ℝ) := by
              calc
                ∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s)) z‖
                  ≤ C₁ * (ε * t - s) ^ (-((1 : ℕ) : ℝ) / 2) := hk₁
                _ = C₁ * (ε * t - s) ^ (-1 / 2 : ℝ) := by norm_num
                _ ≤ K₁ * (ε * t - s) ^ (-1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _)
                      (Real.rpow_nonneg hr_pos.le _)
            have hn1 : ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁‖ ≤
                K₁ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 / 2 : ℝ) := by
              calc
                _ ≤ (∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s)) z‖) *
                    (ε⁻¹ * M) := hb₁
                _ ≤ (K₁ * (ε * t - s) ^ (-1 / 2 : ℝ)) * (ε⁻¹ * M) :=
                    mul_le_mul_of_nonneg_right hk1' (by positivity)
                _ = K₁ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 / 2 : ℝ) := by ring
            have hn2 : ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖ ≤
                K₁ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 / 2 : ℝ) := by
              calc
                _ ≤ (∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s)) z‖) *
                    (ε⁻¹ * M) := hb₂
                _ ≤ (K₁ * (ε * t - s) ^ (-1 / 2 : ℝ)) * (ε⁻¹ * M) :=
                    mul_le_mul_of_nonneg_right hk1' (by positivity)
                _ = K₁ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 / 2 : ℝ) := by ring
            calc
              ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
                  iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖
                ≤ ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁‖ +
                    ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖ :=
                    norm_sub_le _ _
              _ ≤ 2 * (K₁ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 / 2 : ℝ)) := by linarith
              _ = (2 * K₁ * (ε⁻¹ * M)) * (ε * t - s) ^ (-1 / 2 : ℝ) := by ring
          have h2 : ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
              iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖ ≤
              (K₂ * (ε⁻¹ * M) * ‖x₁ - x₂‖) * (ε * t - s) ^ (-1 : ℝ) := by
            have hconv_cd : ContDiff ℝ (2 : ℕ) (TauCeti.heatKernel (ε * t - s) ⋆ g s) :=
              (TauCeti.contDiff_heatKernel_convolution hr_pos hgs_bd).of_le (by simp)
            have hcd1 : ContDiff ℝ (1 : ℕ)
                (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s)) :=
              hconv_cd.iteratedFDeriv_right (i := 1) (by norm_num)
            have hk2' : ∀ z : Euc n,
                ‖fderiv ℝ (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s)) z‖ ≤
                  K₂ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 : ℝ) := fun z ↦ by
              have hb₂ :=
                TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hr_pos hgs_bd 2 z
              have hk₂ := hC₂ (ε * t - s) hr_pos
              have hk2_bd : ∫ w : Euc n,
                  ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (ε * t - s)) w‖ ≤
                  K₂ * (ε * t - s) ^ (-1 : ℝ) := by
                have hk2' : ∫ w : Euc n,
                    ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (ε * t - s)) w‖ ≤
                    C₂ * (ε * t - s) ^ (-1 : ℝ) := by
                  simpa only [Nat.cast_ofNat, show (-(2 : ℝ) / 2 : ℝ) = -1 by norm_num]
                    using hk₂
                exact hk2'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (Real.rpow_nonneg hr_pos.le _))
              have hstep : (∫ w : Euc n,
                  ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (ε * t - s)) w‖) * (ε⁻¹ * M) ≤
                  K₂ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 : ℝ) :=
                (mul_le_mul_of_nonneg_right hk2_bd (by positivity)).trans_eq (by ring)
              rw [norm_fderiv_iteratedFDeriv]
              exact hb₂.trans hstep
            have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
              (fun z _ ↦ (hcd1.differentiable (by norm_num) z))
              (fun z _ ↦ hk2' z) convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)
            calc
              _ ≤ K₂ * (ε⁻¹ * M) * (ε * t - s) ^ (-1 : ℝ) * ‖x₁ - x₂‖ := hmvt
              _ = (K₂ * (ε⁻¹ * M) * ‖x₁ - x₂‖) * (ε * t - s) ^ (-1 : ℝ) := by ring
          have hinterp := rpow_interp_local (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))
            (mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _))
            hσ0 hσ1.le h1 h2
          have hr_pow : ((ε * t - s) ^ (-1 / 2 : ℝ)) ^ (1 - σ) *
              ((ε * t - s) ^ (-1 : ℝ)) ^ σ = (ε * t - s) ^ (-(1 + σ) / 2) := by
            rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
            congr 1; ring
          have hM_pow : (ε⁻¹ * M) ^ (1 - σ) * (ε⁻¹ * M) ^ σ = ε⁻¹ * M := by
            by_cases hM0_eq : ε⁻¹ * M = 0
            · simp [hM0_eq, Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
            · have hMp : 0 < ε⁻¹ * M := lt_of_le_of_ne (by positivity) (Ne.symm hM0_eq)
              rw [← Real.rpow_add hMp, sub_add_cancel, Real.rpow_one]
          calc
            ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
                iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂‖
              ≤ ((2 * K₁ * (ε⁻¹ * M)) * (ε * t - s) ^ (-1 / 2 : ℝ)) ^ (1 - σ) *
                  ((K₂ * (ε⁻¹ * M) * ‖x₁ - x₂‖) * (ε * t - s) ^ (-1 : ℝ)) ^ σ := hinterp
            _ = (2 * K₁) ^ (1 - σ) * K₂ ^ σ *
                  ((ε⁻¹ * M) ^ (1 - σ) * (ε⁻¹ * M) ^ σ) * ‖x₁ - x₂‖ ^ σ *
                  (((ε * t - s) ^ (-1 / 2 : ℝ)) ^ (1 - σ) *
                    ((ε * t - s) ^ (-1 : ℝ)) ^ σ) := by
                  have hK₂0 : 0 ≤ K₂ := le_trans zero_le_one (le_max_right _ _)
                  have hpow_l :
                      ((2 * K₁ * (ε⁻¹ * M)) * (ε * t - s) ^ (-1 / 2 : ℝ)) ^ (1 - σ) =
                        (2 * K₁) ^ (1 - σ) * (ε⁻¹ * M) ^ (1 - σ) *
                          ((ε * t - s) ^ (-1 / 2 : ℝ)) ^ (1 - σ) := by
                    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
                      Real.mul_rpow (by positivity) (by positivity)]
                  have hpow_r :
                      ((K₂ * (ε⁻¹ * M) * ‖x₁ - x₂‖) * (ε * t - s) ^ (-1 : ℝ)) ^ σ =
                        K₂ ^ σ * (ε⁻¹ * M) ^ σ * ‖x₁ - x₂‖ ^ σ *
                          ((ε * t - s) ^ (-1 : ℝ)) ^ σ := by
                    rw [Real.mul_rpow
                        (mul_nonneg (mul_nonneg hK₂0 (by positivity)) (norm_nonneg _))
                        (Real.rpow_nonneg hr_pos.le _),
                      Real.mul_rpow (mul_nonneg hK₂0 (by positivity)) (norm_nonneg _),
                      Real.mul_rpow hK₂0 (by positivity)]
                  rw [hpow_l, hpow_r]
                  ring
            _ = K_int * (ε * t - s) ^ (-(1 + σ) / 2) := by
                  rw [hM_pow, hr_pow]
        have hu_gt : (-1 : ℝ) < -(1 + σ) / 2 := by linarith
        have hint_bd := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
          hu_gt hεt_pos.le hslice_bd
        have hεt_exp : ε⁻¹ * (ε * t) ^ (-(1 + σ) / 2 + 1) =
            ε ^ (-(1 + σ) / 2) * t ^ ((1 - σ) / 2) := by
          have hexp : -(1 + σ) / 2 + 1 = (1 - σ) / 2 := by ring
          rw [hexp, Real.mul_rpow hε.le ht_pos.le]
          have hε_comb : ε⁻¹ * ε ^ ((1 - σ) / 2) = ε ^ (-(1 + σ) / 2) := by
            conv_lhs => rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε]
            congr 1; ring
          calc
            ε⁻¹ * (ε ^ ((1 - σ) / 2) * t ^ ((1 - σ) / 2))
              = (ε⁻¹ * ε ^ ((1 - σ) / 2)) * t ^ ((1 - σ) / 2) := by ring
            _ = ε ^ (-(1 + σ) / 2) * t ^ ((1 - σ) / 2) := by rw [hε_comb]
        have ht_rpow : t ^ ((1 - σ) / 2) ≤ T ^ ((1 - σ) / 2) :=
          Real.rpow_le_rpow ht_pos.le ht.2 (by linarith)
        refine hgrad_diff_norm.trans ?_
        rw [hsub_int]
        rw [sub_zero] at hint_bd
        have hexp2 : -(1 + σ) / 2 + 1 = (1 - σ) / 2 := by ring
        calc
          ‖∫ s in (0 : ℝ)..(ε * t),
              (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₁ -
                iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x₂)‖
            ≤ K_int * ((ε * t) ^ (-(1 + σ) / 2 + 1) / (-(1 + σ) / 2 + 1)) := hint_bd
          _ = (2 * K₁) ^ (1 - σ) * K₂ ^ σ * (ε⁻¹ * (ε * t) ^ (-(1 + σ) / 2 + 1)) *
                M / ((1 - σ) / 2) * ‖x₁ - x₂‖ ^ σ := by
                dsimp only [K_int]; rw [hexp2]; ring
          _ = (2 * K₁) ^ (1 - σ) * K₂ ^ σ * (ε ^ (-(1 + σ) / 2) * t ^ ((1 - σ) / 2)) *
                M / ((1 - σ) / 2) * ‖x₁ - x₂‖ ^ σ := by rw [hεt_exp]
          _ ≤ (2 * K₁) ^ (1 - σ) * K₂ ^ σ * (ε ^ (-(1 + σ) / 2) * T ^ ((1 - σ) / 2)) *
                M / ((1 - σ) / 2) * ‖x₁ - x₂‖ ^ σ := by
                gcongr
          _ = (H_const * ε ^ (-(1 + σ) / 2) * M) * ‖x₁ - x₂‖ ^ σ := by
                dsimp only [H_const]; ring
    have hfin : HasFiniteSpatialHolder n T 0 σ (spatialGradVec (heatMildSol ε Γ)) :=
      (hasFiniteSpatialHolder_iff _).mpr ⟨hbd0, fun _ ↦ ⟨H_const * ε ^ (-(1 + σ) / 2) * M, hsemi⟩⟩
    refine ⟨hfin, ?_⟩
    have hhol := spatialHolderNorm_le hσ_eq0 (by positivity) (by positivity) hsup_bd hsemi
    have hle_sum : C₀ * √T * ε ^ (-(1 + σ) / 2) * M + H_const * ε ^ (-(1 + σ) / 2) * M ≤
        C * ε ^ (-(1 + σ) / 2) * M := by
      have heq : C₀ * √T * ε ^ (-(1 + σ) / 2) * M + H_const * ε ^ (-(1 + σ) / 2) * M =
          (C₀ * √T + H_const) * ε ^ (-(1 + σ) / 2) * M := by ring
      rw [heq]
      gcongr
      dsimp only [C]; linarith
    exact hhol.trans hle_sum

end

end

end Papers.arxiv_2611_15678
