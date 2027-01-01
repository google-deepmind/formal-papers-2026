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

public import Papers.arxiv_2611_15678.HeatMildHolder

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import PaperLib.Analysis.Calculus.MultiIndexRemainder
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Spatial Differentiation and Classical Representation of Mild Heat Solutions

This module establishes arbitrary-order spatial differentiation (`partialDerivAlpha_heatMildSol`),
classical solvability (`heatMildSol_isClassical_of_holder`), and the Duhamel representation theorem
(`solvesViscousLin_eq_heatMildSol`) for bounded classical solutions of linear viscous
transport-heat equations on `ℝⁿ × [0, T]`.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ContDiff Convolution InnerProductSpace NNReal

public section

noncomputable section

/-! ### Spatial Differentiation and Classical Solvability of `heatMildSol` -/

private lemma partialDeriv_heatKernel_convolution {n : ℕ} {τ M₀ M₁ : ℝ} (hτ : 0 < τ)
    {g : Euc n → ℝ} (hg : ContDiff ℝ (1 : ℕ) g)
    (hg0 : ∀ z : Euc n, |g z| ≤ M₀) (hg1 : ∀ z : Euc n, ‖fderiv ℝ g z‖ ≤ M₁)
    (i : Fin n) (x : Euc n) :
    PaperLib.Analysis.PDE.partialDeriv i (TauCeti.heatKernel τ ⋆ g) x =
      (TauCeti.heatKernel τ ⋆ PaperLib.Analysis.PDE.partialDeriv i g) x := by
  let L : Euc n → Euc n → Euc n →L[ℝ] ℝ := fun y z ↦
    TauCeti.heatKernel τ z • fderiv ℝ g (y - z)
  have hK_int : Integrable (TauCeti.heatKernel τ : Euc n → ℝ) :=
    TauCeti.integrable_heatKernel hτ
  have hK_nn : ∀ z : Euc n, 0 ≤ TauCeti.heatKernel τ z := fun z ↦
    (TauCeti.heatKernel_pos hτ z).le
  have hK_cont : Continuous (TauCeti.heatKernel τ : Euc n → ℝ) :=
    (TauCeti.contDiff_heatKernel (E := Euc n) (t := τ) (k := 0)).continuous
  have hg_cont : Continuous g := contDiff_zero.mp (hg.of_le (by norm_num))
  have hfd_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hF_meas : ∀ y : Euc n,
      AEStronglyMeasurable (fun z : Euc n ↦ TauCeti.heatKernel τ z • g (y - z)) volume :=
    fun y ↦ (hK_cont.smul (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (fun z : Euc n ↦ TauCeti.heatKernel τ z • g (x - z)) volume := by
    refine Integrable.mono' (hK_int.mul_const M₀) (hF_meas x) (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK_nn z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg0 _) (hK_nn z)
  have hF'_meas : AEStronglyMeasurable (L x) volume :=
    (hK_cont.smul (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound_int : Integrable (fun z : Euc n ↦ TauCeti.heatKernel τ z * M₁) volume :=
    hK_int.mul_const M₁
  have h_bound : ∀ᵐ z ∂volume, ∀ y ∈ Set.univ, ‖L y z‖ ≤ TauCeti.heatKernel τ z * M₁ :=
    ae_of_all _ fun z y _ ↦ by
      dsimp only [L]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK_nn z)]
      exact mul_le_mul_of_nonneg_left (hg1 _) (hK_nn z)
  have h_diff : ∀ᵐ z ∂volume, ∀ y ∈ Set.univ,
      HasFDerivAt (fun w : Euc n ↦ TauCeti.heatKernel τ z • g (w - z)) (L y z) y :=
    ae_of_all _ fun z y _ ↦ by
      have hdf : HasFDerivAt g (fderiv ℝ g (y - z)) (y - z) :=
        (hg.differentiable (by norm_num) (y - z)).hasFDerivAt
      have hsub : HasFDerivAt (fun w : Euc n ↦ w - z) (ContinuousLinearMap.id ℝ (Euc n)) y :=
        (hasFDerivAt_id y).sub_const z
      have hsm := (hdf.comp y hsub).const_smul (TauCeti.heatKernel τ z)
      simp only [ContinuousLinearMap.comp_id] at hsm
      convert hsm using 1
      ext w; rfl
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
  have hfd_eq : fderiv ℝ (TauCeti.heatKernel τ ⋆ g) x = ∫ z : Euc n, L x z := by
    have heq : (TauCeti.heatKernel τ ⋆ g) =
        fun w : Euc n ↦ ∫ z : Euc n, TauCeti.heatKernel τ z • g (w - z) := rfl
    rw [heq, hfd_int.fderiv]
  have hL_int : Integrable (L x) volume := by
    refine Integrable.mono' hbound_int hF'_meas (ae_of_all _ fun z ↦ ?_)
    dsimp only [L]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK_nn z)]
    exact mul_le_mul_of_nonneg_left (hg1 _) (hK_nn z)
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hfd_eq,
    ContinuousLinearMap.integral_apply hL_int]
  change ∫ z : Euc n, (TauCeti.heatKernel τ z • fderiv ℝ g (x - z)) (EuclideanSpace.single i 1) =
    ∫ z : Euc n, TauCeti.heatKernel τ z • PaperLib.Analysis.PDE.partialDeriv i g (x - z)
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_apply, PaperLib.Analysis.PDE.partialDeriv_apply]

private lemma partialDeriv_heatMildSol {n : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {Γ : Euc n → ℝ → ℝ} (hΓ_bd : HasBoundedSpatialDerivs n T 1 Γ)
    (hΓ_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T))
    (i : Fin n) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ heatMildSol ε Γ y t) x =
      heatMildSol ε (fun y s ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Γ z s) y) x t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [heatMildSol_zero]
    rw [PaperLib.Analysis.PDE.partialDeriv_apply]
    change fderiv ℝ (fun _ : Euc n ↦ (0 : ℝ)) x _ = 0
    simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
    let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
    let gᵢ : ℝ → Euc n → ℝ := fun s y ↦
      ε⁻¹ * PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Γ z (clampTime T (s / ε))) y
    have hg_meas : StronglyMeasurable (Function.uncurry g) :=
      (continuous_rescaledClamped hT.le hε.ne' hΓ_cont).stronglyMeasurable
    have hg_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
        ‖g s y‖ ≤ ε⁻¹ * spatialNorm n T 1 Γ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hnorm := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
        rw [Real.norm_eq_abs] at hnorm
        exact mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hε).le
    have hcongr : (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) := by
      ext y
      exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
        simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
    have hcongr_i :
        heatMildSol ε (fun y s ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ Γ z s) y) x t =
          TauCeti.heatDuhamelPotential gᵢ (ε * t) x :=
      heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
        simp only [gᵢ, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) x
    have hiter := TauCeti.iteratedFDeriv_heatDuhamelPotential hg_meas hg_bd hεt_pos
      (k := 1) le_rfl
    have hi1 := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution
      hg_meas hg_bd hεt_pos le_rfl x
    let eval1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Euc n) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M (fun _ ↦ EuclideanSpace.single i 1)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl } 1 fun M ↦ by
        have hnorm := M.le_opNorm (fun _ : Fin 1 ↦ EuclideanSpace.single i 1)
        have hbd : ‖M (fun _ : Fin 1 ↦ EuclideanSpace.single i 1)‖ ≤ 1 * ‖M‖ := by
          simpa only [Fin.prod_univ_one, norm_single_one, mul_one, one_mul] using hnorm
        exact hbd
    have hcomp := eval1.intervalIntegral_comp_comm hi1
    have hiter_pt := congr_arg eval1 (congr_fun hiter x)
    have hlhs : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ heatMildSol ε Γ y t) x =
        ∫ s in (0 : ℝ)..(ε * t),
          iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x
            (fun _ ↦ EuclideanSpace.single i 1) := by
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, hcongr,
        ← iteratedFDeriv_one_apply (f := TauCeti.heatDuhamelPotential g (ε * t)) (x := x)
          (fun _ ↦ EuclideanSpace.single i 1)]
      calc
        iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x
            (fun _ ↦ EuclideanSpace.single i 1)
          = eval1 (iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential g (ε * t)) x) := rfl
        _ = eval1 (∫ s in (0 : ℝ)..(ε * t),
              iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x) := hiter_pt
        _ = ∫ s in (0 : ℝ)..(ε * t),
              eval1 (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ g s) x) := hcomp.symm
        _ = _ := rfl
    rw [hlhs, hcongr_i, TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_ne : ∀ᵐ s ∂volume, s ≠ ε * t := ae_iff.mpr (by simp [measure_singleton])
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 (ε * t) → s ∈ Set.Ioo 0 (ε * t) := by
      filter_upwards [hae_ne] with s hsne hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hsne⟩
    filter_upwards [hae] with s hs hIoc
    rw [Set.uIoc_of_le hεt_pos.le] at hIoc
    have hs_oo := hs hIoc
    have hr_pos : 0 < ε * t - s := sub_pos.mpr hs_oo.2
    have ht_s := clampTime_mem_Icc hT.le (s / ε)
    have hΓ_cd1 := ((hasBoundedSpatialDerivs_iff _).mp hΓ_bd).1 (clampTime T (s / ε)) ht_s
    have hg_cd1 : ContDiff ℝ (1 : ℕ) (g s) := contDiff_const.mul hΓ_cd1
    have hg_abs0 : ∀ z : Euc n, |g s z| ≤ ε⁻¹ * spatialNorm n T 1 Γ := fun z ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
      have hn := norm_le_spatialNorm hΓ_bd z ht_s
      rw [Real.norm_eq_abs] at hn
      exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
    have hgrad_bd := spatialNorm_spatialGradVec_le hΓ_bd
    have hg_fd1 : ∀ z : Euc n,
        ‖fderiv ℝ (g s) z‖ ≤ ε⁻¹ * ((n : ℝ) * spatialNorm n T 1 Γ) := fun z ↦ by
      have hfd_eq : fderiv ℝ (g s) z = ε⁻¹ • fderiv ℝ (fun y ↦ Γ y (clampTime T (s / ε))) z := by
        have hΓ_d := (hΓ_cd1.differentiable (by norm_num) z).hasFDerivAt
        have hce : g s = fun y ↦ ε⁻¹ • Γ y (clampTime T (s / ε)) := by
          ext y; simp [g, smul_eq_mul]
        rw [hce]
        exact (hΓ_d.const_smul ε⁻¹).fderiv
      rw [hfd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε),
        ← norm_spatialGradVec_eq_fderiv]
      have hn := norm_le_spatialNorm hΓ_bd.spatialGradVec z ht_s
      exact mul_le_mul_of_nonneg_left (hn.trans hgrad_bd) (inv_pos.mpr hε).le
    have hpd := partialDeriv_heatKernel_convolution hr_pos hg_cd1 hg_abs0 hg_fd1 i x
    rw [iteratedFDeriv_one_apply, ← PaperLib.Analysis.PDE.partialDeriv_apply, hpd]
    congr 1
    ext z
    dsimp only [gᵢ]
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply]
    have hΓ_d := (hΓ_cd1.differentiable (by norm_num) z).hasFDerivAt
    have hce : g s = ε⁻¹ • fun y ↦ Γ y (clampTime T (s / ε)) := by
      ext y; simp [g, smul_eq_mul]
    rw [hce, (hΓ_d.const_smul ε⁻¹).fderiv, smul_apply, smul_eq_mul]

private lemma contDiff_succ_of_partialDeriv {n m : ℕ} {f : Euc n → ℝ}
    (hf1 : ContDiff ℝ (1 : ℕ) f)
    (hpartial : ∀ i : Fin n, ContDiff ℝ (m : ℕ) (PaperLib.Analysis.PDE.partialDeriv i f)) :
    ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f := by
  have hm_cast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 := by norm_cast
  rw [hm_cast, contDiff_succ_iff_fderiv]
  refine ⟨hf1.differentiable (by norm_num), fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  have hfd_eq : fderiv ℝ f =
      fun x ↦ ∑ i : Fin n, (PaperLib.Analysis.PDE.partialDeriv i f x) •
        (EuclideanSpace.proj (𝕜 := ℝ) i) := by
    ext x v
    have hproj : ∀ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i) v = v.ofLp i := fun _ ↦ rfl
    simp only [sum_apply, smul_apply, smul_eq_mul, hproj]
    conv_lhs => rw [euc_eq_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [hfd_eq]
  exact ContDiff.sum fun i _ ↦ (hpartial i).smul contDiff_const

private lemma partialDerivAlpha_heatMildSol_aux {n : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ (k : ℕ) {Γ : Euc n → ℝ → ℝ}, HasBoundedSpatialDerivs n T k Γ →
      (∀ α ∈ MultiIndex.degreeLeFinset n k,
        ContinuousOn (Function.uncurry (spatialPartial α Γ)) (Set.univ ×ˢ Set.Icc 0 T)) →
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ (k : ℕ) (fun x ↦ heatMildSol ε Γ x t)) ∧
      (∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        spatialPartial α (heatMildSol ε Γ) x t = heatMildSol ε (spatialPartial α Γ) x t) := by
  intro k
  induction k with
  | zero =>
    intro Γ hΓ_bd hΓ_cont
    have hsp0 : spatialPartial (0 : MultiIndex n) Γ = Γ :=
      funext₂ fun y s ↦ spatialPartial_zero Γ y s
    have hΓ0_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T) := by
      have h0 := hΓ_cont 0 (MultiIndex.zero_mem_degreeLeFinset n 0)
      rwa [hsp0] at h0
    refine ⟨fun t ht ↦ ?_, fun α hα x t _ ↦ ?_⟩
    · by_cases ht0 : t = 0
      · subst ht0
        have hz : (fun x : Euc n ↦ heatMildSol ε Γ x 0) = 0 := funext fun x ↦ heatMildSol_zero _ _ x
        rw [hz]; exact contDiff_const
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
        let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
        have hcongr : (fun x ↦ heatMildSol ε Γ x t) = TauCeti.heatDuhamelPotential g (ε * t) := by
          ext y
          exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
            simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
        have hg_meas : StronglyMeasurable (Function.uncurry g) :=
          (continuous_rescaledClamped hT.le hε.ne' hΓ0_cont).stronglyMeasurable
        have hg_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
            ‖g s y‖ ≤ ε⁻¹ * spatialNorm n T 0 Γ :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
            have hn := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
            rw [Real.norm_eq_abs] at hn
            exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
        rw [hcongr]
        exact (TauCeti.contDiff_heatDuhamelPotential hg_meas hg_bd hεt_pos).of_le (by norm_num)
    · have hα0 : α = 0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
      subst hα0; rw [spatialPartial_zero, hsp0]
  | succ k ih =>
    intro Γ hΓ_bd hΓ_cont
    have hsp0 : spatialPartial (0 : MultiIndex n) Γ = Γ :=
      funext₂ fun y s ↦ spatialPartial_zero Γ y s
    have hΓ0_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T) := by
      have h0 := hΓ_cont 0 (MultiIndex.zero_mem_degreeLeFinset n (k + 1))
      rwa [hsp0] at h0
    have hΓ1_bd : HasBoundedSpatialDerivs n T 1 Γ := hΓ_bd.mono (by omega)
    have hcd1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (1 : ℕ) (fun x ↦ heatMildSol ε Γ x t) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hz : (fun x : Euc n ↦ heatMildSol ε Γ x 0) = 0 := funext fun x ↦ heatMildSol_zero _ _ x
        rw [hz]; exact contDiff_const
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
        let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
        have hcongr : (fun x ↦ heatMildSol ε Γ x t) = TauCeti.heatDuhamelPotential g (ε * t) := by
          ext y
          exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
            simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
        have hg_meas : StronglyMeasurable (Function.uncurry g) :=
          (continuous_rescaledClamped hT.le hε.ne' hΓ0_cont).stronglyMeasurable
        have hg_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
            ‖g s y‖ ≤ ε⁻¹ * spatialNorm n T 0 Γ :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
            have hn := norm_le_spatialNorm (hΓ_bd.mono (Nat.zero_le _)) y
              (clampTime_mem_Icc hT.le (s / ε))
            rw [Real.norm_eq_abs] at hn
            exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
        rw [hcongr]
        exact TauCeti.contDiff_heatDuhamelPotential hg_meas hg_bd hεt_pos
    have hW_eq : ∀ i : Fin n,
        (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ Γ y t) x) =
          spatialPartial (Pi.single i 1) Γ := fun i ↦ by
      ext x t
      rw [spatialPartial_def, MultiIndex.partialDerivAlpha_single_one]
    have hW_prop : ∀ i : Fin n,
        HasBoundedSpatialDerivs n T k (spatialPartial (Pi.single i 1) Γ) ∧
          (∀ γ ∈ MultiIndex.degreeLeFinset n k,
            ContinuousOn (Function.uncurry (spatialPartial γ (spatialPartial (Pi.single i 1) Γ)))
              (Set.univ ×ˢ Set.Icc 0 T)) := fun i ↦ by
      refine ⟨hΓ_bd.partial (Pi.single i 1) (by simp), fun γ hγ ↦ ?_⟩
      have hγ_le := MultiIndex.mem_degreeLeFinset_iff.mp hγ
      have hsum_mem :
          γ + (Pi.single i 1 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n (k + 1) :=
        MultiIndex.mem_degreeLeFinset_iff.mpr
          (by rw [degree_add_eq, MultiIndex.degree_single]; omega)
      refine (hΓ_cont (γ + (Pi.single i 1 : MultiIndex n)) hsum_mem).congr
        fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_def,
        spatialPartial_def,
        funext fun z ↦ spatialPartial_def (Pi.single i 1 : MultiIndex n) Γ z t]
      have hΓ_t := (((hasBoundedSpatialDerivs_iff _).mp hΓ_bd).1 t ht).of_le
        (show ((γ.degree + MultiIndex.degree (Pi.single i 1 : MultiIndex n) : ℕ) : WithTop ℕ∞) ≤
            ((k + 1 : ℕ) : WithTop ℕ∞) from
          Nat.cast_le.mpr (by rw [degree_single_one (d := n) i]; omega))
      exact (partialDerivAlpha_add_multi γ.degree γ (Pi.single i 1) rfl hΓ_t x).symm
    have hcd_succ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((k + 1 : ℕ)) (fun x ↦ heatMildSol ε Γ x t) := by
      intro t ht
      refine contDiff_succ_of_partialDeriv (hcd1 t ht) fun i ↦ ?_
      have hrew : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ heatMildSol ε Γ y t) =
          fun x ↦ heatMildSol ε (spatialPartial (Pi.single i 1) Γ) x t := by
        ext x
        rw [partialDeriv_heatMildSol hT hε hΓ1_bd hΓ0_cont i x ht]
        congr 1
        exact hW_eq i
      rw [hrew]
      exact (ih (hW_prop i).1 (hW_prop i).2).1 t ht
    refine ⟨hcd_succ, fun α hα x t ht ↦ ?_⟩
    have hα_le := MultiIndex.mem_degreeLeFinset_iff.mp hα
    by_cases hα0 : α.degree = 0
    · have heq0 := multiIndex_eq_zero_of_degree_eq_zero hα0
      subst heq0; rw [spatialPartial_zero, hsp0]
    · obtain ⟨i, hi⟩ := le_of_exists_pos (Nat.pos_of_ne_zero hα0)
      let γ : MultiIndex n := α - Pi.single i 1
      have hsplit : α = γ + Pi.single i 1 := (sub_single_add_single hi).symm
      have hγ_deg : γ.degree ≤ k := by
        have hd := congr_arg MultiIndex.degree hsplit
        rw [degree_add_eq] at hd
        simp only [MultiIndex.degree_single] at hd
        omega
      have hγ_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hγ_deg
      have hih_W := (ih (hW_prop i).1 (hW_prop i).2).2 γ hγ_mem
      have hrew_hm : spatialPartial α (heatMildSol ε Γ) x t =
          spatialPartial γ (fun y s ↦ PaperLib.Analysis.PDE.partialDeriv i
            (fun z ↦ heatMildSol ε Γ z s) y) x t := by
        rw [spatialPartial_def, hsplit]
        have heq_fn : (fun y ↦ PaperLib.Analysis.PDE.partialDeriv i
            (fun z ↦ heatMildSol ε Γ z t) y) =
            MultiIndex.partialDerivAlpha (Pi.single i 1 : MultiIndex n)
              (fun z ↦ heatMildSol ε Γ z t) := by
          ext y; exact (MultiIndex.partialDerivAlpha_single_one i _ y).symm
        rw [spatialPartial_def, heq_fn]
        have hcd_h := (hcd_succ t ht).of_le
          (show ((γ.degree + MultiIndex.degree (Pi.single i 1 : MultiIndex n) : ℕ) : WithTop ℕ∞) ≤
              ((k + 1 : ℕ) : WithTop ℕ∞) from
            Nat.cast_le.mpr (by rw [degree_single_one (d := n) i]; omega))
        exact partialDerivAlpha_add_multi γ.degree γ
          (Pi.single i 1 : MultiIndex n) rfl hcd_h x
      have hrew_i : spatialPartial γ (fun y s ↦ PaperLib.Analysis.PDE.partialDeriv i
            (fun z ↦ heatMildSol ε Γ z s) y) x t =
          spatialPartial γ (heatMildSol ε (spatialPartial (Pi.single i 1) Γ)) x t := by
        rw [spatialPartial_def, spatialPartial_def]
        congr 1
        ext y
        rw [partialDeriv_heatMildSol hT hε hΓ1_bd hΓ0_cont i y ht]
        congr 1; exact hW_eq i
      have hrew_rhs : ∀ y : Euc n, ∀ s ∈ Set.Icc 0 T,
          spatialPartial γ (spatialPartial (Pi.single i 1) Γ) y s =
            spatialPartial α Γ y s := fun y s hs ↦ by
        rw [spatialPartial_def, spatialPartial_def,
          funext fun z ↦ spatialPartial_def (Pi.single i 1 : MultiIndex n) Γ z s, hsplit]
        have hΓ_t := (((hasBoundedSpatialDerivs_iff _).mp hΓ_bd).1 s hs).of_le
          (show ((γ.degree + MultiIndex.degree (Pi.single i 1 : MultiIndex n) : ℕ) : WithTop ℕ∞) ≤
              ((k + 1 : ℕ) : WithTop ℕ∞) from
            Nat.cast_le.mpr (by rw [degree_single_one (d := n) i]; omega))
        exact (partialDerivAlpha_add_multi γ.degree γ
          (Pi.single i 1 : MultiIndex n) rfl hΓ_t y).symm
      rw [hrew_hm, hrew_i, hih_W x t ht]
      by_cases ht0 : t = 0
      · subst ht0; simp only [heatMildSol_zero]
      · have hτ0 : 0 ≤ ε * t := mul_nonneg hε.le ht.1
        exact heatDuhamelPotential_congr_Ioo hτ0 (fun s hs y ↦ by
          rw [hrew_rhs y (s / ε) (rescaled_mem_Icc hε ht hs)]) x

/-- Commutation of arbitrary spatial multi-index derivatives with `heatMildSol`:
`D^α (heatMildSol ε Γ) = heatMildSol ε (D^α Γ)` when all spatial partials of `Γ` up to order
`|α| ≤ l` are bounded and jointly continuous on `ℝⁿ × [0, T]`. -/
theorem partialDerivAlpha_heatMildSol {n l : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {Γ : Euc n → ℝ → ℝ} (hΓ_bd : HasBoundedSpatialDerivs n T l Γ)
    (hΓ_cont : ∀ α ∈ MultiIndex.degreeLeFinset n l,
      ContinuousOn (Function.uncurry (spatialPartial α Γ)) (Set.univ ×ˢ Set.Icc 0 T)) :
    ∀ α ∈ MultiIndex.degreeLeFinset n l, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      spatialPartial α (heatMildSol ε Γ) x t =
        heatMildSol ε (spatialPartial α Γ) x t :=
  (partialDerivAlpha_heatMildSol_aux hT hε l hΓ_bd hΓ_cont).2

/-- Classical solvability of `heatMildSol ε Γ` for `h_t - ε Δh = Γ`, `h(·, 0) = 0`,
whenever `Γ` is jointly continuous on `ℝⁿ × [0, T]` and spatially `C^{0, α}` (`0 < α < 1`). -/
theorem heatMildSol_isClassical_of_holder {n : ℕ} {T ε α : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α < 1)
    {Γ : Euc n → ℝ → ℝ}
    (hΓ_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T))
    (hΓ_hol : HasFiniteSpatialHolder n T 0 α Γ) :
    SolvesViscousLin n T ε (fun _ _ ↦ 0) Γ (heatMildSol ε Γ) := by
  let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
  let M : ℝ := spatialNorm n T 0 Γ
  have hM0 : 0 ≤ M := spatialNorm_nonneg _ _ _ _
  have hΓ_bd0 : HasBoundedSpatialDerivs n T 0 Γ := ((hasFiniteSpatialHolder_iff _).mp hΓ_hol).1
  have hg_meas : StronglyMeasurable (Function.uncurry g) :=
    (continuous_rescaledClamped hT.le hε.ne' hΓ_cont).stronglyMeasurable
  have hg_bd : ∀ r : ℝ, ∀ y : Euc n, ‖g r y‖ ≤ ε⁻¹ * M := fun r y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have hn := norm_le_spatialNorm hΓ_bd0 y (clampTime_mem_Icc hT.le (r / ε))
    rw [Real.norm_eq_abs] at hn
    exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
  let α_nn : ℝ≥0 := ⟨α, hα0.le⟩
  have hα_nn0 : (0 : ℝ≥0) < α_nn := hα0
  have hα_nn1 : α_nn < 1 := hα1
  let H_g : ℝ≥0 := ⟨ε⁻¹ * (2 * spatialHolderNorm n T 0 α Γ),
    mul_nonneg (inv_pos.mpr hε).le (mul_nonneg zero_le_two (spatialHolderNorm_nonneg _ _ _ _ _))⟩
  have hH_g : ∀ r : ℝ, HolderWith H_g α_nn (g r) := fun r ↦
    holderWith_of_norm_le fun x y ↦ by
      have hpt := norm_partial_sub_le_mul_rpow hΓ_hol hα0.le
        (MultiIndex.zero_mem_degreeLeFinset n 0) x y (clampTime_mem_Icc hT.le (r / ε))
      rw [spatialPartial_zero, spatialPartial_zero] at hpt
      have hdiff : ‖g r x - g r y‖ = ε⁻¹ *
          ‖Γ x (clampTime T (r / ε)) - Γ y (clampTime T (r / ε))‖ := by
        dsimp only [g]
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε), Real.norm_eq_abs]
      rw [hdiff]
      calc
        ε⁻¹ * ‖Γ x (clampTime T (r / ε)) - Γ y (clampTime T (r / ε))‖
          ≤ ε⁻¹ * (2 * spatialHolderNorm n T 0 α Γ * ‖x - y‖ ^ α) :=
            mul_le_mul_of_nonneg_left hpt (inv_pos.mpr hε).le
        _ = (H_g : ℝ) * dist x y ^ (α_nn : ℝ) := by
            rw [← dist_eq_norm,
              show (H_g : ℝ) = ε⁻¹ * (2 * spatialHolderNorm n T 0 α Γ) from rfl,
              show (α_nn : ℝ) = α from rfl]
            ring
  let T_g : ℝ≥0 := ⟨ε * T, mul_nonneg hε.le hT.le⟩
  let M_g : ℝ≥0 := ⟨ε⁻¹ * M, mul_nonneg (inv_pos.mpr hε).le hM0⟩
  have hcont : ContinuousOn (Function.uncurry (heatMildSol ε Γ)) (Set.univ ×ˢ Set.Icc 0 T) := by
    have hhol_slab := TauCeti.holderWith_heatDuhamelPotential (T := T_g) (M := M_g) hg_meas
      (fun r _ y ↦ hg_bd r y) (fun r _ ↦ hH_g r) hα_nn0 (hα_nn1.le.trans (by norm_num))
    have hcont_slab : Continuous (fun p : TauCeti.ParabolicSpaceTime.slab (E := Euc n) 0 (T_g : ℝ) ↦
        TauCeti.heatDuhamelPotential g (p : TauCeti.ParabolicSpaceTime (Euc n)).time
          (p : TauCeti.ParabolicSpaceTime (Euc n)).space) := hhol_slab.continuous hα_nn0
    have hmap : ContinuousOn (fun p : Euc n × ℝ ↦ TauCeti.ParabolicSpaceTime.ofCoords p.1 (ε * p.2))
        (Set.univ ×ˢ Set.Icc 0 T) :=
      (TauCeti.ParabolicSpaceTime.continuous_ofCoords.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
    have hsub : ContinuousOn (fun p : Euc n × ℝ ↦
        TauCeti.heatDuhamelPotential g (ε * p.2) p.1) (Set.univ ×ˢ Set.Icc 0 T) := by
      have hslab_cont : ContinuousOn
          (fun q : TauCeti.ParabolicSpaceTime (Euc n) ↦
            TauCeti.heatDuhamelPotential g q.time q.space)
          (TauCeti.ParabolicSpaceTime.slab 0 (T_g : ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hcont_slab
      refine (hslab_cont.comp hmap fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_).congr fun ⟨x, t⟩ _ ↦ by
        simp
      rw [TauCeti.ParabolicSpaceTime.mem_slab]
      simp only [TauCeti.ParabolicSpaceTime.time_ofCoords, T_g]
      exact ⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩
    refine hsub.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    rw [Function.uncurry_apply_pair]
    exact heatDuhamelPotential_congr_Ioo (mul_nonneg hε.le ht.1) (fun s hs z ↦ by
      simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) x
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := Euc n) (F := ℝ)
  obtain ⟨C₂, hC₂⟩ := TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
    (E := Euc n) (F := ℝ) hα_nn0
  let M_bd : ℝ := max (M * T) (max (|C₁| * (ε⁻¹ * M) * √(ε * T))
    (|C₂| * (H_g : ℝ) * (ε * T) ^ (α / 2)))
  have hM_bd0 : 0 ≤ M_bd := le_trans (mul_nonneg hM0 hT.le) (le_max_left _ _)
  have hsp_bd : HasBoundedSpatialDerivs n T 2 (heatMildSol ε Γ) := by
    rw [hasBoundedSpatialDerivs_iff]
    refine ⟨fun t ht ↦ ?_, M_bd, fun β hβ x t ht ↦ ?_⟩
    · by_cases ht0 : t = 0
      · subst ht0
        have hz : (fun y : Euc n ↦ heatMildSol ε Γ y 0) = 0 := funext fun y ↦ heatMildSol_zero _ _ y
        rw [hz]; exact contDiff_const
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
        have hcongr : (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) := by
          ext y
          exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
            simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
        rw [hcongr]
        exact TauCeti.contDiff_heatDuhamelPotential_of_holderWith hg_meas
          (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hg_bd s y)
          (ae_of_all _ fun s ↦ hH_g s) hα_nn0 hεt_pos
    · have hβ_le := MultiIndex.mem_degreeLeFinset_iff.mp hβ
      by_cases ht0 : t = 0
      · subst ht0
        have hz : (fun y : Euc n ↦ heatMildSol ε Γ y 0) = 0 := funext fun y ↦ heatMildSol_zero _ _ y
        rw [spatialPartial_def, hz, MultiIndex.partialDerivAlpha_zero_fun, norm_zero]
        exact hM_bd0
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
        have hcongr : (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) := by
          ext y
          exact heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
            simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
        have hw_cd2 : ContDiff ℝ (2 : ℕ) (TauCeti.heatDuhamelPotential g (ε * t)) :=
          TauCeti.contDiff_heatDuhamelPotential_of_holderWith hg_meas
            (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hg_bd s y)
            (ae_of_all _ fun s ↦ hH_g s) hα_nn0 hεt_pos
        rcases Nat.lt_or_eq_of_le hβ_le with hlt2 | heq2
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
          · have hβ0 : β = 0 := multiIndex_eq_zero_of_degree_eq_zero (by omega)
            subst hβ0; rw [spatialPartial_zero, Real.norm_eq_abs]
            exact (norm_heatMildSol_le hε hΓ_bd0 x ht).trans
              ((mul_le_mul_of_nonneg_left ht.2 hM0).trans (le_max_left _ _))
          · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
            have hγ0 : β - Pi.single i 1 = 0 := multiIndex_eq_zero_of_degree_eq_zero (by
              have hle : (Pi.single i 1 : MultiIndex n) ≤ β := fun r ↦ by
                by_cases hr : r = i
                · subst hr; simp [hi]
                · simp [Pi.single_eq_of_ne hr]
              rw [degree_sub_of_le hle, heq1, MultiIndex.degree_single])
            have hβ_eq : β = Pi.single i 1 := by
              have h := sub_single_add_single hi
              rw [hγ0, zero_add] at h
              exact h.symm
            rw [spatialPartial_def, hβ_eq, MultiIndex.partialDerivAlpha_single_one,
              PaperLib.Analysis.PDE.partialDeriv_apply, hcongr]
            have hfd := hC₁ hg_meas (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hg_bd s y) hεt_pos x
            have hn1 : ‖fderiv ℝ (TauCeti.heatDuhamelPotential g (ε * t)) x
                (EuclideanSpace.single i 1)‖ ≤
                ‖fderiv ℝ (TauCeti.heatDuhamelPotential g (ε * t)) x‖ := by
              have h := (fderiv ℝ (TauCeti.heatDuhamelPotential g (ε * t)) x).le_opNorm
                (EuclideanSpace.single i 1)
              simpa only [norm_single_one, mul_one] using h
            have hsq : √(ε * t) ≤ √(ε * T) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 hε.le)
            calc
              _ ≤ ‖fderiv ℝ (TauCeti.heatDuhamelPotential g (ε * t)) x‖ := hn1
              _ ≤ C₁ * (ε⁻¹ * M) * √(ε * t) := hfd
              _ ≤ |C₁| * (ε⁻¹ * M) * √(ε * T) := by
                  calc
                    C₁ * (ε⁻¹ * M) * √(ε * t) ≤ |C₁| * (ε⁻¹ * M) * √(ε * t) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
                        (Real.sqrt_nonneg _)
                    _ ≤ |C₁| * (ε⁻¹ * M) * √(ε * T) :=
                      mul_le_mul_of_nonneg_left hsq (by positivity)
              _ ≤ M_bd := (le_max_left _ _).trans (le_max_right _ _)
        · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
          let γ : MultiIndex n := β - Pi.single i 1
          have hle_i : (Pi.single i 1 : MultiIndex n) ≤ β := fun r ↦ by
            by_cases hr : r = i
            · subst hr; simp [hi]
            · simp [Pi.single_eq_of_ne hr]
          have hγ_deg : γ.degree = 1 := by
            rw [degree_sub_of_le hle_i, heq2, MultiIndex.degree_single]
          obtain ⟨j, hj⟩ := le_of_exists_pos (by omega : 1 ≤ γ.degree)
          have hδ0 : γ - Pi.single j 1 = 0 := multiIndex_eq_zero_of_degree_eq_zero (by
            have hle_j : (Pi.single j 1 : MultiIndex n) ≤ γ := fun r ↦ by
              by_cases hr : r = j
              · subst hr; simp [hj]
              · simp [Pi.single_eq_of_ne hr]
            rw [degree_sub_of_le hle_j, hγ_deg, MultiIndex.degree_single])
          have hγ_eq : γ = Pi.single j 1 := by
            have h := sub_single_add_single hj
            rw [hδ0, zero_add] at h
            exact h.symm
          have hβ_eq : β = Pi.single j 1 + Pi.single i 1 := by
            rw [← hγ_eq]; exact (sub_single_add_single hi).symm
          let ι : Fin 2 → Fin n := ![j, i]
          have hcount : (fun r ↦ (Finset.univ.filter fun a : Fin 2 ↦ ι a = r).card) = β := by
            ext r
            rw [hβ_eq]
            simp only [Pi.add_apply, Pi.single_apply, ι]
            have hcard : (Finset.univ.filter fun a : Fin 2 ↦ ![j, i] a = r).card =
                (if j = r then 1 else 0) + (if i = r then 1 else 0) := by
              have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
              rw [hu, Finset.filter_insert, Finset.filter_singleton]
              by_cases h0 : j = r <;> by_cases h1 : i = r <;> simp [h0, h1]
            simpa only [eq_comm] using hcard
          have hbas := MultiIndex.iteratedFDeriv_apply_basisFun (hw_cd2.contDiffAt (x := x)) ι
          rw [hcount] at hbas
          rw [spatialPartial_def, hcongr, ← hbas]
          have hn2 : ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (ε * t)) x
              (fun a ↦ EuclideanSpace.basisFun (Fin n) ℝ (ι a))‖ ≤
              ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (ε * t)) x‖ := by
            have h := (iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (ε * t)) x).le_opNorm
              (fun a ↦ EuclideanSpace.basisFun (Fin n) ℝ (ι a))
            have hprod1 : (∏ a : Fin 2, ‖EuclideanSpace.basisFun (Fin n) ℝ (ι a)‖) = 1 := by
              simp [EuclideanSpace.basisFun_apply]
            simpa only [hprod1, mul_one] using h
          have hhess := hC₂ hg_meas (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hg_bd s y)
            (ae_of_all _ fun s ↦ hH_g s) hεt_pos x
          have hrpow_le : (ε * t) ^ (α / 2) ≤ (ε * T) ^ (α / 2) :=
            Real.rpow_le_rpow hεt_pos.le (mul_le_mul_of_nonneg_left ht.2 hε.le) (by linarith)
          calc
            _ ≤ ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (ε * t)) x‖ := hn2
            _ ≤ C₂ * (H_g : ℝ) * (ε * t) ^ ((α_nn : ℝ) / 2) := hhess
            _ ≤ |C₂| * (H_g : ℝ) * (ε * T) ^ (α / 2) := by
                calc
                  C₂ * (H_g : ℝ) * (ε * t) ^ (α / 2) ≤ |C₂| * (H_g : ℝ) * (ε * t) ^ (α / 2) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_abs_self C₂) H_g.coe_nonneg)
                      (Real.rpow_nonneg hεt_pos.le _)
                  _ ≤ |C₂| * (H_g : ℝ) * (ε * T) ^ (α / 2) :=
                    mul_le_mul_of_nonneg_left hrpow_le (by positivity)
            _ ≤ M_bd := (le_max_right _ _).trans (le_max_right _ _)
  have hderiv : ∀ x : Euc n, ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (heatMildSol ε Γ x)
        (ε * Laplacian.laplacian (fun y ↦ heatMildSol ε Γ y t) x + Γ x t)
        (Set.Icc 0 T) t := by
    intro x t ht
    have ht_cc := Set.Ioc_subset_Icc_self ht
    have hτ_cc : ε * t ∈ Set.Icc 0 (ε * T) :=
      ⟨mul_nonneg hε.le ht_cc.1, mul_le_mul_of_nonneg_left ht_cc.2 hε.le⟩
    have hg_cont : ContinuousWithinAt (fun s ↦ g s x) (Set.Icc 0 (ε * T)) (ε * t) :=
      ((continuous_rescaledClamped hT.le hε.ne' hΓ_cont).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
    have hdu := TauCeti.hasDerivWithinAt_heatDuhamelPotential (T := (T_g : ℝ)) hg_meas
      (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hg_bd s y)
      (ae_of_all _ fun s ↦ hH_g s) hα_nn0 (hα_nn1.trans (by norm_num)) hτ_cc hg_cont
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ ε * s) ε (Set.Icc 0 T) t := by
      simpa using ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt
    have hcomp := hdu.comp t hlin fun s hs ↦
      ⟨mul_nonneg hε.le hs.1, mul_le_mul_of_nonneg_left hs.2 hε.le⟩
    have hcongr_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
        heatMildSol ε Γ x s = TauCeti.heatDuhamelPotential g (ε * s) x := fun s hs ↦
      heatDuhamelPotential_congr_Ioo (mul_nonneg hε.le hs.1) (fun r hr z ↦ by
        simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε hs hr)]) x
    have hcomp_congr := hcomp.congr (fun s hs ↦ hcongr_s s hs) (hcongr_s t ht_cc)
    have hlapl_fn : TauCeti.heatDuhamelPotential g (ε * t) =
        fun y ↦ heatMildSol ε Γ y t := by
      ext y
      exact (heatDuhamelPotential_congr_Ioo (mul_nonneg hε.le ht_cc.1) (fun r hr z ↦ by
        simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht_cc hr)]) y).symm
    have hlapl_eq : Laplacian.laplacian (TauCeti.heatDuhamelPotential g (ε * t)) x =
        Laplacian.laplacian (fun y ↦ heatMildSol ε Γ y t) x := by
      rw [hlapl_fn]
    have hg_eq : g (ε * t) x = ε⁻¹ * Γ x t := by
      simp only [g, mul_div_cancel_left₀ t hε.ne', clampTime_eq_of_mem_Icc ht_cc]
    have hderiv_val : (Laplacian.laplacian (TauCeti.heatDuhamelPotential g (ε * t)) x +
        g (ε * t) x) * ε =
        ε * Laplacian.laplacian (fun y ↦ heatMildSol ε Γ y t) x + Γ x t := by
      rw [hlapl_eq, hg_eq]
      field_simp [hε.ne']
    simpa only [Function.comp_def, smul_eq_mul, hderiv_val] using hcomp_congr
  refine ⟨⟨hcont, hsp_bd, fun x t ht ↦ ?_⟩, fun x ↦ heatMildSol_zero ε Γ x, fun x t ht ↦ ?_⟩
  · have hd := hderiv x t ht
    rwa [← timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht) hd] at hd
  · have htd := timeDeriv_eq_of_hasDerivWithinAt hT (Set.Ioc_subset_Icc_self ht) (hderiv x t ht)
    rw [htd, inner_zero_left, add_zero]
    ring

private lemma continuousOn_spatialGradVec_of_cont {n : ℕ} {T : ℝ} (_hT : 0 < T)
    {w : Euc n → ℝ → ℝ} (hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T))
    (hw_bd2 : HasBoundedSpatialDerivs n T 2 w) :
    ContinuousOn (Function.uncurry (spatialGradVec w)) (Set.univ ×ˢ Set.Icc 0 T) := by
  let M₂ : ℝ := spatialNorm n T 2 w
  have hM₂0 : 0 ≤ M₂ := spatialNorm_nonneg _ _ _ _
  have hcoord : ∀ i : Fin n,
      ContinuousOn
        (Function.uncurry (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x))
        (Set.univ ×ˢ Set.Icc 0 T) := by
    intro i
    rw [Metric.continuousOn_iff]
    rintro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ δ hδ
    let r : ℝ := δ / (3 * ((n : ℝ) * M₂ + 1))
    have hr_pos : 0 < r := div_pos hδ (by positivity)
    let e : Euc n := EuclideanSpace.single i 1
    have hdiff_approx : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
        |PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x -
          (w (x + r • e) t - w x t) / r| ≤ (n : ℝ) * M₂ * r := by
      intro x t ht
      let φ : ℝ → ℝ := fun s ↦
        w (x + s • e) t - s * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x
      let φ' : ℝ → ℝ := fun s ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) (x + s • e) -
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x
      have hw_cd2 := ((hasBoundedSpatialDerivs_iff _).mp hw_bd2).1 t ht
      have hderiv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
        have hw_d := (hw_cd2.differentiable (by norm_num) (x + s • e)).hasFDerivAt
        have hlin : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e s := by
          simpa using ((hasDerivAt_id s).smul_const e).const_add x
        have hd1 := hw_d.comp_hasDerivAt s hlin
        have hd2 := (hasDerivAt_id s).mul_const
          (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x)
        have hsub := hd1.sub hd2
        refine hsub.congr_deriv ?_
        simp only [one_mul, PaperLib.Analysis.PDE.partialDeriv_apply, φ', e]
      have hbd_φ' : ∀ s ∈ Set.Icc (0 : ℝ) r, ‖φ' s‖ ≤ (n : ℝ) * M₂ * r := fun s hs ↦ by
        have hm := hw_bd2.norm_partial_sub_le_mul_norm (s := 1)
          (α := (Pi.single i 1 : MultiIndex n))
          (MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_single_one (d := n) i]))
          (x + s • e) x ht le_rfl
        rw [spatialPartial_def, spatialPartial_def, MultiIndex.partialDerivAlpha_single_one,
          MultiIndex.partialDerivAlpha_single_one] at hm
        have hsub_pt : (x + s • e) - x = s • e := by abel
        rw [hsub_pt, norm_smul, Real.norm_eq_abs s, abs_of_nonneg hs.1,
          norm_single_one, mul_one] at hm
        calc
          ‖φ' s‖ ≤ (n : ℝ) * M₂ * s := hm
          _ ≤ (n : ℝ) * M₂ * r :=
              mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (Nat.cast_nonneg n) hM₂0)
      have hmvt' := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (hderiv s).differentiableAt)
        (fun s hs ↦ by rw [(hderiv s).deriv]; exact hbd_φ' s hs)
        ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hr_pos] at hmvt'
      have hφ_eq : φ r - φ 0 = (w (x + r • e) t - w x t) -
          r * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x := by
        simp only [φ, zero_smul, add_zero, zero_mul, sub_zero]; ring
      rw [hφ_eq] at hmvt'
      have hdiv : |((w (x + r • e) t - w x t) -
          r * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) / r| ≤ (n : ℝ) * M₂ * r := by
        rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        exact hmvt'
      have heq : ((w (x + r • e) t - w x t) -
          r * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) / r =
          -(PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x -
            (w (x + r • e) t - w x t) / r) := by
        field_simp [hr_pos.ne']; ring
      rwa [heq, abs_neg] at hdiv
    have hdiff_cont : ContinuousOn
        (fun p : Euc n × ℝ ↦ (w (p.1 + r • e) p.2 - w p.1 p.2) / r)
        (Set.univ ×ˢ Set.Icc 0 T) := by
      have h1 : ContinuousOn (fun p : Euc n × ℝ ↦ w (p.1 + r • e) p.2) (Set.univ ×ˢ Set.Icc 0 T) :=
        hw_cont.comp
          (Continuous.continuousOn ((continuous_fst.add continuous_const).prodMk continuous_snd))
          fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ⟨trivial, ht⟩
      exact (h1.sub hw_cont).div_const r
    obtain ⟨η, hη_pos, hη_bd⟩ := (Metric.continuousOn_iff.mp hdiff_cont) (x₀, t₀) ⟨trivial, ht₀⟩
      (δ / 3) (by positivity)
    refine ⟨η, hη_pos, fun ⟨x, t⟩ ⟨_, ht⟩ hdist ↦ ?_⟩
    have h1 := hdiff_approx x t ht
    have h2 := hdiff_approx x₀ t₀ ht₀
    have h3 : |(w (x + r • e) t - w x t) / r - (w (x₀ + r • e) t₀ - w x₀ t₀) / r| < δ / 3 := by
      simpa only [Real.dist_eq] using hη_bd (x, t) ⟨trivial, ht⟩ hdist
    have hlt_nMr : (n : ℝ) * M₂ * r < δ / 3 := by
      dsimp only [r]
      have hpos_d : (0 : ℝ) < (n : ℝ) * M₂ + 1 := by positivity
      calc
        (n : ℝ) * M₂ * (δ / (3 * ((n : ℝ) * M₂ + 1)))
          = ((n : ℝ) * M₂ / ((n : ℝ) * M₂ + 1)) * (δ / 3) := by field_simp
        _ < 1 * (δ / 3) :=
            mul_lt_mul_of_pos_right ((div_lt_one hpos_d).mpr (by linarith)) (by positivity)
        _ = δ / 3 := one_mul _
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
    have htri1 := abs_sub_le
      (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x)
      ((w (x + r • e) t - w x t) / r)
      (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t₀) x₀)
    have htri2 := abs_sub_le
      ((w (x + r • e) t - w x t) / r)
      ((w (x₀ + r • e) t₀ - w x₀ t₀) / r)
      (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t₀) x₀)
    rw [abs_sub_comm] at h2
    linarith
  have hvec : ContinuousOn (fun p : Euc n × ℝ ↦
      (WithLp.toLp 2 fun i : Fin n ↦
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y p.2) p.1 : Euc n))
      (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hcoord i))
  refine hvec.congr fun ⟨x, t⟩ _ ↦ ?_
  rw [Function.uncurry_apply_pair, spatialGradVec_def]

private lemma hasFiniteSpatialHolder_inner_zero {n : ℕ} {T α : ℝ} (hα0 : 0 ≤ α)
    {b v : Euc n → ℝ → Euc n}
    (hb : HasFiniteSpatialHolder n T 0 α b) (hv : HasFiniteSpatialHolder n T 0 α v) :
    HasFiniteSpatialHolder n T 0 α (fun x t ↦ inner ℝ (b x t) (v x t)) := by
  have hb_bd : HasBoundedSpatialDerivs n T 0 b := ((hasFiniteSpatialHolder_iff _).mp hb).1
  have hv_bd : HasBoundedSpatialDerivs n T 0 v := ((hasFiniteSpatialHolder_iff _).mp hv).1
  have hbd0 : HasBoundedSpatialDerivs n T 0 (fun x t ↦ inner ℝ (b x t) (v x t)) := by
    rw [hasBoundedSpatialDerivs_iff]
    refine ⟨fun t ht ↦ ?_, spatialNorm n T 0 b * spatialNorm n T 0 v, fun β hβ x t ht ↦ ?_⟩
    · have hb0 := ((hasBoundedSpatialDerivs_iff _).mp hb_bd).1 t ht
      have hv0 := ((hasBoundedSpatialDerivs_iff _).mp hv_bd).1 t ht
      rw [Nat.cast_zero, contDiff_zero] at hb0 hv0 ⊢
      exact hb0.inner hv0
    · have hβ0 : β = 0 := multiIndex_eq_zero_of_degree_eq_zero
        (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hβ))
      subst hβ0; rw [spatialPartial_zero, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_le_spatialNorm hb_bd x ht)
        (norm_le_spatialNorm hv_bd x ht) (norm_nonneg _) (spatialNorm_nonneg _ _ _ _))
  refine (hasFiniteSpatialHolder_iff _).mpr ⟨hbd0, fun _hα_ne ↦
    ⟨2 * spatialHolderNorm n T 0 α b * spatialNorm n T 0 v +
      2 * spatialNorm n T 0 b * spatialHolderNorm n T 0 α v, fun β hβ x y t ht _ _ ↦ ?_⟩⟩
  have hβ0 : β = 0 := multiIndex_eq_zero_of_degree_eq_zero
    (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hβ))
  subst hβ0; rw [spatialPartial_zero]
  have hb_pt := norm_partial_sub_le_mul_rpow hb hα0 (MultiIndex.zero_mem_degreeLeFinset n 0) x y ht
  have hv_pt := norm_partial_sub_le_mul_rpow hv hα0 (MultiIndex.zero_mem_degreeLeFinset n 0) x y ht
  rw [spatialPartial_zero, spatialPartial_zero] at hb_pt hv_pt
  have hdiff_eq : inner ℝ (b x t) (v x t) - inner ℝ (b y t) (v y t) =
      inner ℝ (b x t - b y t) (v x t) + inner ℝ (b y t) (v x t - v y t) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [spatialPartial_zero, Real.norm_eq_abs, hdiff_eq]
  calc
    |inner ℝ (b x t - b y t) (v x t) + inner ℝ (b y t) (v x t - v y t)|
      ≤ |inner ℝ (b x t - b y t) (v x t)| + |inner ℝ (b y t) (v x t - v y t)| := abs_add_le _ _
    _ ≤ ‖b x t - b y t‖ * ‖v x t‖ + ‖b y t‖ * ‖v x t - v y t‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (2 * spatialHolderNorm n T 0 α b * ‖x - y‖ ^ α) * spatialNorm n T 0 v +
          spatialNorm n T 0 b * (2 * spatialHolderNorm n T 0 α v * ‖x - y‖ ^ α) := by
        refine add_le_add
          (mul_le_mul hb_pt (norm_le_spatialNorm hv_bd x ht) (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two (spatialHolderNorm_nonneg _ _ _ _ _))
              (Real.rpow_nonneg (norm_nonneg _) _)))
          (mul_le_mul (norm_le_spatialNorm hb_bd y ht) hv_pt (norm_nonneg _)
            (spatialNorm_nonneg _ _ _ _))
    _ = (2 * spatialHolderNorm n T 0 α b * spatialNorm n T 0 v +
          2 * spatialNorm n T 0 b * spatialHolderNorm n T 0 α v) * ‖x - y‖ ^ α := by ring

/-- Mild representation theorem: every bounded classical solution of
`h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0` equals `heatMildSol ε (f - b · Dh)`. -/
theorem solvesViscousLin_eq_heatMildSol {n : ℕ} {T ε M_b α : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α < 1)
    {b : Euc n → ℝ → Euc n} (hb_cont : ContinuousOn (Function.uncurry b) (Set.univ ×ˢ Set.Icc 0 T))
    (_hb_bd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M_b)
    (hb_hol : HasFiniteSpatialHolder n T 0 α b)
    {f : Euc n → ℝ → ℝ} (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc 0 T))
    (hf_hol : HasFiniteSpatialHolder n T 0 α f)
    {h : Euc n → ℝ → ℝ} (hh : SolvesViscousLin n T ε b f h) :
    ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      h x t = heatMildSol ε (fun y s ↦ f y s - inner ℝ (b y s) (spatialGradVec h y s)) x t := by
  let Γ : Euc n → ℝ → ℝ := fun y s ↦ f y s - inner ℝ (b y s) (spatialGradVec h y s)
  have hDh_cont : ContinuousOn (Function.uncurry (spatialGradVec h)) (Set.univ ×ˢ Set.Icc 0 T) :=
    continuousOn_spatialGradVec_of_cont hT hh.classical.cont hh.classical.spatial_bd
  have hΓ_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T) :=
    hf_cont.sub (hb_cont.inner hDh_cont)
  have hDh_hol : HasFiniteSpatialHolder n T 0 α (spatialGradVec h) :=
    HasFiniteSpatialHolder.of_bounded_succ hh.classical.spatial_bd.spatialGradVec hα0.le hα1.le
  have hΓ_hol : HasFiniteSpatialHolder n T 0 α Γ :=
    hf_hol.sub (hasFiniteSpatialHolder_inner_zero hα0.le hb_hol hDh_hol)
  have hmild := heatMildSol_isClassical_of_holder hT hε hα0 hα1 hΓ_cont hΓ_hol
  have hh0 : SolvesViscousLin n T ε (fun _ _ ↦ 0) Γ h :=
    ⟨hh.classical, hh.init_zero, fun x t ht ↦ by
      rw [inner_zero_left, add_zero]
      have hpde := hh.eq_pde x t ht
      dsimp only [Γ]
      linarith⟩
  exact viscousLin_unique (M_b := 0) hT hε.le (fun _ _ _ ↦ by simp) hh0 hmild

end

end

end Papers.arxiv_2611_15678
