/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.EvolutionaryCancellations
import Papers.arxiv_2604_00681.EvolutionaryDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Evolutionary Cancellation Identities and Time-Derivative du Bois–Reymond

This module completes the cancellation infrastructure for `Theorem 1.10` (`\label{Th:uniq-time}`,
`\eqref{E4t}`–`\eqref{eq:justrho}`):

1. `lemma_evol_adapted_cancel`: exact vanishing `II(ρ, δ) = 0` of the variable-diffusion
   space-time mollification pairing `(cylEtaRhoDelta, cylVRhoDelta)`.
2. `lemma_evol_time_ibp_cancel`: exact vanishing `I(ρ) = 0` of the temporal
   integration-by-parts pairing `(cylEtaRho, cylVRho)`.
3. `ae_eq_zero_of_integral_cylTimeDeriv_mul_eq_zero`: du Bois–Reymond lemma on `𝕋^d × (0, T)` for
   temporal derivatives of smooth spatially periodic test functions vanishing at `t = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

section EvolutionaryCancellationIdentities

private lemma integrable_zeroExtIoo {T : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 T) volume) :
    Integrable (zeroExtIoo T f) volume := by
  have h_eq : zeroExtIoo T f = (Set.Ioo 0 T).indicator f := by
    funext t
    by_cases ht : t ∈ Set.Ioo 0 T <;>
      simp [zeroExtIoo_eq_self, zeroExtIoo_eq_zero, ht]
  rw [h_eq]
  exact hf.integrable_indicator measurableSet_Ioo

private lemma abs_timeConv_le_integral {K : ℝ → ℝ} (hKc : Continuous K)
    (hKs : HasCompactSupport K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℝ}, Integrable f volume → ∀ t : ℝ,
      |(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) t| ≤ C * ∫ s : ℝ, |f s| ∂volume := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_continuous_hasCompactSupport hKc hKs
  refine ⟨C, hC0, fun {f} hf t ↦ ?_⟩
  have hshift : Integrable (fun u : ℝ ↦ f (t - u)) volume :=
    (Measure.measurePreserving_sub_left volume t).integrable_comp_emb
      (Homeomorph.subLeft t).measurableEmbedding |>.mpr hf
  have hint_prod : Integrable (fun u : ℝ ↦ K u * f (t - u)) volume := by
    refine (hshift.norm.const_mul C).mono'
      (hKc.aestronglyMeasurable.mul hshift.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC u) (abs_nonneg _)
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc |∫ u : ℝ, K u * f (t - u)|
      ≤ ∫ u : ℝ, |K u * f (t - u)| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u : ℝ ↦ K u * f (t - u))
    _ ≤ ∫ u : ℝ, C * ‖f (t - u)‖ := by
          refine integral_mono hint_prod.norm (hshift.norm.const_mul C) fun u ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC u) (abs_nonneg _)
    _ = C * ∫ u : ℝ, |f (t - u)| := by
          simp only [Real.norm_eq_abs]; exact integral_const_mul _ _
    _ = C * ∫ s : ℝ, |f s| ∂volume := by
          rw [MeasureTheory.integral_sub_left_eq_self (fun s ↦ |f s|) volume t]

private lemma integral_abs_bwdTimeMoll_le {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : Integrable f volume) :
    ∫ s : ℝ, |bwdTimeMoll ρ f s| ∂volume ≤ ∫ s : ℝ, |f s| ∂volume := by
  have hm := memLp_one_iff_integrable.mpr hf
  have h1 := eLpNorm_bwdTimeMoll_le le_rfl hρ hm.aestronglyMeasurable
  have hm1 : Integrable (bwdTimeMoll ρ f) volume :=
    memLp_one_iff_integrable.mp (h1.trans_lt hm.eLpNorm_lt_top)
  have h_lhs : (eLpNorm (bwdTimeMoll ρ f) 1 volume).toReal =
      ∫ s : ℝ, |bwdTimeMoll ρ f s| ∂volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hm1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp [Real.norm_eq_abs]
  have h_rhs : (eLpNorm f 1 volume).toReal = ∫ s : ℝ, |f s| ∂volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [← h_lhs, ← h_rhs]
  exact ENNReal.toReal_mono hm.eLpNorm_lt_top.ne h1

private lemma continuous_cylLaplacian_of_contDiff {d : ℕ} {f : Euc d × ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) : Continuous (cylLaplacian f) := by
  have h_eq : cylLaplacian f = fun q : Euc d × ℝ ↦ ∑ i : Fin d,
      fderiv ℝ (fun p ↦ fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ), 0)) q
        (EuclideanSpace.single i (1 : ℝ), 0) := by
    funext ⟨x, t⟩
    have hf2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun y : Euc d ↦ f (y, t)) :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun y : Euc d ↦ f (y, t))) x :=
      (hf2.fderiv_right (m := (1 : ℕ∞)) le_rfl).differentiable (by simp) x
    rw [cylLaplacian, laplacian_eq_sum_partialDeriv hdiff2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let gᵢ : Euc d × ℝ → ℝ := fun p ↦ fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ), 0)
    have h1 : partialDeriv i (fun y : Euc d ↦ f (y, t)) = fun y : Euc d ↦ gᵢ (y, t) := by
      funext y
      have hsub : HasFDerivAt (fun x : Euc d ↦ (x, t))
          ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y)
      have hfd := ((hf.differentiable (by simp) (y, t)).hasFDerivAt.comp y hsub).fderiv
      change fderiv ℝ (fun x : Euc d ↦ f (x, t)) y = _ at hfd
      simp [partialDeriv, gᵢ, hfd]
    rw [h1]
    have hgᵢ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gᵢ :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hsubx : HasFDerivAt (fun x : Euc d ↦ (x, t))
        ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
    have hfd2 := ((hgᵢ.differentiable (by simp) (x, t)).hasFDerivAt.comp x hsubx).fderiv
    change fderiv ℝ (fun y : Euc d ↦ gᵢ (y, t)) x = _ at hfd2
    simp [partialDeriv, gᵢ, hfd2]
  rw [h_eq]
  have hterm : ∀ i : Fin d, Continuous (fun q : Euc d × ℝ ↦
      fderiv ℝ (fun p ↦ fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ), 0)) q
        (EuclideanSpace.single i (1 : ℝ), 0)) := fun i ↦ by
    have hgᵢ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p ↦ fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ), 0)) :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    exact (hgᵢ.continuous_fderiv (by simp)).clm_apply continuous_const
  fun_prop

private lemma continuous_cylGrad_of_contDiff2 {d : ℕ} {f : Euc d × ℝ → ℝ}
    (hf : ContDiff ℝ (2 : WithTop ℕ∞) f) : Continuous (cylGrad f) := by
  have h_eq : cylGrad f = fun q : Euc d × ℝ ↦ ∑ i : Fin d,
      (fderiv ℝ f q (EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ) := by
    funext ⟨x, t⟩
    rw [cylGrad]
    calc ∇ (fun y ↦ f (y, t)) x
        = ∑ i : Fin d, ((∇ (fun y ↦ f (y, t)) x) i) • EuclideanSpace.single i (1 : ℝ) :=
          euc_eq_sum_single _
      _ = ∑ i : Fin d, (fderiv ℝ f (x, t) (EuclideanSpace.single i (1 : ℝ), 0)) •
            EuclideanSpace.single i (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [gradient_apply_eq_partialDeriv, partialDeriv]
          have hsub : HasFDerivAt (fun y : Euc d ↦ (y, t))
              ((ContinuousLinearMap.id ℝ (Euc d)).prod 0) x :=
            (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
          have hfd := ((hf.differentiable (by simp) (x, t)).hasFDerivAt.comp x hsub).fderiv
          change fderiv ℝ (fun y : Euc d ↦ f (y, t)) x = _ at hfd
          simp [hfd]
  rw [h_eq]
  have hterm : ∀ i : Fin d, Continuous (fun q : Euc d × ℝ ↦
      (fderiv ℝ f q (EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ)) := fun i ↦
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
  fun_prop

private lemma aestronglyMeasurable_cylLaplacian_adaptedV {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun q : Euc d × ℝ ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, q.2))) q.1)
      (cylinderMeasure d T) := by
  let W₀ : Euc d × ℝ → ℝ := fun q ↦ zeroExtIoo T (fun s ↦ w (q.1, s)) q.2
  have hW₀ : Integrable W₀ ((torusMeasure d).prod volume) := integrable_zeroExtIoo_prod hw
  have hW₀_1 := integrable_periodicMollify_prod hδ hW₀
  let K_top := contDiff_spatialMollKernel (d := d) hδ
  have hKs : HasCompactSupport (spatialMollKernel d δ hδ) := hasCompactSupport_spatialMollKernel hδ
  have h_sum_asm : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ ∑ i : Fin d,
      (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ (fun z ↦ periodicMollify δ hδ (fun u ↦ W₀ (u, q.2)) z) (wrapUnit y))) q.1)
      ((torusMeasure d).prod volume) := by
    have hsum_fn : (fun q : Euc d × ℝ ↦ ∑ i : Fin d,
        (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ (fun z ↦ periodicMollify δ hδ (fun u ↦ W₀ (u, q.2)) z) (wrapUnit y))) q.1) =
        ∑ i : Fin d, fun q : Euc d × ℝ ↦
          (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
            ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun y ↦ (fun z ↦ periodicMollify δ hδ (fun u ↦ W₀ (u, q.2)) z) (wrapUnit y))) q.1 := by
      funext q; simp [Finset.sum_apply]
    rw [hsum_fn]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    have hfd_top := K_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h_di_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (partialDeriv i (spatialMollKernel d δ hδ)) := hfd_top.clm_apply contDiff_const
    have hci2 : Continuous (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ))) :=
      (h_di_top.continuous_fderiv (by simp)).clm_apply continuous_const
    exact aestronglyMeasurable_spatialConv_prod hci2 hW₀_1
  have h_mono : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ ∑ i : Fin d,
      (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ (fun z ↦ periodicMollify δ hδ (fun u ↦ W₀ (u, q.2)) z) (wrapUnit y))) q.1)
      (cylinderMeasure d T) := by
    rw [cylinderMeasure]
    exact h_sum_asm.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine h_mono.congr ?_
  have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
      s ∈ Set.Ioo 0 T ∧ Integrable (fun y ↦ w (y, s)) (torusMeasure d) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw.prod_left_ae] with s hs hsw
    exact ⟨hs, hsw⟩
  filter_upwards [ae_prod_of_ae_snd hae_s] with ⟨x, s⟩ ⟨hs_mem, hs_w⟩
  have hW_eq : (fun y ↦ W₀ (y, s)) = fun y ↦ w (y, s) :=
    funext fun y ↦ zeroExtIoo_eq_self hs_mem
  have hcd := isPeriodicContDiff_adaptedV hδ hs_w
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (adaptedV δ hδ (fun y ↦ w (y, s)))) x :=
    (hcd.1.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiable
      (by simp) x
  rw [laplacian_eq_sum_partialDeriv hdiff2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g₁ := periodicMollify δ hδ (fun y ↦ w (y, s))
  have hg₁ : Integrable g₁ (torusMeasure d) :=
    memLp_one_iff_integrable.mp ((eLpNorm_periodicMollify_le le_rfl hδ
      (memLp_one_iff_integrable.mpr hs_w)).trans_lt
      (memLp_one_iff_integrable.mpr hs_w).eLpNorm_lt_top)
  have hKc : ContDiff ℝ (1 : ℕ∞) (spatialMollKernel d δ hδ) :=
    K_top.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : partialDeriv i (adaptedV δ hδ (fun y ↦ w (y, s))) =
      partialDeriv i (spatialMollKernel d δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (g₁ ∘ wrapUnit) := by
    funext y
    rw [adaptedV_eq, doublePeriodicMollify_eq]
    change partialDeriv i (periodicMollify δ hδ g₁) y = _
    rw [periodicMollify_eq_convolution, partialDeriv_convolution_left_periodic hKc hKs hg₁ i y]
  have hfd_i := K_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h_di_1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv i (spatialMollKernel d δ hδ)) :=
    (hfd_i.clm_apply contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [h1, partialDeriv_convolution_left_periodic h_di_1 (hasCompactSupport_partialDeriv hKs i)
    hg₁ i x]
  simp only [hW_eq]
  rfl

private lemma integrable_adaptedV_laplacian_slice_t {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d) :
    Integrable (fun r : ℝ ↦
      zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) r) volume ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∫ r : ℝ, |zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) r| ∂volume ≤
          C * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T) := by
  let W₀ : Euc d × ℝ → ℝ := fun q ↦ zeroExtIoo T (fun s ↦ w (q.1, s)) q.2
  have hW₀ : Integrable W₀ ((torusMeasure d).prod volume) := integrable_zeroExtIoo_prod hw
  have hW₀_1 := integrable_periodicMollify_prod hδ hW₀
  let K_top := contDiff_spatialMollKernel (d := d) hδ
  have hKs : HasCompactSupport (spatialMollKernel d δ hδ) := hasCompactSupport_spatialMollKernel hδ
  let g := hW₀_1.aestronglyMeasurable.mk
    (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ W₀ (y, q.2)) q.1)
  have hg_sm : StronglyMeasurable g := hW₀_1.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq : (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ W₀ (y, q.2)) q.1) =ᵐ[
      (torusMeasure d).prod volume] g := hW₀_1.aestronglyMeasurable.ae_eq_mk
  have hae_s_g : ∀ᵐ s ∂volume,
      (fun y ↦ periodicMollify δ hδ (fun z ↦ W₀ (z, s)) y) =ᵐ[torusMeasure d]
        fun y ↦ g (y, s) := ae_ae_swap_of_ae_prod hg_eq
  have hae_W₀_s : ∀ᵐ s ∂volume, Integrable (fun y ↦ W₀ (y, s)) (torusMeasure d) :=
    hW₀.prod_left_ae
  let F_sm : ℝ → ℝ := fun s ↦ ∑ i : Fin d,
    ∫ y : Euc d, partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) y *
      g (wrapUnit (x - y), s)
  have hF_sm : StronglyMeasurable F_sm := by
    rw [show F_sm = ∑ i : Fin d, fun s : ℝ ↦
        ∫ y : Euc d, partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) y *
          g (wrapUnit (x - y), s) by funext s; simp [F_sm, Finset.sum_apply]]
    refine Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin d)) fun i _ ↦ ?_
    have hfd_top := K_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h_di_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (partialDeriv i (spatialMollKernel d δ hδ)) := hfd_top.clm_apply contDiff_const
    have hci2 : Continuous (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ))) :=
      (h_di_top.continuous_fderiv (by simp)).clm_apply continuous_const
    have hmap : Measurable (fun q : ℝ × Euc d ↦ (wrapUnit (x - q.2), q.1)) :=
      (measurable_wrapUnit.comp (measurable_const.sub measurable_snd)).prodMk measurable_fst
    exact ((hci2.comp continuous_snd).stronglyMeasurable.mul
      (hg_sm.comp_measurable hmap)).integral_prod_right'
  have hae_eq : (fun r : ℝ ↦
      zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) r) =ᵐ[volume] F_sm := by
    filter_upwards [hae_s_g, hae_W₀_s] with s hs_g hs_W
    have h_lap_eq : zeroExtIoo T (fun r ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, r))) x) s =
        Δ (adaptedV δ hδ (fun y ↦ W₀ (y, s))) x := by
      by_cases hs : s ∈ Set.Ioo 0 T
      · rw [zeroExtIoo_eq_self hs]
        have hw_eq : (fun y ↦ w (y, s)) = (fun y ↦ W₀ (y, s)) :=
          funext fun y ↦ (zeroExtIoo_eq_self (f := fun r ↦ w (y, r)) hs).symm
        rw [hw_eq]
      · rw [zeroExtIoo_eq_zero hs]
        have hzero : adaptedV δ hδ (fun y ↦ W₀ (y, s)) = fun _ ↦ 0 := by
          funext z
          simp [W₀, zeroExtIoo_eq_zero hs, adaptedV_eq, doublePeriodicMollify_eq,
            periodicMollify_eq_convolution, convolution_def]
        rw [hzero]
        have h0_diff : DifferentiableAt ℝ (fderiv ℝ (fun _ : Euc d ↦ (0 : ℝ))) x :=
          ((contDiff_const (n := (2 : WithTop ℕ∞))).fderiv_right (m := (1 : ℕ∞))
            le_rfl).differentiable (by simp) x
        have hpi0 : ∀ i : Fin d, partialDeriv i (fun _ : Euc d ↦ (0 : ℝ)) = fun _ ↦ 0 :=
          fun i ↦ funext fun y ↦ by simp [partialDeriv]
        have hlap0 : Δ (fun _ : Euc d ↦ (0 : ℝ)) x = 0 := by
          rw [laplacian_eq_sum_partialDeriv h0_diff]
          simp [partialDeriv, hpi0]
        exact hlap0.symm
    rw [h_lap_eq]
    have hcd := isPeriodicContDiff_adaptedV hδ hs_W
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (adaptedV δ hδ (fun y ↦ W₀ (y, s)))) x :=
      (hcd.1.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiable
        (by simp) x
    rw [laplacian_eq_sum_partialDeriv hdiff2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let g₁ := periodicMollify δ hδ (fun y ↦ W₀ (y, s))
    have hg₁ : Integrable g₁ (torusMeasure d) :=
      memLp_one_iff_integrable.mp ((eLpNorm_periodicMollify_le le_rfl hδ
        (memLp_one_iff_integrable.mpr hs_W)).trans_lt
        (memLp_one_iff_integrable.mpr hs_W).eLpNorm_lt_top)
    have hKc : ContDiff ℝ (1 : ℕ∞) (spatialMollKernel d δ hδ) :=
      K_top.of_le (WithTop.coe_le_coe.mpr le_top)
    have h1 : partialDeriv i (adaptedV δ hδ (fun y ↦ W₀ (y, s))) =
        partialDeriv i (spatialMollKernel d δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (g₁ ∘ wrapUnit) := by
      funext y
      rw [adaptedV_eq, doublePeriodicMollify_eq]
      change partialDeriv i (periodicMollify δ hδ g₁) y = _
      rw [periodicMollify_eq_convolution, partialDeriv_convolution_left_periodic hKc hKs hg₁ i y]
    have hfd_i := K_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h_di_1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv i (spatialMollKernel d δ hδ)) :=
      (hfd_i.clm_apply contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [h1, partialDeriv_convolution_left_periodic h_di_1 (hasCompactSupport_partialDeriv hKs i)
      hg₁ i x]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hwrap_s := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_wrapUnit_of_ae_torusMeasure hs_g)
    filter_upwards [hwrap_s] with y hy
    dsimp only [Function.comp_apply, g₁] at hy ⊢
    rw [hy]
  obtain ⟨C, hC0, hC⟩ := norm_laplacian_adaptedV_le (d := d) hδ
  have hbd_int : Integrable (fun s : ℝ ↦ C * ∫ z in unitCube d, |W₀ (z, s)|) volume := by
    have h1 : Integrable (fun s : ℝ ↦ ∫ z in unitCube d, ‖W₀ (z, s)‖) volume := by
      simpa [← torusMeasure_eq] using hW₀.norm.integral_prod_right
    simpa [Real.norm_eq_abs] using h1.const_mul C
  have hint_slice : Integrable (fun r : ℝ ↦
      zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) r) volume := by
    refine hbd_int.mono' (hF_sm.aestronglyMeasurable.congr hae_eq.symm) ?_
    filter_upwards [hae_W₀_s] with s hs_W
    rw [Real.norm_eq_abs]
    by_cases hs : s ∈ Set.Ioo 0 T
    · rw [zeroExtIoo_eq_self hs]
      have hs_w : Integrable (fun y ↦ w (y, s)) (torusMeasure d) :=
        hs_W.congr (ae_of_all _ fun y ↦ zeroExtIoo_eq_self hs)
      calc |Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x|
          ≤ C * ∫ z in unitCube d, |w (z, s)| := hC (fun y ↦ w (y, s)) hs_w x
        _ = C * ∫ z in unitCube d, |W₀ (z, s)| := by
            congr 1; exact setIntegral_congr_fun (measurableSet_unitCube d)
              fun z _ ↦ by dsimp only [W₀]; rw [zeroExtIoo_eq_self hs]
    · rw [zeroExtIoo_eq_zero hs, abs_zero]
      exact mul_nonneg hC0 (integral_nonneg fun _ ↦ abs_nonneg _)
  refine ⟨hint_slice, C, hC0, ?_⟩
  have h_le : ∫ r : ℝ, |zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) r| ∂volume ≤
      ∫ s : ℝ, C * ∫ z in unitCube d, |W₀ (z, s)| ∂volume := by
    refine integral_mono_ae hint_slice.norm hbd_int ?_
    filter_upwards [hae_W₀_s] with s hs_W
    by_cases hs : s ∈ Set.Ioo 0 T
    · rw [zeroExtIoo_eq_self hs]
      have hs_w : Integrable (fun y ↦ w (y, s)) (torusMeasure d) :=
        hs_W.congr (ae_of_all _ fun y ↦ zeroExtIoo_eq_self hs)
      simpa [W₀, zeroExtIoo_eq_self hs] using hC (fun y ↦ w (y, s)) hs_w x
    · rw [zeroExtIoo_eq_zero hs, abs_zero]
      exact mul_nonneg hC0 (integral_nonneg fun _ ↦ abs_nonneg _)
  refine h_le.trans_eq ?_
  rw [integral_const_mul]
  congr 1
  calc ∫ s : ℝ, ∫ z in unitCube d, |W₀ (z, s)| ∂volume
      = ∫ z : Euc d, ∫ s : ℝ, |W₀ (z, s)| ∂volume ∂(torusMeasure d) := by
          simp only [← torusMeasure_eq, ← Real.norm_eq_abs]
          exact (integral_integral_swap hW₀.norm).symm
    _ = ∫ z : Euc d, ∫ s in Set.Ioo 0 T, |w (z, s)| ∂volume ∂(torusMeasure d) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have h_ind : (fun s : ℝ ↦ |zeroExtIoo T (fun r ↦ w (z, r)) s|) =
              (Set.Ioo 0 T).indicator (fun s ↦ |w (z, s)|) := by
            funext s
            by_cases hs : s ∈ Set.Ioo 0 T
            · simp [zeroExtIoo_eq_self hs, hs]
            · simp [zeroExtIoo_eq_zero hs, hs]
          change (∫ s : ℝ, |zeroExtIoo T (fun r ↦ w (z, r)) s| ∂volume) = _
          rw [h_ind, integral_indicator measurableSet_Ioo]
    _ = ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T) := by
          rw [cylinderMeasure]
          exact (integral_prod _ hw.norm).symm

/-- **Evolutionary variable-diffusion cancellation (`II(ρ, δ) = 0`)**: exact space-time
vanishing for `(cylEtaRhoDelta, cylVRhoDelta)` via `cylLaplacian_cylVRhoDelta_eq_bwd`,
temporal `bwdTimeMoll`/`fwdTimeMoll` adjointness, and `lemma_2_6_adapted_mollification_cancel`. -/
theorem lemma_evol_adapted_cancel {d : ℕ} {T ρ δ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (hδ : 0 < δ)
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x)
    {r γ : ENNReal} (hr : 1 ≤ r) (hr_top : r ≠ ⊤) (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤)
    {z w : Euc d × ℝ → ℝ} (hz : MemLp z r (cylinderMeasure d T))
    (hw : MemCylinderSpaceW1p T γ w) :
    ∫ q, (a q.1 * z q * cylLaplacian (cylVRhoDelta T ρ δ hδ w) q +
      ⟪cylWeakGrad T w q, cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) q⟫_ℝ)
      ∂(cylinderMeasure d T) = 0 := by
  have hz_int : Integrable z (cylinderMeasure d T) := hz.integrable hr
  have hw_int : Integrable w (cylinderMeasure d T) := hw.1.integrable hγ
  have hgw_lp : MemLp (cylWeakGrad T w) γ (cylinderMeasure d T) := hw.memLp_grad hT
  have hgw_int : Integrable (cylWeakGrad T w) (cylinderMeasure d T) := hgw_lp.integrable hγ
  obtain ⟨Ma, hMa0, hMa⟩ := ha.of_le bot_le |>.bounded
  have ha_bd : ∀ y : Euc d, |a y| ≤ Ma := fun y ↦ by simpa [Real.norm_eq_abs] using hMa y
  have ha_cont : Continuous (fun q : Euc d × ℝ ↦ a q.1) :=
    (ha.of_le bot_le).1.continuous.comp continuous_fst
  let P₁ : Euc d × ℝ → ℝ := fun q ↦ a q.1 * z q * cylLaplacian (cylVRhoDelta T ρ δ hδ w) q
  let P₂ : Euc d × ℝ → ℝ := fun q ↦
    ⟪cylWeakGrad T w q, cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) q⟫_ℝ
  let Q₁ : Euc d × ℝ → ℝ := fun q ↦
    a q.1 * cylEtaRho T ρ z q * Δ (adaptedV δ hδ (fun y ↦ w (y, q.2))) q.1
  obtain ⟨C_bwd, hCb0, hCb⟩ := abs_timeConv_le_integral
    (contDiff_bwdTimeKernel ρ).continuous (hasCompactSupport_bwdTimeKernel hρ)
  obtain ⟨C_fwd, hCf0, hCf⟩ := abs_timeConv_le_integral
    (contDiff_fwdTimeKernel ρ).continuous (hasCompactSupport_fwdTimeKernel hρ)
  obtain ⟨C_lap, hCl0, hCl⟩ := norm_laplacian_adaptedV_le (d := d) hδ
  obtain ⟨C_grad, hCg0, hCg⟩ := norm_grad_doublePeriodicMollify_le (d := d) hδ
  have hP₁_int : Integrable P₁ (cylinderMeasure d T) := by
    have hcont_lap : Continuous (cylLaplacian (cylVRhoDelta T ρ δ hδ w)) :=
      continuous_cylLaplacian_of_contDiff (isCylinderContDiff_cylVRhoDelta hρ hδ hw_int).1
    have h_lap_bd : ∀ x t, |cylLaplacian (cylVRhoDelta T ρ δ hδ w) (x, t)| ≤
        C_bwd * (C_lap * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T)) := fun x t ↦ by
      rw [cylLaplacian_cylVRhoDelta_eq_bwd hρ hδ hw_int x t]
      let Gx : ℝ → ℝ := fun r ↦ zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) r
      have hGx_int' : Integrable Gx volume :=
        (integrable_adaptedV_laplacian_slice_t hδ hw_int x).1
      have hbGx : Integrable (bwdTimeMoll ρ Gx) volume :=
        memLp_one_iff_integrable.mp ((eLpNorm_bwdTimeMoll_le le_rfl hρ
          hGx_int'.aestronglyMeasurable).trans_lt
          (memLp_one_iff_integrable.mpr hGx_int').eLpNorm_lt_top)
      have h_norm_Gx : ∫ s : ℝ, |Gx s| ∂volume ≤
          C_lap * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T) := by
        have hbd1 : ∫ s : ℝ, |Gx s| ∂volume ≤ ∫ s : ℝ, C_lap * ∫ z in unitCube d,
            |zeroExtIoo T (fun r ↦ w (z, r)) s| ∂volume := by
          let W₀ : Euc d × ℝ → ℝ := fun q ↦ zeroExtIoo T (fun r ↦ w (q.1, r)) q.2
          have hW₀ := integrable_zeroExtIoo_prod hw_int
          have hbd_int : Integrable (fun s : ℝ ↦ C_lap * ∫ z in unitCube d, |W₀ (z, s)|)
              volume := by
            simpa [← torusMeasure_eq, Real.norm_eq_abs] using
              (hW₀.norm.integral_prod_right).const_mul C_lap
          refine integral_mono_ae hGx_int'.norm hbd_int ?_
          filter_upwards [hW₀.prod_left_ae] with s hs_W
          by_cases hs : s ∈ Set.Ioo 0 T
          · rw [show Gx s = Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x from zeroExtIoo_eq_self hs]
            have hs_w : Integrable (fun y ↦ w (y, s)) (torusMeasure d) :=
              hs_W.congr (ae_of_all _ fun y ↦ zeroExtIoo_eq_self hs)
            simpa [W₀, zeroExtIoo_eq_self hs] using hCl (fun y ↦ w (y, s)) hs_w x
          · rw [show Gx s = 0 from zeroExtIoo_eq_zero hs, abs_zero]
            exact mul_nonneg hCl0 (integral_nonneg fun _ ↦ abs_nonneg _)
        refine hbd1.trans_eq ?_
        rw [integral_const_mul]
        congr 1
        have hW₀ := integrable_zeroExtIoo_prod hw_int
        calc ∫ s : ℝ, ∫ z in unitCube d, |zeroExtIoo T (fun r ↦ w (z, r)) s| ∂volume
            = ∫ z : Euc d, ∫ s : ℝ, |zeroExtIoo T (fun r ↦ w (z, r)) s| ∂volume
                ∂(torusMeasure d) := by
                simp only [← torusMeasure_eq, ← Real.norm_eq_abs]
                exact (integral_integral_swap hW₀.norm).symm
          _ = ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T) := by
                rw [cylinderMeasure]
                symm
                refine (integral_prod _ hw_int.norm).trans ?_
                refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
                dsimp only
                simp only [Real.norm_eq_abs]
                have h_ind : (fun s : ℝ ↦ |zeroExtIoo T (fun r ↦ w (z, r)) s|) =
                    (Set.Ioo 0 T).indicator (fun s ↦ |w (z, s)|) := by
                  funext s; by_cases hs : s ∈ Set.Ioo 0 T <;>
                    simp [zeroExtIoo_eq_self, zeroExtIoo_eq_zero, hs]
                change _ = ∫ s : ℝ, |zeroExtIoo T (fun r ↦ w (z, r)) s| ∂volume
                rw [h_ind, integral_indicator measurableSet_Ioo]
      calc |bwdTimeMoll ρ (bwdTimeMoll ρ Gx) t|
          ≤ C_bwd * ∫ s : ℝ, |bwdTimeMoll ρ Gx s| ∂volume := by
              simpa [bwdTimeMoll_eq_convolution] using hCb hbGx t
        _ ≤ C_bwd * ∫ s : ℝ, |Gx s| ∂volume :=
              mul_le_mul_of_nonneg_left (integral_abs_bwdTimeMoll_le hρ hGx_int') hCb0
        _ ≤ C_bwd * (C_lap * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T)) :=
              mul_le_mul_of_nonneg_left h_norm_Gx hCb0
    let M₁ : ℝ := Ma * (C_bwd * (C_lap * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T)))
    refine (hz_int.norm.const_mul M₁).mono'
      ((ha_cont.aestronglyMeasurable.mul hz_int.aestronglyMeasurable).mul
        hcont_lap.aestronglyMeasurable) (ae_of_all _ fun ⟨x, t⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := ha_bd x
    have h2 := h_lap_bd x t
    have hM1 : 0 ≤ C_bwd * (C_lap * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T)) :=
      mul_nonneg hCb0 (mul_nonneg hCl0 (integral_nonneg fun _ ↦ abs_nonneg _))
    calc |a x| * |z (x, t)| * |cylLaplacian (cylVRhoDelta T ρ δ hδ w) (x, t)|
        ≤ (Ma * |z (x, t)|) * (C_bwd * (C_lap * ∫ q : Euc d × ℝ, |w q| ∂(cylinderMeasure d T))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2 (abs_nonneg _)
            (mul_nonneg hMa0 (abs_nonneg _))
      _ = M₁ * ‖z (x, t)‖ := by rw [Real.norm_eq_abs]; ring
  have heta := (memLp_cylEtaRho hρ hr hr_top hz.aestronglyMeasurable hz).1
  have heta_int : Integrable (cylEtaRho T ρ z) (cylinderMeasure d T) := heta.integrable hr
  have hP₂_int : Integrable P₂ (cylinderMeasure d T) := by
    have h_a_eta_cd : ContDiff ℝ (2 : WithTop ℕ∞)
        (fun p : Euc d × ℝ ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) :=
      ((ha.1.comp contDiff_fst).mul
        (isCylinderContDiff_cylEtaRhoDelta ha ha_pos hρ hδ hz_int).1)
    have hcont_g : Continuous (cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p)) :=
      continuous_cylGrad_of_contDiff2 h_a_eta_cd
    let M₂ : ℝ := C_grad * (Ma * (C_fwd * ∫ q : Euc d × ℝ, |z q| ∂(cylinderMeasure d T)))
    have hM2_ae : ∀ᵐ (p : Euc d × ℝ) ∂(cylinderMeasure d T),
        ‖cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) p‖ ≤ M₂ := by
      have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
          Integrable (fun y ↦ cylEtaRho T ρ z (y, s)) (torusMeasure d) := heta_int.prod_left_ae
      have h_z_y_int : ∀ᵐ y ∂(torusMeasure d),
          Integrable (fun r : ℝ ↦ zeroExtIoo T (fun s ↦ z (y, s)) r) volume := by
        filter_upwards [hz_int.prod_right_ae] with y hy
        exact integrable_zeroExtIoo hy
      have h_eta_bd_y : ∀ᵐ y ∂(torusMeasure d), ∀ s : ℝ,
          |cylEtaRho T ρ z (y, s)| ≤ C_fwd * ∫ r in Set.Ioo 0 T, |z (y, r)| := by
        filter_upwards [h_z_y_int] with y hy s
        let Z₁ := fwdTimeMoll ρ (zeroExtIoo T (fun r ↦ z (y, r)))
        have hZ1 : Integrable Z₁ volume :=
          memLp_one_iff_integrable.mp ((eLpNorm_fwdTimeMoll_le le_rfl hρ
            hy.aestronglyMeasurable).trans_lt (memLp_one_iff_integrable.mpr hy).eLpNorm_lt_top)
        have hZ1_le : ∫ u : ℝ, |Z₁ u| ∂volume ≤ ∫ u : ℝ, |zeroExtIoo T (fun r ↦ z (y, r)) u|
            ∂volume := by
          have hm := memLp_one_iff_integrable.mpr hy
          have h1 := eLpNorm_fwdTimeMoll_le le_rfl hρ hm.aestronglyMeasurable
          have h_l : (eLpNorm Z₁ 1 volume).toReal = ∫ u : ℝ, |Z₁ u| ∂volume := by
            rw [eLpNorm_one_eq_lintegral_eNorm hZ1.aestronglyMeasurable,
              ← ofReal_integral_norm_eq_lintegral_eNorm hZ1,
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
            simp [Real.norm_eq_abs]
          have h_r : (eLpNorm (zeroExtIoo T fun r ↦ z (y, r)) 1 volume).toReal =
              ∫ u : ℝ, |zeroExtIoo T (fun r ↦ z (y, r)) u| ∂volume := by
            rw [eLpNorm_one_eq_lintegral_eNorm hy.aestronglyMeasurable,
              ← ofReal_integral_norm_eq_lintegral_eNorm hy,
              ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
            simp [Real.norm_eq_abs]
          rw [← h_l, ← h_r]
          exact ENNReal.toReal_mono hm.eLpNorm_lt_top.ne h1
        calc |cylEtaRho T ρ z (y, s)|
            = |fwdTimeMoll ρ Z₁ s| := rfl
          _ ≤ C_fwd * ∫ u : ℝ, |Z₁ u| ∂volume := by
              simpa [fwdTimeMoll_eq_convolution] using hCf hZ1 s
          _ ≤ C_fwd * ∫ u : ℝ, |zeroExtIoo T (fun r ↦ z (y, r)) u| ∂volume :=
              mul_le_mul_of_nonneg_left hZ1_le hCf0
          _ = C_fwd * ∫ r in Set.Ioo 0 T, |z (y, r)| := by
              congr 1
              have h_ind : (fun u : ℝ ↦ |zeroExtIoo T (fun r ↦ z (y, r)) u|) =
                  (Set.Ioo 0 T).indicator (fun r ↦ |z (y, r)|) := by
                funext u; by_cases hu : u ∈ Set.Ioo 0 T <;>
                  simp [zeroExtIoo_eq_self, zeroExtIoo_eq_zero, hu]
              rw [h_ind, integral_indicator measurableSet_Ioo]
      have h_all_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), ∀ x : Euc d,
          ‖cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) (x, s)‖ ≤ M₂ := by
        filter_upwards [hae_s] with s hs_eta x
        have ha_eta_int :
            Integrable (fun y ↦ a y * cylEtaRho T ρ z (y, s)) (torusMeasure d) := by
          refine (hs_eta.norm.const_mul Ma).mono'
            ((ha.of_le bot_le).1.continuous.aestronglyMeasurable.mul hs_eta.aestronglyMeasurable)
            (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (ha_bd y) (abs_nonneg _)
        have h_slice_eq : (fun y : Euc d ↦ a y * cylEtaRhoDelta T a ρ δ hδ z (y, s)) =
            doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, s)) := by
          funext y
          rw [cylEtaRhoDelta, adaptedEta_eq]
          field_simp [(ha_pos y).ne']
        rw [cylGrad, h_slice_eq]
        have hbd_g := hCg (fun y ↦ a y * cylEtaRho T ρ z (y, s)) ha_eta_int x
        have h_int_a : ∫ y in unitCube d, |a y * cylEtaRho T ρ z (y, s)| ≤
            Ma * ∫ y in unitCube d, |cylEtaRho T ρ z (y, s)| := by
          simp only [← torusMeasure_eq, ← Real.norm_eq_abs, ← integral_const_mul]
          refine integral_mono ha_eta_int.norm (hs_eta.norm.const_mul Ma) fun y ↦ ?_
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (ha_bd y) (abs_nonneg _)
        have h_int_eta : ∫ y in unitCube d, |cylEtaRho T ρ z (y, s)| ≤
            C_fwd * ∫ q : Euc d × ℝ, |z q| ∂(cylinderMeasure d T) := by
          have h_mono : ∫ y in unitCube d, |cylEtaRho T ρ z (y, s)| ≤
              ∫ y in unitCube d, C_fwd * ∫ r in Set.Ioo 0 T, |z (y, r)| := by
            have hz_proj : Integrable (fun y : Euc d ↦ ∫ r in Set.Ioo 0 T, |z (y, r)|)
                (torusMeasure d) := by
              simpa [cylinderMeasure, Real.norm_eq_abs] using hz_int.norm.integral_prod_left
            refine integral_mono_ae hs_eta.norm (hz_proj.const_mul C_fwd) ?_
            filter_upwards [h_eta_bd_y] with y hy
            simpa [Real.norm_eq_abs] using hy s
          refine h_mono.trans_eq ?_
          rw [← torusMeasure_eq, integral_const_mul]
          congr 1
          rw [cylinderMeasure]
          simpa [Real.norm_eq_abs] using (integral_prod _ hz_int.norm).symm
        calc ‖∇ (doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, s))) x‖
            ≤ C_grad * ∫ y in unitCube d, |a y * cylEtaRho T ρ z (y, s)| := hbd_g
          _ ≤ C_grad * (Ma * ∫ y in unitCube d, |cylEtaRho T ρ z (y, s)|) :=
              mul_le_mul_of_nonneg_left h_int_a hCg0
          _ ≤ C_grad * (Ma * (C_fwd * ∫ q : Euc d × ℝ, |z q| ∂(cylinderMeasure d T))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_int_eta hMa0) hCg0
      exact (ae_prod_of_ae_snd h_all_s).mono fun ⟨x, s⟩ hs ↦ hs x
    refine (hgw_int.norm.const_mul M₂).mono'
      (hgw_int.aestronglyMeasurable.inner hcont_g.aestronglyMeasurable) ?_
    filter_upwards [hM2_ae] with q hq
    rw [Real.norm_eq_abs]
    calc |⟪cylWeakGrad T w q, cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) q⟫_ℝ|
        ≤ ‖cylWeakGrad T w q‖ * ‖cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) q‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖cylWeakGrad T w q‖ * M₂ := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ = M₂ * ‖cylWeakGrad T w q‖ := mul_comm _ _
  have hQ₁_int : Integrable Q₁ (cylinderMeasure d T) := by
    have hQ₁_asm : AEStronglyMeasurable Q₁ (cylinderMeasure d T) :=
      (ha_cont.aestronglyMeasurable.mul heta.aestronglyMeasurable).mul
        (aestronglyMeasurable_cylLaplacian_adaptedV hδ hw_int)
    let f₁ : Euc d → ℝ := fun x ↦ Ma * (C_fwd * ∫ r in Set.Ioo 0 T, |z (x, r)|)
    let g₁ : ℝ → ℝ := fun s ↦ C_lap * ∫ y in unitCube d, |w (y, s)|
    have hf₁_int : Integrable f₁ (torusMeasure d) := by
      have hz_proj : Integrable (fun x : Euc d ↦ ∫ r in Set.Ioo 0 T, |z (x, r)|)
          (torusMeasure d) := by
        simpa [cylinderMeasure, Real.norm_eq_abs] using hz_int.norm.integral_prod_left
      exact (hz_proj.const_mul C_fwd).const_mul Ma
    have hg₁_int : Integrable g₁ (volume.restrict (Set.Ioo 0 T)) := by
      have hw_proj : Integrable (fun s : ℝ ↦ ∫ y in unitCube d, |w (y, s)|)
          (volume.restrict (Set.Ioo 0 T)) := by
        simpa [cylinderMeasure, ← torusMeasure_eq, Real.norm_eq_abs] using
          hw_int.norm.integral_prod_right
      exact hw_proj.const_mul C_lap
    have h_z_y_int : ∀ᵐ y ∂(torusMeasure d),
        Integrable (fun r : ℝ ↦ zeroExtIoo T (fun s ↦ z (y, s)) r) volume := by
      filter_upwards [hz_int.prod_right_ae] with y hy
      exact integrable_zeroExtIoo hy
    have h_eta_bd_y : ∀ᵐ y ∂(torusMeasure d), ∀ s : ℝ,
        |cylEtaRho T ρ z (y, s)| ≤ C_fwd * ∫ r in Set.Ioo 0 T, |z (y, r)| := by
      filter_upwards [h_z_y_int] with y hy s
      let Z₁ := fwdTimeMoll ρ (zeroExtIoo T (fun r ↦ z (y, r)))
      have hZ1 : Integrable Z₁ volume :=
        memLp_one_iff_integrable.mp ((eLpNorm_fwdTimeMoll_le le_rfl hρ
          hy.aestronglyMeasurable).trans_lt (memLp_one_iff_integrable.mpr hy).eLpNorm_lt_top)
      have hZ1_le : ∫ u : ℝ, |Z₁ u| ∂volume ≤ ∫ u : ℝ, |zeroExtIoo T (fun r ↦ z (y, r)) u|
          ∂volume := by
        have hm := memLp_one_iff_integrable.mpr hy
        have h1 := eLpNorm_fwdTimeMoll_le le_rfl hρ hm.aestronglyMeasurable
        have h_l : (eLpNorm Z₁ 1 volume).toReal = ∫ u : ℝ, |Z₁ u| ∂volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm hZ1.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hZ1,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          simp [Real.norm_eq_abs]
        have h_r : (eLpNorm (zeroExtIoo T fun r ↦ z (y, r)) 1 volume).toReal =
            ∫ u : ℝ, |zeroExtIoo T (fun r ↦ z (y, r)) u| ∂volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm hy.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hy,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          simp [Real.norm_eq_abs]
        rw [← h_l, ← h_r]
        exact ENNReal.toReal_mono hm.eLpNorm_lt_top.ne h1
      calc |cylEtaRho T ρ z (y, s)|
          = |fwdTimeMoll ρ Z₁ s| := rfl
        _ ≤ C_fwd * ∫ u : ℝ, |Z₁ u| ∂volume := by
            simpa [fwdTimeMoll_eq_convolution] using hCf hZ1 s
        _ ≤ C_fwd * ∫ u : ℝ, |zeroExtIoo T (fun r ↦ z (y, r)) u| ∂volume :=
            mul_le_mul_of_nonneg_left hZ1_le hCf0
        _ = C_fwd * ∫ r in Set.Ioo 0 T, |z (y, r)| := by
            congr 1
            have h_ind : (fun u : ℝ ↦ |zeroExtIoo T (fun r ↦ z (y, r)) u|) =
                (Set.Ioo 0 T).indicator (fun r ↦ |z (y, r)|) := by
              funext u; by_cases hu : u ∈ Set.Ioo 0 T <;>
                simp [zeroExtIoo_eq_self, zeroExtIoo_eq_zero, hu]
            rw [h_ind, integral_indicator measurableSet_Ioo]
    have h_lap_bd_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), ∀ x : Euc d,
        |Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x| ≤ g₁ s := by
      filter_upwards [hw_int.prod_left_ae] with s hs x
      exact hCl (fun y ↦ w (y, s)) hs x
    refine (hf₁_int.mul_prod hg₁_int).mono' hQ₁_asm ?_
    filter_upwards [ae_prod_of_ae_fst h_eta_bd_y, ae_prod_of_ae_snd h_lap_bd_s] with ⟨x, s⟩ hx hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |a x * cylEtaRho T ρ z (x, s)| ≤ f₁ x := by
      rw [abs_mul]
      exact mul_le_mul (ha_bd x) (hx s) (abs_nonneg _) hMa0
    have h2 : |Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x| ≤ g₁ s := hs x
    have h3 : 0 ≤ C_fwd * ∫ r in Set.Ioo 0 T, |z (x, r)| :=
      mul_nonneg hCf0 (integral_nonneg fun _ ↦ abs_nonneg _)
    calc |a x| * |cylEtaRho T ρ z (x, s)| * |Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x|
        = |a x * cylEtaRho T ρ z (x, s)| * |Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x| := by
          rw [abs_mul]
      _ ≤ f₁ x * g₁ s :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hMa0 h3)
  have hPQ_eq : ∫ q, P₁ q ∂(cylinderMeasure d T) = ∫ q, Q₁ q ∂(cylinderMeasure d T) := by
    rw [cylinderMeasure, integral_prod _ hP₁_int, integral_prod _ hQ₁_int]
    refine integral_congr_ae ?_
    filter_upwards [hz_int.prod_right_ae] with x hx_z
    let fx : ℝ → ℝ := zeroExtIoo T (fun t ↦ a x * z (x, t))
    let gx : ℝ → ℝ := zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x)
    have hfx_int : Integrable fx volume := integrable_zeroExtIoo (hx_z.const_mul (a x))
    have hgx_int : Integrable gx volume := (integrable_adaptedV_laplacian_slice_t hδ hw_int x).1
    have hb_gx : Integrable (bwdTimeMoll ρ gx) volume :=
      memLp_one_iff_integrable.mp ((eLpNorm_bwdTimeMoll_le le_rfl hρ
        hgx_int.aestronglyMeasurable).trans_lt
        (memLp_one_iff_integrable.mpr hgx_int).eLpNorm_lt_top)
    have hf_fx : Integrable (fwdTimeMoll ρ fx) volume :=
      memLp_one_iff_integrable.mp ((eLpNorm_fwdTimeMoll_le le_rfl hρ
        hfx_int.aestronglyMeasurable).trans_lt
        (memLp_one_iff_integrable.mpr hfx_int).eLpNorm_lt_top)
    have hLHS : (∫ t in Set.Ioo 0 T, P₁ (x, t)) =
        ∫ t : ℝ, fx t * bwdTimeMoll ρ (bwdTimeMoll ρ gx) t ∂volume := by
      have h_ind : (fun t : ℝ ↦ fx t * bwdTimeMoll ρ (bwdTimeMoll ρ gx) t) =
          (Set.Ioo 0 T).indicator (fun t ↦ P₁ (x, t)) := by
        funext t
        by_cases ht : t ∈ Set.Ioo 0 T
        · rw [Set.indicator_of_mem ht]
          dsimp only [fx, P₁]
          rw [zeroExtIoo_eq_self ht, cylLaplacian_cylVRhoDelta_eq_bwd hρ hδ hw_int x t, mul_assoc]
        · rw [Set.indicator_of_notMem ht]
          simp [fx, zeroExtIoo_eq_zero ht]
      rw [h_ind, integral_indicator measurableSet_Ioo]
    have hRHS : (∫ s in Set.Ioo 0 T, Q₁ (x, s)) =
        ∫ s : ℝ, fwdTimeMoll ρ (fwdTimeMoll ρ fx) s * gx s ∂volume := by
      have h_ind : (fun s : ℝ ↦ fwdTimeMoll ρ (fwdTimeMoll ρ fx) s * gx s) =
          (Set.Ioo 0 T).indicator (fun s ↦ Q₁ (x, s)) := by
        funext s
        by_cases hs : s ∈ Set.Ioo 0 T
        · rw [Set.indicator_of_mem hs]
          dsimp only [gx, Q₁]
          rw [zeroExtIoo_eq_self hs]
          have h_fwd : fwdTimeMoll ρ (fwdTimeMoll ρ fx) s = a x * cylEtaRho T ρ z (x, s) := by
            dsimp only [cylEtaRho]
            simp_rw [const_mul_fwdTimeMoll_eq]
            congr 2; funext r
            by_cases hr : r ∈ Set.Ioo 0 T <;>
              simp [fx, zeroExtIoo_eq_self, zeroExtIoo_eq_zero, hr]
          rw [h_fwd]
        · rw [Set.indicator_of_notMem hs]
          simp [gx, zeroExtIoo_eq_zero hs]
      rw [h_ind, integral_indicator measurableSet_Ioo]
    rw [hLHS, hRHS, integral_mul_bwdTimeMoll_eq hρ hfx_int hb_gx,
      integral_mul_bwdTimeMoll_eq hρ hf_fx hgx_int]
  have hQ₂_zero : ∫ q, (Q₁ q + P₂ q) ∂(cylinderMeasure d T) = 0 := by
    change ∫ q, (Q₁ + P₂) q ∂(cylinderMeasure d T) = 0
    rw [cylinderMeasure, integral_prod_symm _ (hQ₁_int.add hP₂_int)]
    simp only [Pi.add_apply]
    have hae_slice := hw.ae_slice_memPeriodicW1p hT hγ hγ_top
    have heta_slice := ae_slice_memLp_left (ne_of_gt (zero_lt_one.trans_le hr)) hr_top
      heta.aestronglyMeasurable heta
    have h_zero_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
        (∫ x : Euc d, (Q₁ (x, s) + P₂ (x, s)) ∂(torusMeasure d)) = 0 := by
      filter_upwards [hae_slice, heta_slice] with s ⟨ht_w1p, ht_grad⟩ ⟨ht_eta, _⟩
      have hcancel := lemma_2_6_adapted_mollification_cancel ha ha_pos hr hr_top hγ hγ_top
        ht_eta ht_w1p hδ
      rw [← torusMeasure_eq] at hcancel
      rw [← hcancel]
      refine integral_congr_ae ?_
      filter_upwards [ht_grad] with x hx
      have h1 : Q₁ (x, s) = a x * cylEtaRho T ρ z (x, s) * Δ (adaptedV δ hδ fun y ↦ w (y, s)) x :=
        rfl
      have h2 : P₂ (x, s) = ⟪periodicWeakGrad (fun y ↦ w (y, s)) x,
          ∇ (fun y ↦ a y * adaptedEta a δ hδ (fun u ↦ cylEtaRho T ρ z (u, s)) y) x⟫_ℝ := by
        simp only [P₂, cylGrad, cylEtaRhoDelta]
        rw [← hx]
      rw [h1, h2]
    rw [integral_congr_ae h_zero_ae, integral_zero]
  calc ∫ q, (a q.1 * z q * cylLaplacian (cylVRhoDelta T ρ δ hδ w) q +
        ⟪cylWeakGrad T w q, cylGrad (fun p ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) q⟫_ℝ)
        ∂(cylinderMeasure d T)
      = ∫ q, (P₁ q + P₂ q) ∂(cylinderMeasure d T) := rfl
    _ = ∫ q, P₁ q ∂(cylinderMeasure d T) + ∫ q, P₂ q ∂(cylinderMeasure d T) :=
        integral_add hP₁_int hP₂_int
    _ = ∫ q, Q₁ q ∂(cylinderMeasure d T) + ∫ q, P₂ q ∂(cylinderMeasure d T) := by rw [hPQ_eq]
    _ = ∫ q, (Q₁ q + P₂ q) ∂(cylinderMeasure d T) := (integral_add hQ₁_int hP₂_int).symm
    _ = 0 := hQ₂_zero

/-- **Evolutionary temporal IBP cancellation (`I(ρ) = 0`)**: exact vanishing
`∫_{Q_T} (z ∂_t v̄^ρ + w ∂_t η̄^ρ) = 0` via `integral_time_moll_ibp_cancel`. -/
theorem lemma_evol_time_ibp_cancel {d : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {r γ : ENNReal} (hr : 1 ≤ r) (hr_top : r ≠ ⊤) (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤)
    (hinv : r.toReal⁻¹ + γ.toReal⁻¹ ≤ 1)
    {z w : Euc d × ℝ → ℝ} (hz : MemLp z r (cylinderMeasure d T))
    (hw : MemLp w γ (cylinderMeasure d T)) :
    ∫ q, (z q * cylDtVRho T ρ w q + w q * cylDtEtaRho T ρ z q)
      ∂(cylinderMeasure d T) = 0 := by
  have hdtV := (memLp_cylDtVRho hρ hγ hγ_top hw.aestronglyMeasurable hw).1
  have hdtEta := (memLp_cylDtEtaRho hρ hr hr_top hz.aestronglyMeasurable hz).1
  have hint1 : Integrable (fun q ↦ z q * cylDtVRho T ρ w q) (cylinderMeasure d T) :=
    integrable_mul_of_inv_add_le_one hr hr_top hγ hγ_top hinv hz hdtV
  have hint2 : Integrable (fun q ↦ w q * cylDtEtaRho T ρ z q) (cylinderMeasure d T) :=
    integrable_mul_of_inv_add_le_one hγ hγ_top hr hr_top (by linarith) hw hdtEta
  have hz_int : Integrable z (cylinderMeasure d T) := hz.integrable hr
  have hw_int : Integrable w (cylinderMeasure d T) := hw.integrable hγ
  change ∫ q, ((fun q ↦ z q * cylDtVRho T ρ w q) + fun q ↦ w q * cylDtEtaRho T ρ z q) q
      ∂(cylinderMeasure d T) = 0
  rw [cylinderMeasure, integral_prod _ (hint1.add hint2)]
  simp only [Pi.add_apply]
  have hae_x : ∀ᵐ x ∂(torusMeasure d),
      (∫ t in Set.Ioo 0 T, (z (x, t) * cylDtVRho T ρ w (x, t) +
        w (x, t) * cylDtEtaRho T ρ z (x, t))) = 0 := by
    filter_upwards [hz_int.prod_right_ae, hw_int.prod_right_ae] with x hxz hxw
    exact integral_time_moll_ibp_cancel hT hρ hxz hxw
  rw [integral_congr_ae hae_x, integral_zero]

end EvolutionaryCancellationIdentities

/-! ### 3. Time-Derivative du Bois–Reymond Lemma -/

section TimeDerivDuBoisReymond

private lemma ae_eq_zero_of_integral_ratTrigPoly_eq_zero {d : ℕ} {g : Euc d → ℝ}
    (hg : Integrable g (torusMeasure d))
    (hzero : ∀ L : List ((Fin d → ℤ) × ℚ × ℚ), ∫ x in unitCube d, g x * ratTrigPoly L x = 0) :
    g =ᵐ[torusMeasure d] 0 := by
  refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero hg fun φ hφ ↦ ?_
  by_contra hne
  let I : ℝ := ∫ x in unitCube d, g x * φ x
  have hI_pos : 0 < |I| := abs_pos.mpr (by simpa [I, mul_comm] using hne)
  let M : ℝ := ∫ x in unitCube d, |g x|
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let δ : ℝ := |I| / (2 * (M + 1))
  have hδ : 0 < δ := div_pos hI_pos (by linarith)
  obtain ⟨L, hL⟩ := exists_ratTrigPoly_C2_close hφ hδ
  have hL_cd := ratTrigPoly_isPeriodicContDiff (d := d) L
  obtain ⟨Mφ, _, hMφ⟩ := (hφ.of_le (WithTop.coe_le_coe.mpr le_top) :
    IsPeriodicContDiff (2 : WithTop ℕ∞) φ).bounded
  obtain ⟨ML, _, hML⟩ := (hL_cd.of_le (WithTop.coe_le_coe.mpr le_top) :
    IsPeriodicContDiff (2 : WithTop ℕ∞) (ratTrigPoly L)).bounded
  have hgφ : Integrable (fun x ↦ g x * φ x) (torusMeasure d) := by
    refine (hg.norm.const_mul Mφ).mono'
      (hg.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMφ x)
      (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hgL : Integrable (fun x ↦ g x * ratTrigPoly L x) (torusMeasure d) := by
    refine (hg.norm.const_mul ML).mono'
      (hg.aestronglyMeasurable.mul hL_cd.1.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hML x)
      (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hdiff_int : Integrable (fun x ↦ g x * (φ x - ratTrigPoly L x)) (torusMeasure d) := by
    convert hgφ.sub hgL using 1
    funext x
    simp [mul_sub]
  have hI_eq : I = ∫ x in unitCube d, g x * (φ x - ratTrigPoly L x) := by
    have h0 : ∫ x in unitCube d, g x * ratTrigPoly L x = 0 := hzero L
    dsimp only [I]
    calc ∫ x in unitCube d, g x * φ x
        = (∫ x in unitCube d, g x * φ x) - (∫ x in unitCube d, g x * ratTrigPoly L x) := by
            rw [h0, sub_zero]
      _ = ∫ x in unitCube d, (g x * φ x - g x * ratTrigPoly L x) := by
            simp only [← torusMeasure_eq]; exact (integral_sub hgφ hgL).symm
      _ = ∫ x in unitCube d, g x * (φ x - ratTrigPoly L x) := by
            congr 1; funext x; ring
  have h_bound : |I| ≤ δ * M := by
    rw [hI_eq]
    calc |∫ x in unitCube d, g x * (φ x - ratTrigPoly L x)|
        ≤ ∫ x in unitCube d, |g x * (φ x - ratTrigPoly L x)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ g x * (φ x - ratTrigPoly L x))
      _ ≤ ∫ x in unitCube d, δ * |g x| := by
            simp only [← torusMeasure_eq]
            refine integral_mono hdiff_int.norm (hg.norm.const_mul δ) fun x ↦ ?_
            simp only [abs_mul]
            exact (mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using (hL x).1.le)
              (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ = δ * M := by simp only [← torusMeasure_eq, integral_const_mul]; rfl
  have h_lt : δ * M < |I| := by
    have hM1 : 0 < M + 1 := by linarith
    calc δ * M = |I| / 2 * (M / (M + 1)) := by dsimp only [δ]; field_simp
      _ ≤ |I| / 2 * 1 := by
          gcongr
          rw [div_le_one (by linarith)]
          linarith
      _ = |I| / 2 := mul_one _
      _ < |I| := by linarith
  linarith

private lemma contDiff_intervalIntegral_zero {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, θ s) := by
  let Θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, θ s
  have h_deriv : ∀ t : ℝ, HasDerivAt Θ (θ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hθ.continuous.intervalIntegrable 0 t)
      (hθ.continuous.stronglyMeasurableAtFilter _ _) hθ.continuous.continuousAt
  have hdiff : Differentiable ℝ Θ := fun t ↦ (h_deriv t).differentiableAt
  have h_deriv_eq : deriv Θ = θ := funext fun t ↦ (h_deriv t).deriv
  have hnat : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) Θ := fun n ↦ by
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ k _ =>
        rw [Nat.cast_succ]
        refine contDiff_succ_iff_deriv.mpr ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
        rw [h_deriv_eq]
        exact hθ.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  exact contDiff_infty.mpr hnat

private lemma ae_eq_zero_of_integral_contDiff_Ioo_eq_zero {T : ℝ} (_hT : 0 < T) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioo 0 T) volume)
    (hzero : ∀ θ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ →
      ∫ t in Set.Ioo 0 T, h t * θ t = 0) :
    h =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hh_int : Integrable h μ := hh
  have h_Icc : ∀ a b : ℝ, 0 < a → a < b → b < T → ∫ t in Set.Icc a b, h t = 0 := by
    intro a b ha hab hb
    let c : ℝ := (a + b) / 2
    let r : ℝ := (b - a) / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    have hcb : closedBall c r = Set.Icc a b := by
      rw [Real.closedBall_eq_Icc]
      congr 1 <;> ring
    let B : ℕ → ContDiffBump c := fun n ↦ ⟨r, r + 1 / (n + 1 : ℝ), hr, by
      dsimp only [r]; linarith [div_pos (one_pos) (by positivity : (0 : ℝ) < n + 1)]⟩
    have hlim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (Set.Ioo 0 T).indicator (fun s ↦ h s * B n s) t)
        atTop (𝓝 ((Set.Icc a b).indicator h t)) := fun t ↦ by
      by_cases ht : t ∈ Set.Icc a b
      · have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ht_cb : t ∈ closedBall c r := hcb.symm ▸ ht
        simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht_Ioo]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        dsimp only
        rw [(B n).one_of_mem_closedBall ht_cb, mul_one]
      · simp only [Set.indicator_of_notMem ht]
        by_cases ht_Ioo : t ∈ Set.Ioo 0 T
        · simp only [Set.indicator_of_mem ht_Ioo]
          have ht_not_cb : t ∉ closedBall c r := hcb ▸ ht
          have hdist : r < dist t c := lt_of_not_ge (fun hle ↦ ht_not_cb hle)
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hdist)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
          have ht_out : t ∉ ball c (r + 1 / ((n : ℝ) + 1)) := by
            rw [mem_ball, not_lt]; linarith
          have hbn0 : B n t = 0 :=
            Function.notMem_support.mp (by rw [(B n).support_eq]; exact ht_out)
          dsimp only
          rw [hbn0, mul_zero]
        · simp [Set.indicator_of_notMem ht_Ioo]
    have h_meas : ∀ n : ℕ, AEStronglyMeasurable
        ((Set.Ioo 0 T).indicator (fun s ↦ h s * B n s)) volume := fun n ↦
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hh_int.aestronglyMeasurable.mul
          ((B n).contDiff (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable)
    have h_bound_int : Integrable ((Set.Ioo 0 T).indicator (fun s ↦ |h s|)) volume := by
      have h_norm_on : IntegrableOn (fun s ↦ ‖h s‖) (Set.Ioo 0 T) volume := hh.norm
      simpa only [Real.norm_eq_abs] using h_norm_on.integrable_indicator measurableSet_Ioo
    have h_dom : ∀ n : ℕ, ∀ᵐ t ∂volume,
        ‖(Set.Ioo 0 T).indicator (fun s ↦ h s * B n s) t‖ ≤
          (Set.Ioo 0 T).indicator (fun s ↦ |h s|) t := fun n ↦ by
      refine Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ Set.Ioo 0 T
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
        have hb0 := (B n).nonneg (x := t)
        have hb1 := (B n).le_one (x := t)
        rw [abs_of_nonneg hb0]
        exact mul_le_of_le_one_right (abs_nonneg _) hb1
      · simp [Set.indicator_of_notMem ht]
    have htend := tendsto_integral_of_dominated_convergence _ h_meas h_bound_int h_dom
      (Eventually.of_forall hlim)
    have h_zero_n : ∀ n : ℕ,
        ∫ t : ℝ, (Set.Ioo 0 T).indicator (fun s ↦ h s * B n s) t ∂volume = 0 := fun n ↦ by
      rw [integral_indicator measurableSet_Ioo]
      exact hzero (fun t ↦ B n t) ((B n).contDiff (n := (⊤ : ℕ∞)))
    have h_lim0 : ∫ t : ℝ, (Set.Icc a b).indicator h t ∂volume = 0 :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ (h_zero_n n).symm)
    rwa [integral_indicator measurableSet_Icc] at h_lim0
  have h_Ioo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → ∫ t in Set.Ioo a b, h t = 0 := by
    intro a b ha hab hb
    let ε := (b - a) / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have h_lim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦
        (Set.Icc (a + ε / (n + 1)) (b - ε / (n + 1))).indicator h t)
        atTop (𝓝 ((Set.Ioo a b).indicator h t)) := fun t ↦ by
      by_cases ht : t ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem ht]
        obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr ht.1) hε)
        obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr ht.2) hε)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
          gcongr; exact le_trans (le_max_left _ _) hn
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by
          gcongr; exact le_trans (le_max_right _ _) hn
        have hlt1 : ε / ((n : ℝ) + 1) < t - a := by
          have : ε * (1 / ((n : ℝ) + 1)) < ε * ((t - a) / ε) :=
            mul_lt_mul_of_pos_left (h1.trans_lt hN₁) hε
          rwa [← div_eq_mul_one_div, mul_div_cancel₀ _ hε.ne'] at this
        have hlt2 : ε / ((n : ℝ) + 1) < b - t := by
          have : ε * (1 / ((n : ℝ) + 1)) < ε * ((b - t) / ε) :=
            mul_lt_mul_of_pos_left (h2.trans_lt hN₂) hε
          rwa [← div_eq_mul_one_div, mul_div_cancel₀ _ hε.ne'] at this
        symm
        exact Set.indicator_of_mem (⟨by linarith, by linarith⟩ :
          t ∈ Set.Icc (a + ε / ((n : ℝ) + 1)) (b - ε / ((n : ℝ) + 1))) h
      · simp only [Set.indicator_of_notMem ht]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        have hsub : Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ)) ⊆ Set.Ioo a b :=
          fun y hy ↦ ⟨by linarith [hy.1, div_pos hε (by positivity : (0 : ℝ) < n + 1)],
            by linarith [hy.2, div_pos hε (by positivity : (0 : ℝ) < n + 1)]⟩
        exact (Set.indicator_of_notMem (fun hm ↦ ht (hsub hm)) h).symm
    have h_meas : ∀ n : ℕ, AEStronglyMeasurable
        ((Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ))).indicator h) volume := fun n ↦ by
      have hsub : Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ)) ⊆ Set.Ioo 0 T :=
        fun y hy ↦ ⟨by linarith [ha, hy.1, div_pos hε (by positivity : (0 : ℝ) < n + 1)],
          by linarith [hb, hy.2, div_pos hε (by positivity : (0 : ℝ) < n + 1)]⟩
      exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hh.mono_set hsub).aestronglyMeasurable
    have h_dom_int : Integrable ((Set.Ioo a b).indicator (fun t ↦ ‖h t‖)) volume := by
      have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T :=
        fun y hy ↦ ⟨lt_of_le_of_lt ha hy.1, lt_of_lt_of_le hy.2 hb⟩
      have h_norm_on : IntegrableOn (fun t ↦ ‖h t‖) (Set.Ioo a b) volume :=
        (hh.mono_set hsub).norm
      exact h_norm_on.integrable_indicator measurableSet_Ioo
    have h_dom : ∀ n : ℕ, ∀ᵐ t ∂volume,
        ‖(Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ))).indicator h t‖ ≤
          (Set.Ioo a b).indicator (fun t ↦ ‖h t‖) t := fun n ↦ by
      refine Eventually.of_forall fun t ↦ ?_
      have hsub : Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ)) ⊆ Set.Ioo a b :=
        fun y hy ↦ ⟨by linarith [hy.1, div_pos hε (by positivity : (0 : ℝ) < n + 1)],
          by linarith [hy.2, div_pos hε (by positivity : (0 : ℝ) < n + 1)]⟩
      by_cases ht : t ∈ Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ))
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht)]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    have htend := tendsto_integral_of_dominated_convergence _ h_meas h_dom_int h_dom
      (Eventually.of_forall h_lim)
    have h_zero_n : ∀ n : ℕ,
        ∫ t : ℝ, (Set.Icc (a + ε / (n + 1 : ℝ)) (b - ε / (n + 1 : ℝ))).indicator h t
          ∂volume = 0 := fun n ↦ by
      rw [integral_indicator measurableSet_Icc]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : ε / ((n : ℝ) + 1) ≤ ε := div_le_self hε.le hn1
      have hε_lt : ε < (b - a) / 2 := by dsimp only [ε]; linarith
      exact h_Icc _ _ (by linarith [div_pos hε (by positivity : (0 : ℝ) < n + 1)])
        (by linarith) (by linarith [div_pos hε (by positivity : (0 : ℝ) < n + 1)])
    have h_lim0 : ∫ t : ℝ, (Set.Ioo a b).indicator h t ∂volume = 0 :=
      tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ (h_zero_n n).symm)
    rwa [integral_indicator measurableSet_Ioo] at h_lim0
  let h' := hh_int.aestronglyMeasurable.mk h
  have hh_eq' : h =ᵐ[μ] h' := hh_int.aestronglyMeasurable.ae_eq_mk
  have hh'_sm : StronglyMeasurable h' := hh_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hmeas_pos : Measurable (fun t ↦ ENNReal.ofReal (max (h' t) 0)) :=
    (hh'_sm.measurable.max measurable_const).ennreal_ofReal
  have hmeas_neg : Measurable (fun t ↦ ENNReal.ofReal (max (-h' t) 0)) :=
    (hh'_sm.measurable.neg.max measurable_const).ennreal_ofReal
  let μ_pos : Measure ℝ := μ.withDensity (fun t ↦ ENNReal.ofReal (max (h' t) 0))
  let μ_neg : Measure ℝ := μ.withDensity (fun t ↦ ENNReal.ofReal (max (-h' t) 0))
  have hh_int' : Integrable h' μ := hh_int.congr hh_eq'
  have hh_pos : Integrable (fun t ↦ max (h' t) 0) μ :=
    hh_int'.norm.mono' (hh'_sm.measurable.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        constructor
        · linarith [abs_nonneg (h' t), le_max_right (h' t) 0]
        · exact max_le (le_abs_self _) (abs_nonneg _))
  have hh_neg : Integrable (fun t ↦ max (-h' t) 0) μ :=
    hh_int'.norm.mono' (hh'_sm.measurable.neg.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        constructor
        · linarith [abs_nonneg (h' t), le_max_right (-h' t) 0]
        · exact max_le (neg_le_abs _) (abs_nonneg _))
  have hIoc_eq : ∀ a b : ℝ, μ_pos (Set.Ioc a b) = μ_neg (Set.Ioc a b) := fun a b ↦ by
    have hs_pos : μ_pos (Set.Ioc a b) =
        ENNReal.ofReal (∫ t in Set.Ioc a b, max (h' t) 0 ∂μ) := by
      rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        hh_pos.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hs_neg : μ_neg (Set.Ioc a b) =
        ENNReal.ofReal (∫ t in Set.Ioc a b, max (-h' t) 0 ∂μ) := by
      rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        hh_neg.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hdiff0 : ∫ t in Set.Ioc a b, h' t ∂μ = 0 := by
      have hh'_sub : ∫ t in Set.Ioc a b, h' t ∂μ = ∫ t in Set.Ioc a b, h t ∂μ :=
        integral_congr_ae (ae_restrict_of_ae hh_eq'.symm)
      rw [hh'_sub]
      by_cases hab : max a 0 < min b T
      · have h_inter : Set.Ioo (max a 0) (min b T) =ᵐ[volume] (Set.Ioc a b ∩ Set.Ioo 0 T) := by
          have hne : ∀ᵐ t ∂volume, t ≠ min b T :=
            ae_iff.mpr (by simp)
          filter_upwards [hne] with t ht
          refine ⟨?_, ?_⟩
          · intro hmem
            exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) hmem.1,
              le_trans hmem.2.le (min_le_left _ _)⟩,
              ⟨lt_of_le_of_lt (le_max_right _ _) hmem.1,
                lt_of_lt_of_le hmem.2 (min_le_right _ _)⟩⟩
          · intro ⟨⟨hta, htb⟩, ⟨ht0, htT⟩⟩
            exact ⟨max_lt hta ht0, lt_of_le_of_ne (le_min htb htT.le) ht⟩
        rw [Measure.restrict_restrict measurableSet_Ioc, setIntegral_congr_set h_inter.symm]
        exact h_Ioo (max a 0) (min b T) (le_max_right _ _) hab (min_le_right _ _)
      · have hemp : (Set.Ioc a b ∩ Set.Ioo 0 T) = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨⟨hta, htb⟩, ⟨ht0, htT⟩⟩
          exact hab (lt_of_lt_of_le (max_lt hta ht0) (le_min htb htT.le))
        rw [Measure.restrict_restrict measurableSet_Ioc, hemp, setIntegral_empty]
    have heq_real : ∫ t in Set.Ioc a b, max (h' t) 0 ∂μ =
        ∫ t in Set.Ioc a b, max (-h' t) 0 ∂μ := by
      have hsub_eq : (fun t ↦ max (h' t) 0 - max (-h' t) 0) = h' := by
        funext t; cases le_total (h' t) 0 with
        | inl hle => rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
        | inr hge => rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), sub_zero]
      have hsub := integral_sub (hh_pos.integrableOn (s := Set.Ioc a b))
        (hh_neg.integrableOn (s := Set.Ioc a b))
      have h0' : (∫ t in Set.Ioc a b, (max (h' t) 0 - max (-h' t) 0) ∂μ) = 0 := by
        simpa [hsub_eq] using hdiff0
      linarith [hsub, h0']
    rw [hs_pos, hs_neg, heq_real]
  have : IsFiniteMeasure μ_pos := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine (lintegral_ofReal_le_lintegral_eNorm _).trans_lt ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hh_pos.aestronglyMeasurable]
    exact (memLp_one_iff_integrable.mpr hh_pos).eLpNorm_lt_top⟩
  have hmeas_eq : μ_pos = μ_neg := Measure.ext_of_Ioc μ_pos μ_neg fun a b _ ↦ hIoc_eq a b
  have h_nonpos : ∀ᵐ t ∂μ, h' t ≤ 0 := by
    let s : Set ℝ := {t | 0 < h' t}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hh'_sm.measurable
    have h_zero : μ_pos s = 0 := by
      rw [hmeas_eq, withDensity_apply _ hs]
      refine (lintegral_eq_zero_iff hmeas_neg).mpr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      change 0 < h' t at ht
      simp [max_eq_right (neg_nonpos.mpr ht.le)]
    rw [withDensity_apply _ hs] at h_zero
    have h_ae0 : (fun t ↦ ENNReal.ofReal (max (h' t) 0)) =ᵐ[μ.restrict s] 0 :=
      (lintegral_eq_zero_iff hmeas_pos).mp h_zero
    filter_upwards [ae_restrict_iff' hs |>.mp h_ae0] with t ht
    by_contra hlt
    push Not at hlt
    have h0 := ht hlt
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, max_le_iff] at h0
    linarith [h0.1]
  have h_nonneg : ∀ᵐ t ∂μ, 0 ≤ h' t := by
    let s : Set ℝ := {t | h' t < 0}
    have hs : MeasurableSet s := measurableSet_lt hh'_sm.measurable measurable_const
    have h_zero : μ_neg s = 0 := by
      rw [← hmeas_eq, withDensity_apply _ hs]
      refine (lintegral_eq_zero_iff hmeas_pos).mpr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      change h' t < 0 at ht
      simp [max_eq_right ht.le]
    rw [withDensity_apply _ hs] at h_zero
    have h_ae0 : (fun t ↦ ENNReal.ofReal (max (-h' t) 0)) =ᵐ[μ.restrict s] 0 :=
      (lintegral_eq_zero_iff hmeas_neg).mp h_zero
    filter_upwards [ae_restrict_iff' hs |>.mp h_ae0] with t ht
    by_contra hlt
    push Not at hlt
    have h0 := ht hlt
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, max_le_iff] at h0
    linarith [h0.1]
  filter_upwards [hh_eq', h_nonpos, h_nonneg] with t hteq h1 h2
  rw [hteq]
  exact le_antisymm h1 h2

/-- **du Bois–Reymond lemma for time derivatives**: if `f ∈ L¹(𝕋^d × (0, T))` is orthogonal to
`cylTimeDeriv φ` for every `C^∞` spatially `1`-periodic `φ` satisfying `φ(·, 0) = 0`, then
`f = 0` almost everywhere on `𝕋^d × (0, T)`. -/
theorem ae_eq_zero_of_integral_cylTimeDeriv_mul_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (hzero : ∀ φ : Euc d × ℝ → ℝ, IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ x : Euc d, φ (x, 0) = 0) →
      ∫ q in cylinderSet d T, f q * cylTimeDeriv φ q = 0) :
    f =ᵐ[cylinderMeasure d T] 0 := by
  have h_slice_zero : ∀ L : List ((Fin d → ℤ) × ℚ × ℚ),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (∫ x in unitCube d, f (x, t) * ratTrigPoly L x) = 0 := fun L ↦ by
    have hL := ratTrigPoly_isPeriodicContDiff (d := d) L
    obtain ⟨ML, _, hML⟩ := (hL.of_le (WithTop.coe_le_coe.mpr le_top) :
      IsPeriodicContDiff (2 : WithTop ℕ∞) (ratTrigPoly L)).bounded
    let h : ℝ → ℝ := fun t ↦ ∫ x in unitCube d, f (x, t) * ratTrigPoly L x
    have hh_int : IntegrableOn h (Set.Ioo 0 T) volume := by
      have hf_L : Integrable (fun q : Euc d × ℝ ↦ f q * ratTrigPoly L q.1)
          (cylinderMeasure d T) := by
        refine (hf.norm.const_mul ML).mono'
          (hf.aestronglyMeasurable.mul (hL.1.continuous.comp continuous_fst).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hML q.1)
          (abs_nonneg _)).trans_eq (mul_comm _ _)
      rw [cylinderMeasure] at hf_L
      change Integrable h (volume.restrict (Set.Ioo 0 T))
      convert hf_L.integral_prod_right using 1
      funext t
      simp [h, torusMeasure_eq]
    refine ae_eq_zero_of_integral_contDiff_Ioo_eq_zero hT hh_int fun θ hθ ↦ ?_
    let Θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, θ s
    have hΘ_cd := contDiff_intervalIntegral_zero hθ
    let φ : Euc d × ℝ → ℝ := fun q ↦ ratTrigPoly L q.1 * Θ q.2
    have hφ_cd : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
      ⟨(hL.1.comp contDiff_fst).mul (hΘ_cd.comp contDiff_snd),
        fun x t k ↦ by simp [φ, hL.2 x k]⟩
    have hφ_zero : ∀ x : Euc d, φ (x, 0) = 0 := fun x ↦ by simp [φ, Θ]
    have hdt_eq : ∀ q : Euc d × ℝ, cylTimeDeriv φ q = ratTrigPoly L q.1 * θ q.2 :=
      fun ⟨x, t⟩ ↦ by
      have h_d := (intervalIntegral.integral_hasDerivAt_right
        (hθ.continuous.intervalIntegrable 0 t)
        (hθ.continuous.stronglyMeasurableAtFilter _ _) hθ.continuous.continuousAt).const_mul
        (ratTrigPoly L x)
      rw [cylTimeDeriv]
      exact h_d.deriv
    have h_fub := hzero φ hφ_cd hφ_zero
    simp_rw [hdt_eq] at h_fub
    rw [← cylinderMeasure_eq_restrict] at h_fub
    have hf_prod : Integrable (fun q : Euc d × ℝ ↦ f q * (ratTrigPoly L q.1 * θ q.2))
        (cylinderMeasure d T) := by
      have hθ_bd : ∃ Mθ ≥ 0, ∀ t ∈ Set.Ioo 0 T, |θ t| ≤ Mθ := by
        obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ.continuous.continuousOn
        exact ⟨max Mθ 0, le_max_right _ _, fun t ht ↦
          (Real.norm_eq_abs _ ▸ hMθ t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)⟩
      obtain ⟨Mθ, _, hMθ⟩ := hθ_bd
      refine (hf.norm.const_mul (ML * Mθ)).mono'
        (hf.aestronglyMeasurable.mul
          (((hL.1.continuous.comp continuous_fst).mul
            (hθ.continuous.comp continuous_snd)).aestronglyMeasurable)) ?_
      filter_upwards [ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with ⟨x, t⟩ ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have h1 : |ratTrigPoly L x| ≤ ML := by simpa [Real.norm_eq_abs] using hML x
      have h2 := hMθ t ht
      calc |f (x, t)| * (|ratTrigPoly L x| * |θ t|)
          ≤ |f (x, t)| * (ML * Mθ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
              (abs_nonneg _)
        _ = ML * Mθ * |f (x, t)| := by ring
    rw [cylinderMeasure, integral_prod_symm _ hf_prod] at h_fub
    refine Eq.trans ?_ h_fub
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [torusMeasure_eq, ← integral_mul_const]
    congr 1; funext x; ring
  have h_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ L : List ((Fin d → ℤ) × ℚ × ℚ),
        (∫ x in unitCube d, f (x, t) * ratTrigPoly L x) = 0 :=
    ae_all_iff.mpr h_slice_zero
  have hae_x_t : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x ↦ f (x, t)) =ᵐ[torusMeasure d] 0 := by
    filter_upwards [h_all, hf.prod_left_ae] with t ht_all ht_int
    exact ae_eq_zero_of_integral_ratTrigPoly_eq_zero ht_int ht_all
  let g := hf.aestronglyMeasurable.mk f
  have hg_eq : f =ᵐ[cylinderMeasure d T] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_zero_t : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∫⁻ x, ‖g (x, t)‖ₑ ∂(torusMeasure d) = 0 := by
    filter_upwards [hae_x_t, ae_ae_swap_of_ae_prod hg_eq] with t ht_f ht_eq
    have ht_g : (fun x ↦ g (x, t)) =ᵐ[torusMeasure d] 0 := by
      filter_upwards [ht_eq, ht_f] with x hxeq hfx
      rw [← hxeq, hfx]
    refine (lintegral_eq_zero_iff'
      (hg_sm.eNorm.comp measurable_prodMk_right).aemeasurable).mpr ?_
    filter_upwards [ht_g] with x hx
    simp [hx]
  have heq0 : (∫⁻ q : Euc d × ℝ, ‖g q‖ₑ ∂(cylinderMeasure d T)) = 0 := by
    rw [cylinderMeasure, lintegral_prod_symm _ hg_sm.eNorm.aemeasurable]
    exact (lintegral_eq_zero_iff' hg_sm.eNorm.lintegral_prod_left.aemeasurable).mpr hg_zero_t
  have hg0 : g =ᵐ[cylinderMeasure d T] 0 := by
    have hnorm0 := (lintegral_eq_zero_iff' hg_sm.eNorm.aemeasurable).mp heq0
    filter_upwards [hnorm0] with q hq
    simpa using hq
  exact hg_eq.trans hg0

end TimeDerivDuBoisReymond

end Papers.arxiv_2604_00681
