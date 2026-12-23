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

public import Papers.arxiv_2604_00681.EvolutionaryMollifierWeakGrad
import Papers.arxiv_2604_00681.EvolutionaryDensity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spatial `δ → 0+` Convergence, Evolutionary Cancellations, and Time-Derivative du Bois–Reymond

This module completes the mollification and cancellation infrastructure needed for `Theorem 1.10`
(`main_final.tex`, Section 4, `\eqref{E4t}`–`\eqref{eq:justrho}`):

1. Fixed-`ρ` spatial mollification `δ → 0+` convergence in `L^p(Ω)` (`cylEtaRhoDelta`,
   `cylVRhoDelta`, `cylGrad (cylVRhoDelta)`, `cylTimeDeriv (cylEtaRhoDelta)`,
   `cylTimeDeriv (cylVRhoDelta)`), together with commutation of `cylTimeDeriv` and
   `doublePeriodicMollify`.
2. Uniform `L^1`-controlled `C^1`/`C^2` estimates for `doublePeriodicMollify`, the exact
   space-time adapted-diffusion cancellation `lemma_evol_adapted_cancel` (`II(ρ, δ) = 0`), and
   the exact temporal integration-by-parts cancellation `lemma_evol_time_ibp_cancel` (`I(ρ) = 0`).
3. `ae_eq_zero_of_integral_cylTimeDeriv_mul_eq_zero`: du Bois–Reymond lemma for time derivatives
   of `C^2` periodic test functions vanishing at `t = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

/-! ### 1. Spatial `δ → 0+` Convergence and Time-Derivative Commutation -/

section SpatialDeltaConvergence

lemma integral_closedBall_wrapUnit_sub_le {d : ℕ} (R : ℝ) (_hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ (f : Euc d → ℝ), Integrable f (torusMeasure d) → ∀ x : Euc d,
      IntegrableOn (fun y : Euc d ↦ f (wrapUnit (x - y))) (closedBall (0 : Euc d) R) volume ∧
        ∫ y in closedBall (0 : Euc d) R, |f (wrapUnit (x - y))| ≤
          (N : ℝ) * ∫ z in unitCube d, |f z| := by
  let M : ℕ := Nat.ceil R
  refine ⟨(cubeBoxFinset d (M + 1)).card, fun f hf x ↦ ?_⟩
  let wx := wrapUnit x
  have hwx_eq : ∀ y : Euc d, wrapUnit (wx - y) = wrapUnit (x - y) := fun y ↦ by
    let k : Fin d → ℤ := fun i ↦ -⌊1 / 2 + x i⌋
    have hpt : wx - y = (x - y) + intVec k := by
      ext i
      simp only [wx, PiLp.sub_apply, PiLp.add_apply, wrapUnit_apply, wrapCoord, intVec_apply, k]
      push_cast; ring_nf
    rw [hpt, wrapUnit_isUnitPeriodic]
  have hwx_bd : ∀ i : Fin d, |wx i| ≤ 1 / 2 := fun i ↦ by
    have hfl : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have hlt : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [wx, wrapUnit_apply, wrapCoord]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let s : Set (Euc d) := closedBall wx R
  have hs_meas : MeasurableSet s := isClosed_closedBall.measurableSet
  have hsb : ∀ z ∈ s, ∀ i : Fin d, |z i| ≤ (M : ℝ) + 1 / 2 := fun z hz i ↦ by
    have hdiff : |z i - wx i| ≤ R := by
      calc |z i - wx i|
          = ‖(z - wx) i‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖z - wx‖ := PiLp.norm_apply_le _ i
        _ ≤ R := mem_closedBall_iff_norm.mp hz
    have hM : R ≤ M := Nat.le_ceil R
    calc |z i|
        = |(z i - wx i) + wx i| := by ring_nf
      _ ≤ |z i - wx i| + |wx i| := abs_add_le _ _
      _ ≤ R + 1 / 2 := add_le_add hdiff (hwx_bd i)
      _ ≤ (M : ℝ) + 1 / 2 := add_le_add hM le_rfl
  have h_eLp := eLpNorm_wrapUnit_le_card_mul (d := d) (M := M) (hp := le_rfl)
    hf.aestronglyMeasurable hs_meas hsb
  have hmem_s : MemLp (f ∘ wrapUnit) 1 (volume.restrict s) :=
    h_eLp.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top)
  have hint_s : IntegrableOn (f ∘ wrapUnit) s volume := memLp_one_iff_integrable.mp hmem_s
  have hmp : MeasurePreserving (fun y : Euc d ↦ wx - y) volume volume :=
    Measure.measurePreserving_sub_left volume wx
  have hpre : (fun y : Euc d ↦ wx - y) ⁻¹' s = closedBall (0 : Euc d) R := by
    ext y
    have hsub : wx - y - wx = -y := by abel
    rw [Set.mem_preimage, mem_closedBall_iff_norm, mem_closedBall_iff_norm, sub_zero, hsub,
      norm_neg]
  have hint0 : IntegrableOn (fun y : Euc d ↦ f (wrapUnit (wx - y)))
      (closedBall (0 : Euc d) R) volume := by
    rw [IntegrableOn, ← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft wx).measurableEmbedding).mpr hint_s
  have hint : IntegrableOn (fun y : Euc d ↦ f (wrapUnit (x - y)))
      (closedBall (0 : Euc d) R) volume :=
    hint0.congr_fun (fun y _ ↦ congrArg f (hwx_eq y)) measurableSet_closedBall
  refine ⟨hint, ?_⟩
  have hset_eq : (∫ y in closedBall (0 : Euc d) R, |f (wrapUnit (x - y))|) =
      ∫ z in s, |f (wrapUnit z)| := by
    have heq1 : (∫ y in closedBall (0 : Euc d) R, |f (wrapUnit (x - y))|) =
        ∫ y in (fun y : Euc d ↦ wx - y) ⁻¹' s, |f (wrapUnit (wx - y))| := by
      rw [hpre]
      exact setIntegral_congr_fun measurableSet_closedBall
        fun y _ ↦ congrArg (fun t ↦ |f t|) (hwx_eq y).symm
    rw [heq1, ← hmp.setIntegral_preimage_emb (Homeomorph.subLeft wx).measurableEmbedding
      (fun z ↦ |f (wrapUnit z)|) s]
  rw [hset_eq]
  have h1 : (eLpNorm (f ∘ wrapUnit) 1 (volume.restrict s)).toReal =
      ∫ z in s, |f (wrapUnit z)| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint_s.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_s, ENNReal.toReal_ofReal]
    · simp [Real.norm_eq_abs]
    · exact integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : (eLpNorm f 1 (torusMeasure d)).toReal = ∫ z in unitCube d, |f z| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf,
      ENNReal.toReal_ofReal, torusMeasure_eq]
    · simp [Real.norm_eq_abs]
    · exact integral_nonneg fun _ ↦ norm_nonneg _
  rw [← h1, ← h2]
  have htop : ((cubeBoxFinset d (M + 1)).card : ENNReal) * eLpNorm f 1 (torusMeasure d) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono htop h_eLp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal

lemma exists_bound_of_continuous_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {K : E → F}
    (hKc : Continuous K) (hKs : HasCompactSupport K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ‖K y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hKs.isCompact.exists_bound_of_continuousOn hKc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport K
  · exact (hC y hy).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma support_subset_closedBall_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {K : E → ℝ} (hK : HasCompactSupport K) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport K ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall (0 : E)
  exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

private lemma conv_time_comm_periodicMollify {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {M : ℝ → ℝ} (hMc : Continuous M) (hMs : HasCompactSupport M)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume))
    (x : Euc d) (t : ℝ) :
    (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun s ↦ periodicMollify δ hδ (fun y ↦ H (y, s)) x)) t =
    periodicMollify δ hδ
      (fun y ↦ (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s ↦ H (y, s))) t) x := by
  let K := spatialMollKernel d δ hδ
  have hKc : Continuous K := contDiff_spatialMollKernel hδ |>.continuous
  have hKs : HasCompactSupport K := hasCompactSupport_spatialMollKernel hδ
  obtain ⟨RK, hRK0, hRK⟩ := support_subset_closedBall_of_hasCompactSupport hKs
  obtain ⟨RM, hRM0, hRM⟩ := support_subset_closedBall_of_hasCompactSupport hMs
  obtain ⟨CK, hCK0, hCK⟩ : ∃ C ≥ 0, ∀ y, |K y| ≤ C := by
    simpa [Real.norm_eq_abs] using exists_bound_of_continuous_hasCompactSupport hKc hKs
  obtain ⟨CM, hCM0, hCM⟩ : ∃ C ≥ 0, ∀ u, |M u| ≤ C := by
    simpa [Real.norm_eq_abs] using exists_bound_of_continuous_hasCompactSupport hMc hMs
  obtain ⟨N, hN⟩ := integral_closedBall_wrapUnit_sub_le RK hRK0
  let g := hH.aestronglyMeasurable.mk H
  have hg_sm : StronglyMeasurable g := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq : H =ᵐ[(torusMeasure d).prod volume] g := hH.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g ((torusMeasure d).prod volume) := hH.congr hg_eq
  have h_ae_s : ∀ᵐ s ∂volume, (fun y ↦ H (y, s)) =ᵐ[torusMeasure d] (fun y ↦ g (y, s)) ∧
      Integrable (fun y ↦ H (y, s)) (torusMeasure d) ∧
      Integrable (fun y ↦ g (y, s)) (torusMeasure d) := by
    have hsw1 : ∀ᵐ s ∂volume, (fun y ↦ H (y, s)) =ᵐ[torusMeasure d] (fun y ↦ g (y, s)) :=
      ae_ae_swap_of_ae_prod hg_eq
    filter_upwards [hsw1, hH.prod_left_ae, hg_int.prod_left_ae] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have h_ae_y : ∀ᵐ y ∂(torusMeasure d), (fun s ↦ H (y, s)) =ᵐ[volume] (fun s ↦ g (y, s)) :=
    Measure.ae_ae_of_ae_prod hg_eq
  have hmap_wrap : Measurable (fun q : ℝ × Euc d ↦ (wrapUnit (x - q.2), t - q.1)) :=
    (measurable_wrapUnit.comp (measurable_const.sub measurable_snd)).prodMk
      (measurable_const.sub measurable_fst)
  have hF_sm : StronglyMeasurable (fun q : ℝ × Euc d ↦
      M q.1 * (K q.2 * g (wrapUnit (x - q.2), t - q.1))) :=
    ((hMc.comp continuous_fst).stronglyMeasurable).mul
      (((hKc.comp continuous_snd).stronglyMeasurable).mul (hg_sm.comp_measurable hmap_wrap))
  have hg_slice : ∀ᵐ u ∂volume, Integrable (fun y ↦ g (y, t - u)) (torusMeasure d) :=
    (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hg_int.prod_left_ae
  have hg_norm_int : Integrable (fun u : ℝ ↦ ∫ z in unitCube d, |g (z, t - u)|) volume := by
    have h1 : Integrable (fun s : ℝ ↦ ∫ z in unitCube d, ‖g (z, s)‖) volume := by
      simpa [← torusMeasure_eq] using hg_int.norm.integral_prod_right
    have h2 : Integrable (fun u : ℝ ↦ ∫ z in unitCube d, ‖g (z, t - u)‖) volume :=
      (Measure.measurePreserving_sub_left volume t).integrable_comp_emb
        (Homeomorph.subLeft t).measurableEmbedding |>.mpr h1
    simpa [Real.norm_eq_abs] using h2
  have hF_prod : Integrable (fun q : ℝ × Euc d ↦
      M q.1 * (K q.2 * g (wrapUnit (x - q.2), t - q.1))) (volume.prod volume) := by
    rw [integrable_prod_iff hF_sm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hg_slice] with u hu
      have hsub : IntegrableOn (fun y ↦ g (wrapUnit (x - y), t - u))
          (closedBall (0 : Euc d) RK) volume := (hN _ hu x).1
      have h_eq : (fun y : Euc d ↦ M u * (K y * g (wrapUnit (x - y), t - u))) =
          (closedBall (0 : Euc d) RK).indicator
            (fun y ↦ M u * (K y * g (wrapUnit (x - y), t - u))) := by
        funext y
        by_cases hy : y ∈ closedBall (0 : Euc d) RK
        · simp [hy]
        · have hK0 : K y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)
          simp [hy, hK0]
      rw [h_eq, integrable_indicator_iff measurableSet_closedBall]
      refine (hsub.norm.const_mul (CM * CK)).mono'
        (hF_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable.restrict
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      calc |M u| * (|K y| * |g (wrapUnit (x - y), t - u)|)
          ≤ CM * (CK * |g (wrapUnit (x - y), t - u)|) :=
            mul_le_mul (hCM u) (mul_le_mul (hCK y) le_rfl (abs_nonneg _) hCK0)
              (by positivity) hCM0
        _ = CM * CK * |g (wrapUnit (x - y), t - u)| := by ring
    · refine ((hg_norm_int.const_mul (CM * CK * N)).indicator
          (s := closedBall (0 : ℝ) RM) measurableSet_closedBall).mono' ?_ ?_
      · have hm : AEStronglyMeasurable (fun q : ℝ × Euc d ↦
            ‖M q.1 * (K q.2 * g (wrapUnit (x - q.2), t - q.1))‖) (volume.prod volume) :=
          hF_sm.norm.aestronglyMeasurable
        exact hm.integral_prod_right'
      · filter_upwards [hg_slice] with u hu
        by_cases hu_mem : u ∈ closedBall (0 : ℝ) RM
        · rw [Set.indicator_of_mem hu_mem, Real.norm_eq_abs,
            abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          obtain ⟨hint_u, hbd_u⟩ := hN (fun y ↦ g (y, t - u)) hu x
          have h_ind : (fun y : Euc d ↦ ‖M u * (K y * g (wrapUnit (x - y), t - u))‖) =
              (closedBall (0 : Euc d) RK).indicator
                (fun y ↦ ‖M u * (K y * g (wrapUnit (x - y), t - u))‖) := by
            funext y; by_cases hy : y ∈ closedBall (0 : Euc d) RK
            · simp [hy]
            · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)]
          rw [h_ind, integral_indicator measurableSet_closedBall]
          have hint_F : IntegrableOn
              (fun y ↦ ‖M u * (K y * g (wrapUnit (x - y), t - u))‖)
              (closedBall (0 : Euc d) RK) volume := by
            refine (hint_u.norm.const_mul (CM * CK)).mono'
              (hF_sm.norm.comp_measurable measurable_prodMk_left).aestronglyMeasurable.restrict
              (ae_of_all _ fun y ↦ ?_)
            rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
            exact (mul_le_mul (hCM u) (mul_le_mul (hCK y) le_rfl (abs_nonneg _) hCK0)
              (by positivity) hCM0).trans_eq (by ring)
          calc ∫ y in closedBall (0 : Euc d) RK, ‖M u * (K y * g (wrapUnit (x - y), t - u))‖
              ≤ ∫ y in closedBall (0 : Euc d) RK, CM * CK * ‖g (wrapUnit (x - y), t - u)‖ := by
                refine setIntegral_mono_on hint_F (hint_u.norm.const_mul (CM * CK))
                  measurableSet_closedBall fun y _ ↦ ?_
                rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
                exact (mul_le_mul (hCM u) (mul_le_mul (hCK y) le_rfl (abs_nonneg _) hCK0)
                  (by positivity) hCM0).trans_eq (by ring)
            _ = CM * CK * ∫ y in closedBall (0 : Euc d) RK, |g (wrapUnit (x - y), t - u)| := by
                simp only [Real.norm_eq_abs]; exact integral_const_mul _ _
            _ ≤ CM * CK * ((N : ℝ) * ∫ z in unitCube d, |g (z, t - u)|) :=
                mul_le_mul_of_nonneg_left hbd_u (mul_nonneg hCM0 hCK0)
            _ = CM * CK * N * ∫ z in unitCube d, |g (z, t - u)| := by ring
        · have hM0 : M u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hu_mem (hRM h)
          rw [Set.indicator_of_notMem hu_mem]
          simp [hM0]
  have hLHS : (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun s ↦ periodicMollify δ hδ (fun y ↦ H (y, s)) x)) t =
      ∫ u : ℝ, ∫ y : Euc d, M u * (K y * g (wrapUnit (x - y), t - u)) := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      periodicMollify_eq_convolution]
    refine integral_congr_ae ?_
    have h_ae_u : ∀ᵐ u ∂volume, (fun y ↦ H (y, t - u)) =ᵐ[torusMeasure d] (fun y ↦ g (y, t - u)) :=
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
        (ae_ae_swap_of_ae_prod hg_eq)
    filter_upwards [h_ae_u] with u hu
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hwrap_u := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_wrapUnit_of_ae_torusMeasure hu)
    filter_upwards [hwrap_u] with y hy
    dsimp only [Function.comp_apply] at hy ⊢
    rw [hy]
  have hRHS : periodicMollify δ hδ
      (fun y ↦ (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s ↦ H (y, s))) t) x =
      ∫ y : Euc d, ∫ u : ℝ, M u * (K y * g (wrapUnit (x - y), t - u)) := by
    simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    refine integral_congr_ae ?_
    have h_wrap_y := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_wrapUnit_of_ae_torusMeasure h_ae_y)
    filter_upwards [h_wrap_y] with y hy
    change K y * ∫ u : ℝ, M u * H (wrapUnit (x - y), t - u) =
      ∫ u : ℝ, M u * (K y * g (wrapUnit (x - y), t - u))
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hy' : ∀ᵐ u ∂volume, H (wrapUnit (x - y), t - u) = g (wrapUnit (x - y), t - u) :=
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hy
    filter_upwards [hy'] with u hu
    rw [hu]; ring
  rw [hLHS, hRHS]
  exact integral_integral_swap hF_prod

private lemma aestronglyMeasurable_cylPeriodicMollify_scalar {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun p : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ f (y, p.2)) p.1)
      (cylinderMeasure d T) :=
  aestronglyMeasurable_periodicMollify_cylinder hδ hf

theorem memLp_cylPeriodicMollify_scalar {d : ℕ} {T δ : ℝ} (hδ : 0 < δ) {p : ENNReal}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : Euc d × ℝ → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) p
        (cylinderMeasure d T) ∧
      eLpNorm (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) p
          (cylinderMeasure d T) ≤ eLpNorm f p (cylinderMeasure d T) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hm := aestronglyMeasurable_cylPeriodicMollify_scalar hδ (hf.integrable hp)
  have hle : eLpNorm (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) p
      (cylinderMeasure d T) ≤ eLpNorm f p (cylinderMeasure d T) := by
    calc eLpNorm (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) p
          (cylinderMeasure d T)
        ≤ 1 * eLpNorm f p (cylinderMeasure d T) := by
          refine eLpNorm_le_of_ae_slice_left hp0 hp_top hm hf.aestronglyMeasurable ?_
          filter_upwards [ae_slice_memLp_left hp0 hp_top hf.aestronglyMeasurable hf] with t ⟨ht, _⟩
          simpa using eLpNorm_periodicMollify_le hp hδ ht
      _ = eLpNorm f p (cylinderMeasure d T) := one_mul _
  exact ⟨hle.trans_lt hf.eLpNorm_lt_top, hle⟩

theorem memLp_cylDoublePeriodicMollify {d : ℕ} {T δ : ℝ} (hδ : 0 < δ) {p : ENNReal}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : Euc d × ℝ → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) p
        (cylinderMeasure d T) ∧
      AEStronglyMeasurable
        (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1)
        (cylinderMeasure d T) ∧
      eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) p
          (cylinderMeasure d T) ≤ eLpNorm f p (cylinderMeasure d T) := by
  have h1 := memLp_cylPeriodicMollify_scalar hδ hp hp_top hf
  have h2 := memLp_cylPeriodicMollify_scalar hδ hp hp_top h1.1
  have heq : (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1) =
      fun q ↦ periodicMollify δ hδ (fun y ↦ periodicMollify δ hδ (fun z ↦ f (z, q.2)) y) q.1 := by
    funext q; rw [doublePeriodicMollify_eq]
  rw [heq]
  exact ⟨h2.1, h2.1.aestronglyMeasurable, h2.2.trans h1.2⟩

theorem memLp_cylDoublePeriodicMollify_vec {d : ℕ} {T δ : ℝ} (hδ : 0 < δ) {p : ENNReal}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {g : Euc d × ℝ → Euc d} (hg : MemLp g p (cylinderMeasure d T)) :
    MemLp (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) p
        (cylinderMeasure d T) ∧
      AEStronglyMeasurable
        (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1)
        (cylinderMeasure d T) ∧
      eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) p
          (cylinderMeasure d T) ≤ eLpNorm g p (cylinderMeasure d T) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hg_int : Integrable g (cylinderMeasure d T) := hg.integrable hp
  have hcomp_asm : ∀ i : Fin d, AEStronglyMeasurable
      (fun q : Euc d × ℝ ↦ (doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) i)
      (cylinderMeasure d T) := fun i ↦ by
    let P_i : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hgi_lp : MemLp (fun q ↦ (g q) i) p (cylinderMeasure d T) := by
      exact P_i.comp_memLp' hg
    have hgi_dm := memLp_cylDoublePeriodicMollify hδ hp hp_top hgi_lp
    have hae_i : (fun q : Euc d × ℝ ↦ (doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) i) =ᵐ[
        cylinderMeasure d T]
        fun q ↦ doublePeriodicMollify δ hδ (fun y ↦ (g (y, q.2)) i) q.1 := by
      have hae_t : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          ∀ x : Euc d, (doublePeriodicMollify δ hδ (fun y ↦ g (y, t)) x) i =
            doublePeriodicMollify δ hδ (fun y ↦ (g (y, t)) i) x := by
        filter_upwards [hg_int.prod_left_ae] with t ht x
        have h1_int : Integrable (periodicMollify δ hδ (fun y ↦ g (y, t))) (torusMeasure d) :=
          (eLpNorm_periodicMollify_le le_rfl hδ (memLp_one_iff_integrable.mpr ht) |>.trans_lt
            (memLp_one_iff_integrable.mpr ht).eLpNorm_lt_top |> memLp_one_iff_integrable.mp)
        rw [doublePeriodicMollify_eq, doublePeriodicMollify_eq]
        change P_i (periodicMollify δ hδ (periodicMollify δ hδ (fun y ↦ g (y, t))) x) = _
        rw [continuousLinearMap_comp_periodicMollify P_i hδ h1_int x]
        congr 1; funext z
        exact continuousLinearMap_comp_periodicMollify P_i hδ ht z
      filter_upwards [ae_prod_of_ae_snd hae_t] with ⟨x, t⟩ hx
      exact hx x
    exact hgi_dm.2.1.congr hae_i.symm
  have hsum_eq : (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) =
      ∑ i : Fin d, fun q : Euc d × ℝ ↦
        ((doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) i) •
          EuclideanSpace.single i (1 : ℝ) := by
    funext q
    rw [Finset.sum_apply]
    exact euc_eq_sum_single _
  have h_asm : AEStronglyMeasurable
      (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1)
      (cylinderMeasure d T) := by
    rw [hsum_eq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hcomp_asm i).smul aestronglyMeasurable_const
  have hle : eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) p
      (cylinderMeasure d T) ≤ eLpNorm g p (cylinderMeasure d T) := by
    calc eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1) p
          (cylinderMeasure d T)
        ≤ 1 * eLpNorm g p (cylinderMeasure d T) := by
          refine eLpNorm_le_of_ae_slice_left hp0 hp_top h_asm hg.aestronglyMeasurable ?_
          filter_upwards [ae_slice_memLp_left hp0 hp_top hg.aestronglyMeasurable hg] with t ⟨ht, _⟩
          rw [one_mul, doublePeriodicMollify_eq]
          have h1 := memLp_periodicMollify hp hδ ht
          exact (eLpNorm_periodicMollify_le hp hδ h1).trans (eLpNorm_periodicMollify_le hp hδ ht)
      _ = eLpNorm g p (cylinderMeasure d T) := one_mul _
  exact ⟨hle.trans_lt hg.eLpNorm_lt_top, h_asm, hle⟩

private lemma tendsto_cylDoublePeriodicMollify_core {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ENNReal} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {f : Euc d × ℝ → F}
    (hf : MemLp f p (cylinderMeasure d T))
    (hf_dm_asm : ∀ (δ : ℝ) (hδ : 0 < δ), AEStronglyMeasurable
      (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1)
      (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1 - f q) p
        (cylinderMeasure d T) ≤ ε := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let D : ∀ δ : ℝ, 0 < δ → Euc d × ℝ → F := fun δ hδ q ↦
    doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1 - f q
  have hD_meas : ∀ δ (hδ : 0 < δ), AEStronglyMeasurable (D δ hδ) (cylinderMeasure d T) :=
    fun δ hδ ↦ (hf_dm_asm δ hδ).sub hf.aestronglyMeasurable
  let bd : ℝ → ENNReal := fun t ↦
    ((2 : ENNReal) * eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d)) ^ p.toReal
  have hbd_int : ∫⁻ t, bd t ∂(volume.restrict (Set.Ioo 0 T)) ≠ ⊤ := by
    have heq : ∫⁻ t, bd t ∂(volume.restrict (Set.Ioo 0 T)) =
        ((2 : ENNReal) * eLpNorm f p (cylinderMeasure d T)) ^ p.toReal := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, cylinderMeasure,
        eLpNorm_rpow_eq_lintegral_left hp0 hp_top hf.aestronglyMeasurable]
      have hmeas : AEMeasurable (fun t ↦
          (eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d)) ^ p.toReal)
          (volume.restrict (Set.Ioo 0 T)) := by
        let g := hf.aestronglyMeasurable.mk f
        have hg_sm := hf.aestronglyMeasurable.stronglyMeasurable_mk
        have hsw : Measurable (Function.uncurry fun t x ↦ ‖g (x, t)‖ₑ ^ p.toReal) :=
          (hg_sm.comp_measurable measurable_swap).eNorm.pow_const p.toReal
        have hm : Measurable (fun t : ℝ ↦ ∫⁻ x : Euc d, ‖g (x, t)‖ₑ ^ p.toReal ∂(torusMeasure d)) :=
          Measurable.lintegral_prod_right hsw
        refine hm.aemeasurable.congr ?_
        have hae_t : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
            (fun x ↦ f (x, t)) =ᵐ[torusMeasure d] (fun x ↦ g (x, t)) :=
          ae_ae_swap_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk
        filter_upwards [hae_t] with t ht
        have hgt : StronglyMeasurable (fun x ↦ g (x, t)) :=
          hg_sm.comp_measurable measurable_prodMk_right
        rw [eLpNorm_congr_ae ht, eLpNorm_eq_eLpNorm' hp0 hp_top hgt.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
      rw [← lintegral_const_mul'' _ hmeas]
      refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [bd, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [heq]
    exact (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top).ne).ne
  have hslice := ae_slice_memLp_left hp0 hp_top hf.aestronglyMeasurable hf
  have hD_bd : ∀ δ (hδ : 0 < δ), ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (eLpNorm (fun x ↦ D δ hδ (x, t)) p (torusMeasure d)) ^ p.toReal ≤ bd t := by
    intro δ hδ
    filter_upwards [hslice] with t ⟨ht_lp, _ht_asm⟩
    have htri : eLpNorm (fun x ↦ D δ hδ (x, t)) p (torusMeasure d) ≤
        (2 : ENNReal) * eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d) := by
      have h1 := memLp_periodicMollify hp hδ ht_lp
      have h2 := (eLpNorm_periodicMollify_le hp hδ h1).trans
        (eLpNorm_periodicMollify_le hp hδ ht_lp)
      have hsub : (fun x ↦ D δ hδ (x, t)) =
          doublePeriodicMollify δ hδ (fun y ↦ f (y, t)) + -(fun x ↦ f (x, t)) := by
        funext x; simp [D, sub_eq_add_neg]
      rw [hsub]
      calc eLpNorm (doublePeriodicMollify δ hδ (fun y ↦ f (y, t)) + -(fun x ↦ f (x, t)))
            p (torusMeasure d)
          ≤ eLpNorm (doublePeriodicMollify δ hδ (fun y ↦ f (y, t))) p (torusMeasure d) +
              eLpNorm (-(fun x ↦ f (x, t))) p (torusMeasure d) := eLpNorm_add_le hp
        _ ≤ eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d) +
              eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d) := by
            rw [eLpNorm_neg]
            simp only [doublePeriodicMollify_eq]
            exact add_le_add h2 le_rfl
        _ = (2 : ENNReal) * eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d) := by rw [two_mul]
    exact ENNReal.rpow_le_rpow htri hp_pos.le
  have hD_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ η : ENNReal, 0 < η →
      ∃ δ₀ > 0, ∀ δ (hδ : 0 < δ), δ < δ₀ →
        eLpNorm (fun x ↦ D δ hδ (x, t)) p (torusMeasure d) ≤ η := by
    filter_upwards [hslice] with t ⟨ht_lp, _⟩ η hη
    exact tendsto_doublePeriodicMollify_eLpNorm hp hp_top ht_lp η hη
  exact exists_small_eLpNorm_of_ae_slice_left hp0 hp_top D hD_meas bd hbd_int hD_bd hD_lim

theorem tendsto_cylDoublePeriodicMollify_eLpNorm {d : ℕ} {T : ℝ} {p : ENNReal} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {f : Euc d × ℝ → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, q.2)) q.1 - f q) p
        (cylinderMeasure d T) ≤ ε :=
  tendsto_cylDoublePeriodicMollify_core hp hp_top hf fun _δ hδ ↦
    (memLp_cylDoublePeriodicMollify hδ hp hp_top hf).2.1

theorem tendsto_cylDoublePeriodicMollify_vec_eLpNorm {d : ℕ} {T : ℝ} {p : ENNReal} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {g : Euc d × ℝ → Euc d} (hg : MemLp g p (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1 - g q) p
        (cylinderMeasure d T) ≤ ε :=
  tendsto_cylDoublePeriodicMollify_core hp hp_top hg fun _δ hδ ↦
    (memLp_cylDoublePeriodicMollify_vec hδ hp hp_top hg).2.1

theorem tendsto_cylVRhoDelta_eLpNorm {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ) {γ : ENNReal} (hγ : 1 ≤ γ)
    (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ} (hw : MemLp w γ (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (cylVRhoDelta T ρ δ hδ w - cylVRho T ρ w) γ (cylinderMeasure d T) ≤ ε := by
  have hv := (memLp_cylVRho hρ hγ hγ_top hw.aestronglyMeasurable hw).1
  intro ε hε
  obtain ⟨δ₀, hδ₀, hlim⟩ := tendsto_cylDoublePeriodicMollify_eLpNorm hγ hγ_top hv ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ ?_⟩
  have heq : (cylVRhoDelta T ρ δ hδ w - cylVRho T ρ w) =
      fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ cylVRho T ρ w (y, q.2)) q.1 -
        cylVRho T ρ w q := by
    funext q; simp [cylVRhoDelta, adaptedV_eq]
  rw [heq]
  exact hlim δ hδ hlt

theorem tendsto_cylEtaRhoDelta_eLpNorm {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ) {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {r : ENNReal} (hr : 1 ≤ r)
    (hr_top : r ≠ ⊤) {z : Euc d × ℝ → ℝ} (hz : MemLp z r (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (cylEtaRhoDelta T a ρ δ hδ z - cylEtaRho T ρ z) r (cylinderMeasure d T) ≤ ε := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_lower_bound_periodic (ha.of_le bot_le) ha_pos
  have heta := (memLp_cylEtaRho hρ hr hr_top hz.aestronglyMeasurable hz).1
  obtain ⟨Ma, _hMa0, hMa⟩ := ha.of_le bot_le |>.bounded
  have ha_eta : MemLp (fun q : Euc d × ℝ ↦ a q.1 * cylEtaRho T ρ z q) r (cylinderMeasure d T) := by
    refine (heta.norm.const_mul Ma).mono'
      (((ha.of_le bot_le).1.continuous.comp continuous_fst).aestronglyMeasurable.mul
        heta.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1) (abs_nonneg _)
  intro ε hε
  let C : ENNReal := ENNReal.ofReal c⁻¹
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc0)).ne'
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨δ₀, hδ₀, hlim⟩ := tendsto_cylDoublePeriodicMollify_eLpNorm hr hr_top ha_eta (ε / C)
    (ENNReal.div_pos hε.ne' hCtop)
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ ?_⟩
  have hpt : ∀ q : Euc d × ℝ,
      |cylEtaRhoDelta T a ρ δ hδ z q - cylEtaRho T ρ z q| ≤
        c⁻¹ * |doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, q.2)) q.1 -
          a q.1 * cylEtaRho T ρ z q| := fun q ↦ by
    have hax : 0 < a q.1 := ha_pos q.1
    have hsplit : cylEtaRhoDelta T a ρ δ hδ z q - cylEtaRho T ρ z q =
        (a q.1)⁻¹ * (doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, q.2)) q.1 -
          a q.1 * cylEtaRho T ρ z q) := by
      simp only [cylEtaRhoDelta, adaptedEta_eq]
      field_simp [hax.ne']
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hax)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (hc q.1)) (abs_nonneg _)
  have heta_asm : AEStronglyMeasurable (cylEtaRhoDelta T a ρ δ hδ z - cylEtaRho T ρ z)
      (cylinderMeasure d T) := by
    have hinv_asm : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ (a q.1)⁻¹) (cylinderMeasure d T) :=
      (((ha.of_le bot_le).1.continuous.comp continuous_fst).inv₀
        fun q ↦ (ha_pos q.1).ne').aestronglyMeasurable
    have hdm_asm := (memLp_cylDoublePeriodicMollify hδ hr hr_top ha_eta).2.1
    have heq_fn : (fun q : Euc d × ℝ ↦ (a q.1)⁻¹ *
        doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, q.2)) q.1) =
        cylEtaRhoDelta T a ρ δ hδ z := by
      funext q; simp [cylEtaRhoDelta, adaptedEta_eq]
    exact ((hinv_asm.mul hdm_asm).congr (ae_of_all _ fun q ↦ congrFun heq_fn q)).sub
      heta.aestronglyMeasurable
  have heLp : eLpNorm (cylEtaRhoDelta T a ρ δ hδ z - cylEtaRho T ρ z) r (cylinderMeasure d T) ≤
      C * eLpNorm (fun q : Euc d × ℝ ↦
        doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, q.2)) q.1 -
          a q.1 * cylEtaRho T ρ z q) r (cylinderMeasure d T) := by
    have h1 : eLpNorm (cylEtaRhoDelta T a ρ δ hδ z - cylEtaRho T ρ z) r (cylinderMeasure d T) ≤
        eLpNorm (c⁻¹ • fun q : Euc d × ℝ ↦
          doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, q.2)) q.1 -
            a q.1 * cylEtaRho T ρ z q) r (cylinderMeasure d T) := by
      refine eLpNorm_mono_ae heta_asm (ae_of_all _ fun q ↦ ?_)
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hc0] using hpt q
    refine h1.trans_eq ?_
    rw [eLpNorm_const_smul]
    simp [C, Real.eNorm_eq_ofReal_abs, abs_of_pos hc0]
  calc eLpNorm (cylEtaRhoDelta T a ρ δ hδ z - cylEtaRho T ρ z) r (cylinderMeasure d T)
      ≤ C * eLpNorm (fun q : Euc d × ℝ ↦
          doublePeriodicMollify δ hδ (fun y ↦ a y * cylEtaRho T ρ z (y, q.2)) q.1 -
            a q.1 * cylEtaRho T ρ z q) r (cylinderMeasure d T) := heLp
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (hlim δ hδ hlt) bot_le
    _ = ε := ENNReal.mul_div_cancel hC0 hCtop

theorem tendsto_cylGrad_cylVRhoDelta_eLpNorm {d : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw : MemCylinderSpaceW1p T γ w) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (cylGrad (cylVRhoDelta T ρ δ hδ w) - cylGradVRho T ρ w) γ
        (cylinderMeasure d T) ≤ ε := by
  have hv_res := memLp_cylVRho hρ hγ hγ_top hw.1.aestronglyMeasurable hw.1
  have hgv_res := memLp_cylGradVRho hT hρ hγ hγ_top hw
  have hv_w1p : MemCylinderSpaceW1p T γ (cylVRho T ρ w) :=
    ⟨hv_res.1, cylGradVRho T ρ w, hgv_res.1, hasCylinderWeakGrad_cylVRho hT hρ hγ hγ_top hw⟩
  intro ε hε
  obtain ⟨δ₀, hδ₀, hlim⟩ := tendsto_cylDoublePeriodicMollify_vec_eLpNorm hγ hγ_top hgv_res.1 ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ ?_⟩
  have hgrad_ae : cylGrad (cylVRhoDelta T ρ δ hδ w) =ᵐ[cylinderMeasure d T]
      fun q ↦ doublePeriodicMollify δ hδ (fun y ↦ cylGradVRho T ρ w (y, q.2)) q.1 := by
    have hae_t : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        ∀ x : Euc d, cylGrad (cylVRhoDelta T ρ δ hδ w) (x, t) =
          doublePeriodicMollify δ hδ (fun y ↦ cylGradVRho T ρ w (y, t)) x := by
      have hae_slice := hv_w1p.ae_slice_memPeriodicW1p hT hγ hγ_top
      have hgv_weak := cylWeakGrad_cylVRho_ae_eq hT hρ hγ hγ_top hw
      have hgv_slice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          (fun x ↦ cylWeakGrad T (cylVRho T ρ w) (x, t)) =ᵐ[torusMeasure d]
            fun x ↦ cylGradVRho T ρ w (x, t) :=
        ae_ae_swap_of_ae_prod hgv_weak
      filter_upwards [hae_slice, hgv_slice] with t ⟨ht_w1p, ht_grad⟩ hgt_eq x
      have h1 : ∇ (periodicMollify δ hδ (fun y ↦ cylVRho T ρ w (y, t))) =
          periodicMollify δ hδ (periodicWeakGrad fun y ↦ cylVRho T ρ w (y, t)) :=
        gradient_periodicMollify_eq hδ ht_w1p.hasPeriodicWeakGrad
      have hp1_cd : IsPeriodicContDiff 1 (periodicMollify δ hδ (fun y ↦ cylVRho T ρ w (y, t))) :=
        (isPeriodicContDiff_periodicMollify hδ (ht_w1p.memLp.integrable hγ)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have h2 := gradient_periodicMollify_eq hδ hp1_cd.hasPeriodicWeakGrad
      rw [cylGrad, show (fun y ↦ cylVRhoDelta T ρ δ hδ w (y, t)) =
        adaptedV δ hδ (fun y ↦ cylVRho T ρ w (y, t)) from rfl,
        adaptedV_eq, doublePeriodicMollify_eq, h2, h1, doublePeriodicMollify_eq]
      rw [periodicMollify_eq_convolution, periodicMollify_eq_convolution,
        periodicMollify_eq_convolution, periodicMollify_eq_convolution]
      have hae_w : (periodicWeakGrad (fun y ↦ cylVRho T ρ w (y, t)) ∘ wrapUnit) =ᵐ[volume]
          ((fun y ↦ cylGradVRho T ρ w (y, t)) ∘ wrapUnit) :=
        ae_wrapUnit_of_ae_torusMeasure (ht_grad.trans hgt_eq)
      have hae_m : (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (periodicWeakGrad (fun y ↦ cylVRho T ρ w (y, t)) ∘ wrapUnit)) =
          (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            ((fun y ↦ cylGradVRho T ρ w (y, t)) ∘ wrapUnit)) := by
        funext z
        simp only [convolution_def]
        refine integral_congr_ae ?_
        have hshift := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hae_w
        filter_upwards [hshift] with u hu
        dsimp only [Function.comp_apply] at hu ⊢
        rw [hu]
      rw [hae_m]
    filter_upwards [ae_prod_of_ae_snd hae_t] with ⟨x, t⟩ hx
    exact hx x
  calc eLpNorm (cylGrad (cylVRhoDelta T ρ δ hδ w) - cylGradVRho T ρ w) γ (cylinderMeasure d T)
      = eLpNorm (fun q : Euc d × ℝ ↦
          doublePeriodicMollify δ hδ (fun y ↦ cylGradVRho T ρ w (y, q.2)) q.1 - cylGradVRho T ρ w q)
          γ (cylinderMeasure d T) := eLpNorm_congr_ae (hgrad_ae.sub EventuallyEq.rfl)
    _ ≤ ε := hlim δ hδ hlt

lemma aestronglyMeasurable_spatialConv_prod {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Euc d → ℝ} (hKc : Continuous K)
    {H : Euc d × ℝ → F} (hH : Integrable H ((torusMeasure d).prod volume)) :
    AEStronglyMeasurable
      (fun q : Euc d × ℝ ↦
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ (fun z ↦ H (z, q.2)) (wrapUnit y))) q.1)
      ((torusMeasure d).prod volume) := by
  let g := hH.aestronglyMeasurable.mk H
  have hg_sm : StronglyMeasurable g := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq : H =ᵐ[(torusMeasure d).prod volume] g := hH.aestronglyMeasurable.ae_eq_mk
  have hmap : Measurable (fun z : (Euc d × ℝ) × Euc d ↦ (wrapUnit (z.1.1 - z.2), z.1.2)) :=
    (measurable_wrapUnit.comp (measurable_fst.fst.sub measurable_snd)).prodMk measurable_fst.snd
  have hF_sm : StronglyMeasurable
      (fun z : (Euc d × ℝ) × Euc d ↦ K z.2 • g (wrapUnit (z.1.1 - z.2), z.1.2)) :=
    (hKc.comp continuous_snd).stronglyMeasurable.smul (hg_sm.comp_measurable hmap)
  have hint_sm : StronglyMeasurable
      (fun q : Euc d × ℝ ↦ ∫ y : Euc d, K y • g (wrapUnit (q.1 - y), q.2)) :=
    hF_sm.integral_prod_right'
  have hae_s : ∀ᵐ s ∂volume, (fun y ↦ H (y, s)) =ᵐ[torusMeasure d] (fun y ↦ g (y, s)) :=
    ae_ae_swap_of_ae_prod hg_eq
  have hae_conv : ∀ᵐ s ∂volume, ∀ x : Euc d,
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ (fun z ↦ H (z, s)) (wrapUnit y))) x =
        ∫ y : Euc d, K y • g (wrapUnit (x - y), s) := by
    filter_upwards [hae_s] with s hs x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    refine integral_congr_ae ?_
    have hwrap_s := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_wrapUnit_of_ae_torusMeasure hs)
    filter_upwards [hwrap_s] with y hy
    dsimp only [Function.comp_apply] at hy ⊢
    rw [hy]
  refine hint_sm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_prod_of_ae_snd hae_conv] with ⟨x, s⟩ hx
  exact (hx x).symm

lemma integrable_periodicMollify_prod {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume)) :
    Integrable (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, q.2)) q.1)
      ((torusMeasure d).prod volume) := by
  have hm : AEStronglyMeasurable
      (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, q.2)) q.1)
      ((torusMeasure d).prod volume) := by
    simp_rw [periodicMollify_eq_convolution]
    exact aestronglyMeasurable_spatialConv_prod (contDiff_spatialMollKernel hδ).continuous hH
  have hle : eLpNorm (fun q : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, q.2)) q.1) 1
      ((torusMeasure d).prod volume) ≤ 1 * eLpNorm H 1 ((torusMeasure d).prod volume) := by
    refine eLpNorm_le_of_ae_slice_left one_ne_zero ENNReal.one_ne_top hm
      hH.aestronglyMeasurable ?_
    filter_upwards [ae_slice_memLp_left one_ne_zero ENNReal.one_ne_top
      hH.aestronglyMeasurable (memLp_one_iff_integrable.mpr hH)] with t ⟨ht, _⟩
    simpa using eLpNorm_periodicMollify_le le_rfl hδ ht
  exact memLp_one_iff_integrable.mp (hle.trans_lt
    (by simpa using (memLp_one_iff_integrable.mpr hH).eLpNorm_lt_top))

private lemma integrable_doublePeriodicMollify_prod {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume)) :
    Integrable (fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ H (y, q.2)) q.1)
      ((torusMeasure d).prod volume) := by
  have h1 := integrable_periodicMollify_prod hδ hH
  have h2 := integrable_periodicMollify_prod hδ h1
  simpa only [doublePeriodicMollify_eq] using h2

private lemma integrable_periodicMollify_slice_t {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume)) (x : Euc d) :
    Integrable (fun s : ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, s)) x) volume := by
  let K := spatialMollKernel d δ hδ
  have hKc : Continuous K := (contDiff_spatialMollKernel hδ).continuous
  have hKs : HasCompactSupport K := hasCompactSupport_spatialMollKernel hδ
  obtain ⟨RK, hRK0, hRK⟩ := support_subset_closedBall_of_hasCompactSupport hKs
  obtain ⟨CK, hCK0, hCK⟩ : ∃ C ≥ 0, ∀ y, |K y| ≤ C := by
    simpa [Real.norm_eq_abs] using exists_bound_of_continuous_hasCompactSupport hKc hKs
  obtain ⟨N, hN⟩ := integral_closedBall_wrapUnit_sub_le RK hRK0
  let g := hH.aestronglyMeasurable.mk H
  have hg_sm : StronglyMeasurable g := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq : H =ᵐ[(torusMeasure d).prod volume] g := hH.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g ((torusMeasure d).prod volume) := hH.congr hg_eq
  have hmap : Measurable (fun q : ℝ × Euc d ↦ (wrapUnit (x - q.2), q.1)) :=
    (measurable_wrapUnit.comp (measurable_const.sub measurable_snd)).prodMk measurable_fst
  have hF_sm : StronglyMeasurable (fun q : ℝ × Euc d ↦ K q.2 * g (wrapUnit (x - q.2), q.1)) :=
    (hKc.comp continuous_snd).stronglyMeasurable.mul (hg_sm.comp_measurable hmap)
  have hconv_sm : StronglyMeasurable
      (fun s : ℝ ↦ ∫ y : Euc d, K y * g (wrapUnit (x - y), s)) :=
    hF_sm.integral_prod_right'
  have hae_s : ∀ᵐ s ∂volume, (fun y ↦ H (y, s)) =ᵐ[torusMeasure d] (fun y ↦ g (y, s)) :=
    ae_ae_swap_of_ae_prod hg_eq
  have hae_eq : (fun s : ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, s)) x) =ᵐ[volume]
      fun s ↦ ∫ y : Euc d, K y * g (wrapUnit (x - y), s) := by
    filter_upwards [hae_s] with s hs
    simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    refine integral_congr_ae ?_
    have hwrap_s := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_wrapUnit_of_ae_torusMeasure hs)
    filter_upwards [hwrap_s] with y hy
    dsimp only [Function.comp_apply] at hy ⊢
    rw [hy]
  have hg_norm_int : Integrable (fun s : ℝ ↦ ∫ z in unitCube d, |g (z, s)|) volume := by
    simpa [← torusMeasure_eq, Real.norm_eq_abs] using hg_int.norm.integral_prod_right
  refine (hg_norm_int.const_mul (CK * N)).mono' (hconv_sm.aestronglyMeasurable.congr hae_eq.symm)
    ?_
  filter_upwards [hae_eq, hg_int.prod_left_ae] with s hs_eq hs_int
  rw [hs_eq, Real.norm_eq_abs]
  obtain ⟨hint_s, hbd_s⟩ := hN (fun y ↦ g (y, s)) hs_int x
  have h_ind : (fun y : Euc d ↦ K y * g (wrapUnit (x - y), s)) =
      (closedBall (0 : Euc d) RK).indicator (fun y ↦ K y * g (wrapUnit (x - y), s)) := by
    funext y; by_cases hy : y ∈ closedBall (0 : Euc d) RK
    · simp [hy]
    · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)]
  have hint_full : Integrable (fun y : Euc d ↦ K y * g (wrapUnit (x - y), s)) volume := by
    rw [h_ind, integrable_indicator_iff measurableSet_closedBall]
    refine (hint_s.norm.const_mul CK).mono'
      (hF_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable.restrict
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hCK y) (abs_nonneg _)
  calc |∫ y : Euc d, K y * g (wrapUnit (x - y), s)|
      ≤ ∫ y : Euc d, |K y * g (wrapUnit (x - y), s)| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : Euc d ↦ K y * g (wrapUnit (x - y), s))
    _ = ∫ y in closedBall (0 : Euc d) RK, |K y * g (wrapUnit (x - y), s)| := by
          rw [← integral_indicator measurableSet_closedBall]
          congr 1; funext y; by_cases hy : y ∈ closedBall (0 : Euc d) RK
          · simp [hy]
          · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)]
    _ ≤ ∫ y in closedBall (0 : Euc d) RK, CK * ‖g (wrapUnit (x - y), s)‖ := by
          refine setIntegral_mono_on (hint_full.norm.integrableOn.congr_fun
            (fun _ _ ↦ by simp [Real.norm_eq_abs]) measurableSet_closedBall)
            (hint_s.norm.const_mul CK) measurableSet_closedBall fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hCK y) (abs_nonneg _)
    _ = CK * ∫ y in closedBall (0 : Euc d) RK, |g (wrapUnit (x - y), s)| := by
          simp only [Real.norm_eq_abs]; exact integral_const_mul _ _
    _ ≤ CK * ((N : ℝ) * ∫ z in unitCube d, |g (z, s)|) := mul_le_mul_of_nonneg_left hbd_s hCK0
    _ = CK * N * ∫ z in unitCube d, |g (z, s)| := by ring

private lemma cylTimeDeriv_doubleTimeConv_comm {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {M : ℝ → ℝ} (hMc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M) (hMs : HasCompactSupport M)
    (h_deriv_eq : ∀ {g : ℝ → ℝ}, LocallyIntegrable g volume →
      deriv (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
        deriv M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
    (hM_one : ∀ {g : ℝ → ℝ}, Integrable g volume →
      Integrable (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) volume)
    (hM_prod : ∀ {H : Euc d × ℝ → ℝ}, Integrable H ((torusMeasure d).prod volume) →
      Integrable (fun q : Euc d × ℝ ↦
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s ↦ H (q.1, s))) q.2)
        ((torusMeasure d).prod volume))
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    deriv (fun s ↦
      (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (zeroExtIoo T (fun r ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, r)) x)))) s) t =
    doublePeriodicMollify δ hδ (fun y ↦
      deriv (fun s ↦ (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (zeroExtIoo T (fun r ↦ f (y, r))))) s) t) x := by
  let H₀ : Euc d × ℝ → ℝ := fun q ↦ zeroExtIoo T (fun r ↦ f (q.1, r)) q.2
  have hH₀ : Integrable H₀ ((torusMeasure d).prod volume) := integrable_zeroExtIoo_prod hf
  have hH₀_1 := integrable_periodicMollify_prod hδ hH₀
  have _hH₀_2 := integrable_doublePeriodicMollify_prod hδ hH₀
  have h_zero : (zeroExtIoo T (fun r ↦ doublePeriodicMollify δ hδ
      (fun y ↦ f (y, r)) x)) =
      fun r ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, r)) x := by
    funext r
    by_cases hr : r ∈ Set.Ioo 0 T
    · simp [H₀, zeroExtIoo_eq_self hr]
    · simp [H₀, zeroExtIoo_eq_zero hr, doublePeriodicMollify_eq, periodicMollify_eq_convolution,
        convolution_def]
  have hslice_dm : Integrable (fun r : ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, r)) x)
      volume := by
    simpa only [doublePeriodicMollify_eq] using integrable_periodicMollify_slice_t hδ hH₀_1 x
  have hM1_loc : LocallyIntegrable (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun r ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, r)) x)) volume :=
    (hM_one hslice_dm).locallyIntegrable
  rw [h_zero, h_deriv_eq hM1_loc]
  have hdMc : Continuous (deriv M) := hMc.continuous_deriv (by simp)
  have hdMs : HasCompactSupport (deriv M) := by
    change HasCompactSupport (fun s : ℝ ↦ fderiv ℝ M s (1 : ℝ))
    exact (hMs.fderiv ℝ).comp_left (g := fun T : ℝ →L[ℝ] ℝ ↦ T (1 : ℝ)) rfl
  have h1 : ∀ s : ℝ, (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun r ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, r)) x)) s =
      doublePeriodicMollify δ hδ (fun y ↦
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r))) s) x := fun s ↦ by
    simp only [doublePeriodicMollify_eq]
    rw [conv_time_comm_periodicMollify hδ hMc.continuous hMs hH₀_1 x s]
    congr 1; funext z
    exact conv_time_comm_periodicMollify hδ hMc.continuous hMs hH₀ z s
  have hM_H₀ : Integrable (fun q : Euc d × ℝ ↦
      (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (q.1, r))) q.2)
      ((torusMeasure d).prod volume) := hM_prod hH₀
  have hM_H₀_1 := integrable_periodicMollify_prod hδ hM_H₀
  have h1_fun : (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun r ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, r)) x)) =
      fun s ↦ doublePeriodicMollify δ hδ (fun y ↦
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r))) s) x :=
    funext h1
  rw [h1_fun]
  have hcomm : (deriv M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun s ↦ doublePeriodicMollify δ hδ (fun y ↦
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r))) s) x)) t =
      doublePeriodicMollify δ hδ (fun y ↦
        (deriv M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r)))) t) x := by
    simp only [doublePeriodicMollify_eq]
    rw [conv_time_comm_periodicMollify hδ hdMc hdMs hM_H₀_1 x t]
    congr 1; funext z
    exact conv_time_comm_periodicMollify hδ hdMc hdMs hM_H₀ z t
  rw [hcomm]
  have hae_y : ∀ᵐ y ∂(torusMeasure d),
      (deriv M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r)))) t =
      deriv (fun s ↦ (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (zeroExtIoo T fun r ↦ f (y, r)))) s) t := by
    filter_upwards [hH₀.prod_right_ae] with y hy
    have hMy : Integrable (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r))) volume :=
      hM_one hy
    change (deriv M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r)))) t = _
    rw [← h_deriv_eq hMy.locallyIntegrable]
  let F₁ : Euc d → ℝ := fun y ↦ (deriv M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H₀ (y, r)))) t
  let F₂ : Euc d → ℝ := fun y ↦ deriv (fun s ↦ (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (M ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (zeroExtIoo T fun r ↦ f (y, r)))) s) t
  have hwrap : (F₁ ∘ wrapUnit) =ᵐ[volume] (F₂ ∘ wrapUnit) := ae_wrapUnit_of_ae_torusMeasure hae_y
  have hp1 : ∀ z : Euc d, periodicMollify δ hδ F₁ z = periodicMollify δ hδ F₂ z := fun z ↦ by
    simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    refine integral_congr_ae ?_
    have hsh := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hwrap
    filter_upwards [hsh] with y hy
    rw [hy]
  rw [doublePeriodicMollify_eq, doublePeriodicMollify_eq]
  change periodicMollify δ hδ (periodicMollify δ hδ F₁) x =
    periodicMollify δ hδ (periodicMollify δ hδ F₂) x
  rw [funext hp1]

private lemma integrable_timeConv_prod_of_le {d : ℕ} {K : ℝ → ℝ} (hKc : Continuous K)
    (hK_le : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h volume →
      eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) 1 volume ≤ eLpNorm h 1 volume)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume)) :
    Integrable (fun q : Euc d × ℝ ↦
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s ↦ H (q.1, s))) q.2)
      ((torusMeasure d).prod volume) := by
  let g := hH.aestronglyMeasurable.mk H
  have hg_sm : StronglyMeasurable g := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq : H =ᵐ[(torusMeasure d).prod volume] g := hH.aestronglyMeasurable.ae_eq_mk
  have hmap : Measurable (fun z : (Euc d × ℝ) × ℝ ↦ (z.1.1, z.1.2 - z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have hF_sm : StronglyMeasurable (fun z : (Euc d × ℝ) × ℝ ↦ K z.2 * g (z.1.1, z.1.2 - z.2)) :=
    (hKc.comp continuous_snd).stronglyMeasurable.mul (hg_sm.comp_measurable hmap)
  let G : Euc d × ℝ → ℝ := fun q ↦ ∫ u : ℝ, K u * g (q.1, q.2 - u)
  have hG_sm : StronglyMeasurable G := hF_sm.integral_prod_right'
  have hae_x : ∀ᵐ x ∂(torusMeasure d), (fun s ↦ H (x, s)) =ᵐ[volume] (fun s ↦ g (x, s)) :=
    Measure.ae_ae_of_ae_prod hg_eq
  have hae_x_eq : ∀ᵐ x ∂(torusMeasure d),
      (fun s : ℝ ↦ (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H (x, r))) s) =
        fun s : ℝ ↦ G (x, s) := by
    filter_upwards [hae_x] with x hx
    funext s
    simp only [G, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hsh := (Measure.measurePreserving_sub_left volume s).quasiMeasurePreserving.ae hx
    filter_upwards [hsh] with u hu
    rw [hu]
  have h_eq_G : (fun q : Euc d × ℝ ↦
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s ↦ H (q.1, s))) q.2) =ᵐ[
      (torusMeasure d).prod volume] G := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := torusMeasure d)
      (ν := volume)).ae hae_x_eq] with ⟨x, t⟩ hx
    exact congrFun hx t
  have hG_eLp : eLpNorm G 1 ((torusMeasure d).prod volume) ≤
      eLpNorm H 1 ((torusMeasure d).prod volume) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hG_sm.aestronglyMeasurable,
      lintegral_prod _ hG_sm.eNorm.aemeasurable]
    have h_inner : (fun x : Euc d ↦ ∫⁻ s : ℝ, ‖G (x, s)‖ₑ ∂volume) ≤ᵐ[torusMeasure d]
        fun x : Euc d ↦ ∫⁻ s : ℝ, ‖g (x, s)‖ₑ ∂volume := by
      filter_upwards [hae_x, hae_x_eq, hH.prod_right_ae] with x hxg hGeq hx_int
      have hconv_asm : AEStronglyMeasurable
          (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H (x, r))) volume :=
        (hG_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable.congr
          (ae_of_all _ fun s ↦ (congrFun hGeq s).symm)
      have h1 : (∫⁻ s : ℝ, ‖G (x, s)‖ₑ ∂volume) =
          eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ H (x, r))) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hconv_asm]
        refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [congrFun hGeq s]
      have h2 := hK_le hx_int.aestronglyMeasurable
      have h3 : eLpNorm (fun r ↦ H (x, r)) 1 volume = ∫⁻ s : ℝ, ‖g (x, s)‖ₑ ∂volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hx_int.aestronglyMeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [hxg] with s hs
        rw [hs]
      exact h1.symm ▸ h3 ▸ h2
    calc ∫⁻ x : Euc d, ∫⁻ s : ℝ, ‖G (x, s)‖ₑ ∂volume ∂(torusMeasure d)
        ≤ ∫⁻ x : Euc d, ∫⁻ s : ℝ, ‖g (x, s)‖ₑ ∂volume ∂(torusMeasure d) :=
          lintegral_mono_ae h_inner
      _ = ∫⁻ q : Euc d × ℝ, ‖g q‖ₑ ∂((torusMeasure d).prod volume) :=
          (lintegral_prod _ hg_sm.eNorm.aemeasurable).symm
      _ = eLpNorm g 1 ((torusMeasure d).prod volume) :=
          (eLpNorm_one_eq_lintegral_eNorm hg_sm.aestronglyMeasurable).symm
      _ = eLpNorm H 1 ((torusMeasure d).prod volume) := eLpNorm_congr_ae hg_eq.symm
  refine memLp_one_iff_integrable.mp ?_
  change eLpNorm (fun q ↦ (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun s ↦ H (q.1, s))) q.2) 1 ((torusMeasure d).prod volume) < ⊤
  rw [eLpNorm_congr_ae h_eq_G]
  exact hG_eLp.trans_lt (memLp_one_iff_integrable.mpr hH).eLpNorm_lt_top

lemma integrable_bwdTimeMoll_prod {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume)) :
    Integrable (fun q : Euc d × ℝ ↦ bwdTimeMoll ρ (fun s ↦ H (q.1, s)) q.2)
      ((torusMeasure d).prod volume) := by
  have hle : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h volume →
      eLpNorm (bwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) 1 volume ≤
        eLpNorm h 1 volume := fun {_} hha ↦ by
    simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hha
  simpa [bwdTimeMoll_eq_convolution] using
    integrable_timeConv_prod_of_le (contDiff_bwdTimeKernel ρ).continuous hle hH

lemma integrable_fwdTimeMoll_prod {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {H : Euc d × ℝ → ℝ} (hH : Integrable H ((torusMeasure d).prod volume)) :
    Integrable (fun q : Euc d × ℝ ↦ fwdTimeMoll ρ (fun s ↦ H (q.1, s)) q.2)
      ((torusMeasure d).prod volume) := by
  have hle : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h volume →
      eLpNorm (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) 1 volume ≤
        eLpNorm h 1 volume := fun {_} hha ↦ by
    simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le le_rfl hρ hha
  simpa [fwdTimeMoll_eq_convolution] using
    integrable_timeConv_prod_of_le (contDiff_fwdTimeKernel ρ).continuous hle hH

lemma const_mul_fwdTimeMoll_eq {ρ : ℝ} (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    c * fwdTimeMoll ρ f t = fwdTimeMoll ρ (fun s ↦ c * f s) t := by
  simp only [fwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, ← integral_const_mul]
  congr 1; funext u; ring

theorem cylTimeDeriv_cylVRhoDelta_eq_adaptedV {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylTimeDeriv (cylVRhoDelta T ρ δ hδ w) (x, t) =
      doublePeriodicMollify δ hδ (fun y ↦ cylDtVRho T ρ w (y, t)) x := by
  rw [cylTimeDeriv_cylVRhoDelta hρ hδ hw x t]
  have h_comm := cylTimeDeriv_doubleTimeConv_comm (T := T) hδ
    (contDiff_bwdTimeKernel ρ) (hasCompactSupport_bwdTimeKernel hρ)
    (fun {g} hg ↦ by simpa [bwdTimeMoll_eq_convolution] using deriv_bwdTimeMoll hρ hg)
    (fun {g} hg ↦ by
      have h1 : eLpNorm (bwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 1 volume ≤
          eLpNorm g 1 volume := by
        simpa [bwdTimeMoll_eq_convolution] using
          eLpNorm_bwdTimeMoll_le le_rfl hρ hg.aestronglyMeasurable
      exact memLp_one_iff_integrable.mp
        (h1.trans_lt (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top))
    (fun {H} hH ↦ by
      simpa only [bwdTimeMoll_eq_convolution] using integrable_bwdTimeMoll_prod hρ hH)
    hw x t
  simpa only [bwdTimeMoll_eq_convolution, adaptedV_eq, cylDtVRho] using h_comm

theorem cylTimeDeriv_cylEtaRhoDelta_eq_adaptedEta {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {z : Euc d × ℝ → ℝ}
    (hz : Integrable z (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) (x, t) =
      adaptedEta a δ hδ (fun y ↦ cylDtEtaRho T ρ z (y, t)) x := by
  obtain ⟨Ma, _, hMa⟩ := ha.of_le bot_le |>.bounded
  have haz : Integrable (fun q : Euc d × ℝ ↦ a q.1 * z q) (cylinderMeasure d T) := by
    refine (hz.norm.const_mul Ma).mono'
      (((ha.of_le bot_le).1.continuous.comp continuous_fst).aestronglyMeasurable.mul
        hz.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1) (abs_nonneg _)
  have h_comm := cylTimeDeriv_doubleTimeConv_comm (T := T) hδ
    (contDiff_fwdTimeKernel ρ) (hasCompactSupport_fwdTimeKernel hρ)
    (fun {g} hg ↦ by simpa [fwdTimeMoll_eq_convolution] using deriv_fwdTimeMoll hρ hg)
    (fun {g} hg ↦ by
      have h1 : eLpNorm (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 1 volume ≤
          eLpNorm g 1 volume := by
        simpa [fwdTimeMoll_eq_convolution] using
          eLpNorm_fwdTimeMoll_le le_rfl hρ hg.aestronglyMeasurable
      exact memLp_one_iff_integrable.mp
        (h1.trans_lt (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top))
    (fun {H} hH ↦ by
      simpa only [fwdTimeMoll_eq_convolution] using integrable_fwdTimeMoll_prod hρ hH)
    haz x t
  rw [cylTimeDeriv_cylEtaRhoDelta ha ha_pos hρ hδ hz x t]
  simp only [fwdTimeMoll_eq_convolution]
  rw [h_comm, adaptedEta_eq]
  congr 2; funext y
  have h_in2 : (fun s : ℝ ↦ (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (zeroExtIoo T fun r ↦ a y * z (y, r)))) s) =
      fun s : ℝ ↦ a y * fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo T fun r ↦ z (y, r))) s := by
    funext s
    symm
    calc a y * fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo T fun r ↦ z (y, r))) s
        = fwdTimeMoll ρ (fun s ↦ a y * fwdTimeMoll ρ (zeroExtIoo T fun r ↦ z (y, r)) s) s :=
          const_mul_fwdTimeMoll_eq _ _ _
      _ = fwdTimeMoll ρ (fun s ↦ fwdTimeMoll ρ (fun r ↦ a y * zeroExtIoo T (fun r ↦ z (y, r)) r) s)
          s := by
          congr 1; funext s; exact const_mul_fwdTimeMoll_eq _ _ _
      _ = (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (zeroExtIoo T fun r ↦ a y * z (y, r)))) s := by
          simp only [fwdTimeMoll_eq_convolution]
          refine congrArg (fun g : ℝ → ℝ ↦
            (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)) s) ?_
          funext r
          by_cases hr : r ∈ Set.Ioo 0 T
          · simp [zeroExtIoo_eq_self hr]
          · simp [zeroExtIoo_eq_zero hr]
  rw [h_in2, deriv_const_mul_field]
  rfl

theorem tendsto_cylTimeDeriv_cylVRhoDelta_eLpNorm {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ)
    {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw : MemLp w γ (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (cylTimeDeriv (cylVRhoDelta T ρ δ hδ w) - cylDtVRho T ρ w) γ
        (cylinderMeasure d T) ≤ ε := by
  have hdt := (memLp_cylDtVRho hρ hγ hγ_top hw.aestronglyMeasurable hw).1
  intro ε hε
  obtain ⟨δ₀, hδ₀, hlim⟩ := tendsto_cylDoublePeriodicMollify_eLpNorm hγ hγ_top hdt ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ ?_⟩
  have heq : (cylTimeDeriv (cylVRhoDelta T ρ δ hδ w) - cylDtVRho T ρ w) =
      fun q : Euc d × ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ cylDtVRho T ρ w (y, q.2)) q.1 -
        cylDtVRho T ρ w q := by
    funext ⟨x, t⟩
    simp [cylTimeDeriv_cylVRhoDelta_eq_adaptedV hρ hδ (hw.integrable hγ) x t]
  rw [heq]
  exact hlim δ hδ hlt

theorem tendsto_cylTimeDeriv_cylEtaRhoDelta_eLpNorm {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ)
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x)
    {r : ENNReal} (hr : 1 ≤ r) (hr_top : r ≠ ⊤) {z : Euc d × ℝ → ℝ}
    (hz : MemLp z r (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) - cylDtEtaRho T ρ z) r
        (cylinderMeasure d T) ≤ ε := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_lower_bound_periodic (ha.of_le bot_le) ha_pos
  have hdt := (memLp_cylDtEtaRho hρ hr hr_top hz.aestronglyMeasurable hz).1
  obtain ⟨Ma, _, hMa⟩ := ha.of_le bot_le |>.bounded
  have ha_dt : MemLp (fun q : Euc d × ℝ ↦ a q.1 * cylDtEtaRho T ρ z q) r (cylinderMeasure d T) := by
    refine (hdt.norm.const_mul Ma).mono'
      (((ha.of_le bot_le).1.continuous.comp continuous_fst).aestronglyMeasurable.mul
        hdt.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMa q.1) (abs_nonneg _)
  intro ε hε
  let C : ENNReal := ENNReal.ofReal c⁻¹
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc0)).ne'
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨δ₀, hδ₀, hlim⟩ := tendsto_cylDoublePeriodicMollify_eLpNorm hr hr_top ha_dt (ε / C)
    (ENNReal.div_pos hε.ne' hCtop)
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ ?_⟩
  have hpt : ∀ q : Euc d × ℝ,
      |cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) q - cylDtEtaRho T ρ z q| ≤
        c⁻¹ * |doublePeriodicMollify δ hδ (fun y ↦ a y * cylDtEtaRho T ρ z (y, q.2)) q.1 -
          a q.1 * cylDtEtaRho T ρ z q| := fun ⟨x, t⟩ ↦ by
    rw [cylTimeDeriv_cylEtaRhoDelta_eq_adaptedEta hρ hδ ha ha_pos (hz.integrable hr) x t,
      adaptedEta_eq]
    have hax : 0 < a x := ha_pos x
    have hsplit : (a x)⁻¹ * doublePeriodicMollify δ hδ
        (fun y ↦ a y * cylDtEtaRho T ρ z (y, t)) x - cylDtEtaRho T ρ z (x, t) =
        (a x)⁻¹ * (doublePeriodicMollify δ hδ (fun y ↦ a y * cylDtEtaRho T ρ z (y, t)) x -
          a x * cylDtEtaRho T ρ z (x, t)) := by
      field_simp [hax.ne']
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hax)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (hc x)) (abs_nonneg _)
  have hdt_asm : AEStronglyMeasurable
      (cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) - cylDtEtaRho T ρ z) (cylinderMeasure d T) := by
    have hinv_asm : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ (a q.1)⁻¹) (cylinderMeasure d T) :=
      (((ha.of_le bot_le).1.continuous.comp continuous_fst).inv₀
        fun q ↦ (ha_pos q.1).ne').aestronglyMeasurable
    have hdm_asm := (memLp_cylDoublePeriodicMollify hδ hr hr_top ha_dt).2.1
    have heq_fn : (fun q : Euc d × ℝ ↦ (a q.1)⁻¹ *
        doublePeriodicMollify δ hδ (fun y ↦ a y * cylDtEtaRho T ρ z (y, q.2)) q.1) =
        cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) := by
      funext ⟨x, t⟩
      rw [cylTimeDeriv_cylEtaRhoDelta_eq_adaptedEta hρ hδ ha ha_pos (hz.integrable hr) x t,
        adaptedEta_eq]
    exact ((hinv_asm.mul hdm_asm).congr (ae_of_all _ fun q ↦ congrFun heq_fn q)).sub
      hdt.aestronglyMeasurable
  have heLp : eLpNorm (cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) - cylDtEtaRho T ρ z) r
      (cylinderMeasure d T) ≤
      C * eLpNorm (fun q : Euc d × ℝ ↦
        doublePeriodicMollify δ hδ (fun y ↦ a y * cylDtEtaRho T ρ z (y, q.2)) q.1 -
          a q.1 * cylDtEtaRho T ρ z q) r (cylinderMeasure d T) := by
    have h1 : eLpNorm (cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) - cylDtEtaRho T ρ z) r
        (cylinderMeasure d T) ≤
        eLpNorm (c⁻¹ • fun q : Euc d × ℝ ↦
          doublePeriodicMollify δ hδ (fun y ↦ a y * cylDtEtaRho T ρ z (y, q.2)) q.1 -
            a q.1 * cylDtEtaRho T ρ z q) r (cylinderMeasure d T) := by
      refine eLpNorm_mono_ae hdt_asm (ae_of_all _ fun q ↦ ?_)
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hc0] using hpt q
    refine h1.trans_eq ?_
    rw [eLpNorm_const_smul]
    simp [C, Real.eNorm_eq_ofReal_abs, abs_of_pos hc0]
  calc eLpNorm (cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) - cylDtEtaRho T ρ z) r
        (cylinderMeasure d T)
      ≤ C * eLpNorm (fun q : Euc d × ℝ ↦
          doublePeriodicMollify δ hδ (fun y ↦ a y * cylDtEtaRho T ρ z (y, q.2)) q.1 -
            a q.1 * cylDtEtaRho T ρ z q) r (cylinderMeasure d T) := heLp
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (hlim δ hδ hlt) bot_le
    _ = ε := ENNReal.mul_div_cancel hC0 hCtop

end SpatialDeltaConvergence

/-! ### 2. `C^1`/`C^2` Spatial Convolution Uniform Bounds -/

section EvolutionaryCancellations

lemma partialDeriv_convolution_left_periodic {d : ℕ} {K f : Euc d → ℝ}
    (hKc : ContDiff ℝ (1 : ℕ∞) K) (hKs : HasCompactSupport K)
    (hf : Integrable f (torusMeasure d)) (i : Fin d) (x : Euc d) :
    partialDeriv i (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)) x =
      (partialDeriv i K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)) x := by
  have hf_loc := locallyIntegrable_wrapUnit hf
  have hfd := hKs.hasFDerivAt_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
    hKc hf_loc x
  let ev : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  let Lpre : (Euc d →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] (Euc d →L[ℝ] ℝ)) :=
    ContinuousLinearMap.precompL (Euc d) (ContinuousLinearMap.lsmul ℝ ℝ)
  have hint_conv : Integrable (fun y : Euc d ↦
      Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))) volume := by
    have hKs' : HasCompactSupport (fderiv ℝ K) := hKs.fderiv ℝ
    obtain ⟨R', hR'⟩ := hKs'.isCompact.isBounded.subset_closedBall (0 : Euc d)
    let R : ℝ := max R' 0
    have hR : 0 ≤ R := le_max_right _ _
    have hRK : tsupport (fderiv ℝ K) ⊆ closedBall (0 : Euc d) R :=
      hR'.trans (closedBall_subset_closedBall (le_max_left _ _))
    obtain ⟨C', _hC0, hCK'⟩ := exists_bound_of_continuous_hasCompactSupport
      (hKc.continuous_fderiv (by simp)) hKs'
    obtain ⟨_, hN_bd⟩ := integral_closedBall_wrapUnit_sub_le R hR
    obtain ⟨hint_s, _⟩ := hN_bd f hf x
    let g := hf.aestronglyMeasurable.mk f
    have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hf_ae : (f ∘ wrapUnit) =ᵐ[volume] (g ∘ wrapUnit) :=
      ae_wrapUnit_of_ae_torusMeasure hf.aestronglyMeasurable.ae_eq_mk
    have h_ae_shift : (fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))) =ᵐ[volume]
        fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((g ∘ wrapUnit) (x - y)) := by
      have hsh := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf_ae
      filter_upwards [hsh] with y hy
      rw [hy]
    have hg_sm_shift : StronglyMeasurable
        (fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((g ∘ wrapUnit) (x - y))) := by
      have heq_sm : (fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((g ∘ wrapUnit) (x - y))) =
          fun y : Euc d ↦ ((g ∘ wrapUnit) (x - y)) • fderiv ℝ K y := by
        funext y; ext v
        simp [Lpre, mul_comm]
      rw [heq_sm]
      exact (hg_sm.comp_measurable
        (measurable_wrapUnit.comp (measurable_const.sub measurable_id))).smul
        (hKc.continuous_fderiv (by simp)).stronglyMeasurable
    have h_asm : AEStronglyMeasurable
        (fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))) volume :=
      hg_sm_shift.aestronglyMeasurable.congr h_ae_shift.symm
    have h_ind : (fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))) =
        (closedBall (0 : Euc d) R).indicator
          (fun y : Euc d ↦ Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))) := by
      funext y
      by_cases hy : y ∈ closedBall (0 : Euc d) R
      · simp [hy]
      · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)]
    rw [h_ind, integrable_indicator_iff measurableSet_closedBall]
    refine (hint_s.norm.const_mul (‖Lpre‖ * C')).mono' h_asm.restrict (ae_of_all _ fun y ↦ ?_)
    have h1 : ‖Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))‖ ≤
        ‖Lpre (fderiv ℝ K y)‖ * ‖(f ∘ wrapUnit) (x - y)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖Lpre (fderiv ℝ K y)‖ ≤ ‖Lpre‖ * ‖fderiv ℝ K y‖ :=
      ContinuousLinearMap.le_opNorm _ _
    calc ‖Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))‖
        ≤ (‖Lpre‖ * ‖fderiv ℝ K y‖) * ‖(f ∘ wrapUnit) (x - y)‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (‖Lpre‖ * C') * ‖f (wrapUnit (x - y))‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCK' y) (norm_nonneg _)) (norm_nonneg _)
  have hderiv : partialDeriv i (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)) x =
      ev (fderiv ℝ (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)) x) := rfl
  rw [hderiv, hfd.fderiv]
  change ev (∫ y : Euc d, Lpre (fderiv ℝ K y) ((f ∘ wrapUnit) (x - y))) =
    ∫ y : Euc d, ContinuousLinearMap.lsmul ℝ ℝ (partialDeriv i K y) ((f ∘ wrapUnit) (x - y))
  rw [← ev.integral_comp_comm hint_conv]
  rfl

lemma norm_spatialConv_periodic_le {d : ℕ} {K : Euc d → ℝ}
    (hKc : Continuous K) (hKs : HasCompactSupport K) :
    ∃ C ≥ 0, ∀ (f : Euc d → ℝ), Integrable f (torusMeasure d) → ∀ x : Euc d,
      |(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)) x| ≤
        C * ∫ z in unitCube d, |f z| := by
  obtain ⟨RK, hRK0, hRK⟩ := support_subset_closedBall_of_hasCompactSupport hKs
  obtain ⟨CK, hCK0, hCK⟩ : ∃ C ≥ 0, ∀ y : Euc d, |K y| ≤ C := by
    simpa [Real.norm_eq_abs] using exists_bound_of_continuous_hasCompactSupport hKc hKs
  obtain ⟨N, hN⟩ := integral_closedBall_wrapUnit_sub_le RK hRK0
  refine ⟨CK * N, mul_nonneg hCK0 (Nat.cast_nonneg _), fun f hf x ↦ ?_⟩
  obtain ⟨hint_s, hbd_s⟩ := hN f hf x
  let g := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : (f ∘ wrapUnit) =ᵐ[volume] (g ∘ wrapUnit) :=
    ae_wrapUnit_of_ae_torusMeasure hf.aestronglyMeasurable.ae_eq_mk
  have hf_sm : AEStronglyMeasurable (fun y : Euc d ↦ f (wrapUnit (x - y))) volume := by
    have hg_sh : StronglyMeasurable (fun y : Euc d ↦ g (wrapUnit (x - y))) :=
      hg_sm.comp_measurable (measurable_wrapUnit.comp (measurable_const.sub measurable_id))
    refine hg_sh.aestronglyMeasurable.congr ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf_ae]
      with y hy
    exact hy.symm
  have hF_asm : AEStronglyMeasurable (fun y : Euc d ↦ K y * f (wrapUnit (x - y))) volume :=
    hKc.aestronglyMeasurable.mul hf_sm
  have h_ind : (fun y : Euc d ↦ K y * f (wrapUnit (x - y))) =
      (closedBall (0 : Euc d) RK).indicator (fun y : Euc d ↦ K y * f (wrapUnit (x - y))) := by
    funext y; by_cases hy : y ∈ closedBall (0 : Euc d) RK
    · simp [hy]
    · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)]
  have hint_full : Integrable (fun y : Euc d ↦ K y * f (wrapUnit (x - y))) volume := by
    rw [h_ind, integrable_indicator_iff measurableSet_closedBall]
    refine (hint_s.norm.const_mul CK).mono' hF_asm.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hCK y) (abs_nonneg _)
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc |∫ y : Euc d, K y * (f ∘ wrapUnit) (x - y)|
      ≤ ∫ y : Euc d, |K y * f (wrapUnit (x - y))| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : Euc d ↦ K y * f (wrapUnit (x - y)))
    _ = ∫ y in closedBall (0 : Euc d) RK, |K y * f (wrapUnit (x - y))| := by
          rw [← integral_indicator measurableSet_closedBall]
          congr 1; funext y; by_cases hy : y ∈ closedBall (0 : Euc d) RK
          · simp [hy]
          · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hRK h)]
    _ ≤ ∫ y in closedBall (0 : Euc d) RK, CK * ‖f (wrapUnit (x - y))‖ := by
          refine setIntegral_mono_on (hint_full.norm.integrableOn.congr_fun
            (fun _ _ ↦ by simp [Real.norm_eq_abs]) measurableSet_closedBall)
            (hint_s.norm.const_mul CK) measurableSet_closedBall fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hCK y) (abs_nonneg _)
    _ = CK * ∫ y in closedBall (0 : Euc d) RK, |f (wrapUnit (x - y))| := by
          simp only [Real.norm_eq_abs]; exact integral_const_mul _ _
    _ ≤ CK * ((N : ℝ) * ∫ z in unitCube d, |f z|) := mul_le_mul_of_nonneg_left hbd_s hCK0
    _ = CK * N * ∫ z in unitCube d, |f z| := by ring

lemma hasCompactSupport_partialDeriv {d : ℕ} {K : Euc d → ℝ}
    (hKs : HasCompactSupport K) (i : Fin d) :
    HasCompactSupport (partialDeriv i K) :=
  (hKs.fderiv ℝ).comp_left (g := fun T : Euc d →L[ℝ] ℝ ↦ T (EuclideanSpace.single i (1 : ℝ))) rfl

lemma integral_abs_periodicMollify_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d)) :
    ∫ z in unitCube d, |periodicMollify δ hδ f z| ≤ ∫ z in unitCube d, |f z| := by
  have hm := memLp_one_iff_integrable.mpr hf
  have h1 := eLpNorm_periodicMollify_le le_rfl hδ hm
  have hm1 : Integrable (periodicMollify δ hδ f) (torusMeasure d) :=
    memLp_one_iff_integrable.mp (h1.trans_lt hm.eLpNorm_lt_top)
  have h_lhs : (eLpNorm (periodicMollify δ hδ f) 1 (torusMeasure d)).toReal =
      ∫ z in unitCube d, |periodicMollify δ hδ f z| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hm1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), torusMeasure_eq]
    simp [Real.norm_eq_abs]
  have h_rhs : (eLpNorm f 1 (torusMeasure d)).toReal = ∫ z in unitCube d, |f z| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), torusMeasure_eq]
    simp [Real.norm_eq_abs]
  rw [← h_lhs, ← h_rhs]
  exact ENNReal.toReal_mono hm.eLpNorm_lt_top.ne h1

lemma norm_grad_doublePeriodicMollify_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ (f : Euc d → ℝ), Integrable f (torusMeasure d) → ∀ x : Euc d,
      ‖gradient (doublePeriodicMollify δ hδ f) x‖ ≤ C * ∫ z in unitCube d, |f z| := by
  have hKc : ContDiff ℝ (1 : ℕ∞) (spatialMollKernel d δ hδ) :=
    (contDiff_spatialMollKernel hδ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hKs : HasCompactSupport (spatialMollKernel d δ hδ) :=
    hasCompactSupport_spatialMollKernel hδ
  have h_bound_i : ∀ i : Fin d, ∃ C ≥ 0, ∀ (f : Euc d → ℝ), Integrable f (torusMeasure d) →
      ∀ x : Euc d, |(partialDeriv i (spatialMollKernel d δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] (f ∘ wrapUnit)) x| ≤ C * ∫ z in unitCube d, |f z| := fun i ↦ by
    have hci : Continuous (partialDeriv i (spatialMollKernel d δ hδ)) :=
      ((hKc.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact norm_spatialConv_periodic_le hci (hasCompactSupport_partialDeriv hKs i)
  choose Ci hCi0 hCi using h_bound_i
  refine ⟨∑ i : Fin d, Ci i, Finset.sum_nonneg fun i _ ↦ hCi0 i, fun f hf x ↦ ?_⟩
  let g := periodicMollify δ hδ f
  have hg : Integrable g (torusMeasure d) :=
    memLp_one_iff_integrable.mp ((eLpNorm_periodicMollify_le le_rfl hδ
      (memLp_one_iff_integrable.mpr hf)).trans_lt
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top)
  have h_dec : gradient (doublePeriodicMollify δ hδ f) x = ∑ i : Fin d,
      ((gradient (doublePeriodicMollify δ hδ f) x) i) • EuclideanSpace.single i (1 : ℝ) :=
    euc_eq_sum_single _
  calc ‖gradient (doublePeriodicMollify δ hδ f) x‖
      ≤ ∑ i : Fin d, ‖((gradient (doublePeriodicMollify δ hδ f) x) i) •
          EuclideanSpace.single i (1 : ℝ)‖ := by
          conv_lhs => rw [h_dec]
          exact norm_sum_le Finset.univ _
    _ = ∑ i : Fin d, |partialDeriv i (doublePeriodicMollify δ hδ f) x| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ),
            norm_one, mul_one, gradient_apply_eq_partialDeriv]
    _ = ∑ i : Fin d, |(partialDeriv i (spatialMollKernel d δ hδ) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ wrapUnit)) x| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [doublePeriodicMollify_eq]
          change |partialDeriv i (periodicMollify δ hδ g) x| = _
          rw [periodicMollify_eq_convolution, partialDeriv_convolution_left_periodic hKc hKs hg i x]
    _ ≤ ∑ i : Fin d, Ci i * ∫ z in unitCube d, |g z| :=
          Finset.sum_le_sum fun i _ ↦ hCi i g hg x
    _ ≤ ∑ i : Fin d, Ci i * ∫ z in unitCube d, |f z| := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (integral_abs_periodicMollify_le hδ hf) (hCi0 i)
    _ = (∑ i : Fin d, Ci i) * ∫ z in unitCube d, |f z| := (Finset.sum_mul _ _ _).symm

lemma norm_laplacian_adaptedV_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ (f : Euc d → ℝ), Integrable f (torusMeasure d) → ∀ x : Euc d,
      |Δ (adaptedV δ hδ f) x| ≤ C * ∫ z in unitCube d, |f z| := by
  have hK_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialMollKernel d δ hδ) :=
    contDiff_spatialMollKernel hδ
  have hKc : ContDiff ℝ (1 : ℕ∞) (spatialMollKernel d δ hδ) :=
    hK_top.of_le (WithTop.coe_le_coe.mpr le_top)
  have hKs : HasCompactSupport (spatialMollKernel d δ hδ) :=
    hasCompactSupport_spatialMollKernel hδ
  have h_bound_i : ∀ i : Fin d, ∃ C ≥ 0, ∀ (f : Euc d → ℝ), Integrable f (torusMeasure d) →
      ∀ x : Euc d, |(partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)) x| ≤
          C * ∫ z in unitCube d, |f z| := fun i ↦ by
    have hfd_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (spatialMollKernel d δ hδ)) :=
      hK_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h_di_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (partialDeriv i (spatialMollKernel d δ hδ)) :=
      hfd_top.clm_apply contDiff_const
    have hci2 : Continuous (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ))) :=
      (h_di_top.continuous_fderiv (by simp)).clm_apply continuous_const
    exact norm_spatialConv_periodic_le hci2
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hKs i) i)
  choose Ci hCi0 hCi using h_bound_i
  refine ⟨∑ i : Fin d, Ci i, Finset.sum_nonneg fun i _ ↦ hCi0 i, fun f hf x ↦ ?_⟩
  let g := periodicMollify δ hδ f
  have hg : Integrable g (torusMeasure d) :=
    memLp_one_iff_integrable.mp ((eLpNorm_periodicMollify_le le_rfl hδ
      (memLp_one_iff_integrable.mpr hf)).trans_lt
      (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top)
  have had_cd := isPeriodicContDiff_adaptedV hδ hf
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (adaptedV δ hδ f)) x :=
    (had_cd.1.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiable
      (by simp) x
  calc |Δ (adaptedV δ hδ f) x|
      = |∑ i : Fin d, partialDeriv i (partialDeriv i (adaptedV δ hδ f)) x| := by
          rw [laplacian_eq_sum_partialDeriv hdiff2]
    _ ≤ ∑ i : Fin d, |partialDeriv i (partialDeriv i (adaptedV δ hδ f)) x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |(partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ wrapUnit)) x| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : partialDeriv i (adaptedV δ hδ f) =
              partialDeriv i (spatialMollKernel d δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (g ∘ wrapUnit) := by
            funext y
            rw [adaptedV_eq, doublePeriodicMollify_eq]
            change partialDeriv i (periodicMollify δ hδ g) y = _
            rw [periodicMollify_eq_convolution,
              partialDeriv_convolution_left_periodic hKc hKs hg i y]
          rw [h1]
          have hfd_i : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (spatialMollKernel d δ hδ)) :=
            hK_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          have h_di_1 : ContDiff ℝ (1 : ℕ∞) (partialDeriv i (spatialMollKernel d δ hδ)) :=
            (hfd_i.clm_apply contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)
          rw [partialDeriv_convolution_left_periodic h_di_1 (hasCompactSupport_partialDeriv hKs i)
            hg i x]
    _ ≤ ∑ i : Fin d, Ci i * ∫ z in unitCube d, |g z| :=
          Finset.sum_le_sum fun i _ ↦ hCi i g hg x
    _ ≤ ∑ i : Fin d, Ci i * ∫ z in unitCube d, |f z| := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (integral_abs_periodicMollify_le hδ hf) (hCi0 i)
    _ = (∑ i : Fin d, Ci i) * ∫ z in unitCube d, |f z| := (Finset.sum_mul _ _ _).symm

end EvolutionaryCancellations

end Papers.arxiv_2604_00681

