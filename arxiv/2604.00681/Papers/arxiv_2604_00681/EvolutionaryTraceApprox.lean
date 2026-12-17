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

public import Papers.arxiv_2604_00681.EvolutionaryStep1

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trace-Preserving Space-Time Approximation Helpers (`Theorem 1.10` Witness)

This module supplies the concrete 1D problem `witEvolProb`, the space-time duality between
`witTFwd` and `witTBwd` (`cylEtaRhoDelta` / `cylVRhoDelta` with `a ≡ 1`, `T = 1`), positivity
preservation (`witTFwd_add_one_ge`), and trace-preserving weak-derivative commutations for
the unconditional non-degenerate witness of Theorem 1.10 (`\label{Th:uniq-time}`) in:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

section EvolutionaryWitnessHelpers

/-- Concrete 1D quadratic-Hamiltonian evolutionary problem with `T = 1`, `a ≡ 1`, `m₀ ≡ 1`,
`u_T ≡ 0` used for the non-degenerate witness of Theorem 1.10. -/
@[expose] def witEvolProb : EvolutionaryProblem 1 where
  T := 1
  hT := zero_lt_one
  E := .pos
  a _ := 1
  H _ p m := ‖p‖ ^ 2 / 2 - m
  ha := ⟨contDiff_const, fun _ _ ↦ rfl⟩
  ha_pos _ := zero_lt_one
  hH_cd := by
    let pProj : Euc 1 × Euc 1 × ℝ →L[ℝ] Euc 1 :=
      (ContinuousLinearMap.fst ℝ (Euc 1) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × ℝ))
    let mProj : Euc 1 × Euc 1 × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Euc 1) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × ℝ))
    have hc : ContDiff ℝ 2 (fun z : Euc 1 × Euc 1 × ℝ ↦ ‖z.2.1‖ ^ 2 / 2 - z.2.2) := by
      have heq : (fun z : Euc 1 × Euc 1 × ℝ ↦ ‖z.2.1‖ ^ 2 / 2 - z.2.2) =
          fun z ↦ ⟪pProj z, pProj z⟫_ℝ / 2 - mProj z := by
        funext z; simp [pProj, mProj]
      rw [heq]
      exact (((pProj.contDiff).inner ℝ (pProj.contDiff)).div_const 2).sub mProj.contDiff
    exact hc.contDiffOn
  hH_per _ _ _ _ := rfl
  m₀ _ := 1
  hm₀ := ⟨contDiff_const, fun _ _ ↦ rfl⟩
  hm₀_pos _ := zero_lt_one
  hm₀_int := by
    rw [← torusMeasure_eq, integral_const, smul_eq_mul, mul_one, Measure.real,
      show torusMeasure 1 Set.univ = 1 by simp, ENNReal.toReal_one]
  uT _ := 0
  huT := ⟨contDiff_const, fun _ _ ↦ rfl⟩

lemma witEvol_gradP (x p : Euc 1) (m : ℝ) :
    witEvolProb.toStationary.gradP x p m = p := by
  change ∇ (fun q : Euc 1 ↦ ‖q‖ ^ 2 / 2 - m) p = p
  have h1 : HasFDerivAt (fun q : Euc 1 ↦ ⟪q, q⟫_ℝ)
      (2 • (InnerProductSpace.toDual ℝ (Euc 1) p : Euc 1 →L[ℝ] ℝ)) p :=
    ((hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)).congr_fderiv (by
      ext v; simp [two_smul, real_inner_comm])
  have hf : HasFDerivAt (fun q : Euc 1 ↦ ‖q‖ ^ 2 / 2 - m)
      (InnerProductSpace.toDual ℝ (Euc 1) p : Euc 1 →L[ℝ] ℝ) p := by
    have heq : (fun q : Euc 1 ↦ ‖q‖ ^ 2 / 2 - m) = fun q ↦ ⟪q, q⟫_ℝ * (1 / 2 : ℝ) - m := by
      funext q; rw [real_inner_self_eq_norm_sq]; ring
    rw [heq]
    exact ((h1.mul_const (1 / 2 : ℝ)).sub_const m).congr_fderiv (by ext v; simp)
  rw [hf.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

lemma witEvol_derivM (x p : Euc 1) (m : ℝ) :
    witEvolProb.toStationary.derivM x p m = -1 := by
  change deriv (fun s : ℝ ↦ ‖p‖ ^ 2 / 2 - s) m = -1
  exact ((hasDerivAt_id m).const_sub (‖p‖ ^ 2 / 2)).deriv

lemma witEvol_hessPP (x p : Euc 1) (m : ℝ) :
    witEvolProb.toStationary.hessPP x p m = ContinuousLinearMap.id ℝ (Euc 1) := by
  change fderiv ℝ (fun q ↦ witEvolProb.toStationary.gradP x q m) p =
    ContinuousLinearMap.id ℝ (Euc 1)
  simp_rw [witEvol_gradP]
  exact (hasFDerivAt_id p).fderiv

lemma witEvol_derivPM (x p : Euc 1) (m : ℝ) :
    witEvolProb.toStationary.derivPM x p m = 0 := by
  change deriv (fun s ↦ witEvolProb.toStationary.gradP x p s) m = 0
  simp_rw [witEvol_gradP]
  exact (hasDerivAt_const m p).deriv

lemma one_per2 : IsPeriodicContDiff 2 (fun _ : Euc 1 ↦ (1 : ℝ)) :=
  ⟨contDiff_const, fun _ _ ↦ rfl⟩

private lemma ae_cyl1_snd_mem_Ioo :
    ∀ᵐ q : Euc 1 × ℝ ∂cylinderMeasure 1 1, q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)

/-- Forward coefficient-adapted cylinder mollifier witness helper on `𝕋¹ × ℝ`. -/
@[expose] def witTFwd (ρ δ : ℝ) (hδ : 0 < δ) (f : Euc 1 × ℝ → ℝ) : Euc 1 × ℝ → ℝ :=
  cylEtaRhoDelta 1 (fun _ ↦ 1) ρ δ hδ f

/-- Backward time-space mollifier witness helper on `𝕋¹ × ℝ`. -/
@[expose] def witTBwd (ρ δ : ℝ) (hδ : 0 < δ) (f : Euc 1 × ℝ → ℝ) : Euc 1 × ℝ → ℝ :=
  cylVRhoDelta 1 ρ δ hδ f

private def witRev (f : Euc 1 × ℝ → ℝ) : Euc 1 × ℝ → ℝ :=
  fun q ↦ f (q.1, 1 - q.2)

private lemma measurePreserving_witRev :
    MeasurePreserving (fun q : Euc 1 × ℝ ↦ (q.1, 1 - q.2))
      (cylinderMeasure 1 1) (cylinderMeasure 1 1) := by
  have hsub : MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hm : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply hs, Measure.restrict_apply (hm hs),
      ← (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
        (hs.inter measurableSet_Ioo).nullMeasurableSet]
    congr 1; ext t; constructor
    · rintro ⟨ht1, ht2⟩; rcases ht2 with ⟨h2a, h2b⟩
      exact ⟨ht1, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨ht1, ht2⟩; rcases ht2 with ⟨h2a, h2b⟩
      exact ⟨ht1, ⟨by linarith, by linarith⟩⟩
  exact (MeasurePreserving.id _).prod hsub

private lemma integrable_witRev {f : Euc 1 × ℝ → ℝ} (hf : Integrable f (cylinderMeasure 1 1)) :
    Integrable (witRev f) (cylinderMeasure 1 1) :=
  (measurePreserving_witRev.integrable_comp_emb
    ((MeasurableEquiv.refl (Euc 1)).prodCongr (MeasurableEquiv.subLeft 1)).measurableEmbedding).mpr
    hf

private lemma fwdTimeMoll_zeroExtIoo_eq_bwdTimeMoll {ρ : ℝ} (g : ℝ → ℝ) (t : ℝ) :
    fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo 1 g)) t =
      bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 fun s ↦ g (1 - s))) (1 - t) := by
  have hstep : ∀ (h : ℝ → ℝ) (s : ℝ),
      fwdTimeMoll ρ h s = bwdTimeMoll ρ (fun r ↦ h (1 - r)) (1 - s) := fun h s ↦ by
    simp only [fwdTimeMoll_eq_convolution, bwdTimeMoll_eq_convolution, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [fwdTimeKernel_neg, show s - (-u) = 1 - ((1 - s) - u) by ring]
  rw [hstep]
  rw [show (fun r ↦ fwdTimeMoll ρ (zeroExtIoo 1 g) (1 - r)) =
      fun r ↦ bwdTimeMoll ρ (fun s ↦ zeroExtIoo 1 g (1 - s)) r from
    funext fun r ↦ by simpa [sub_sub_cancel] using hstep (zeroExtIoo 1 g) (1 - r)]
  have heq_in : (fun s ↦ zeroExtIoo 1 g (1 - s)) = zeroExtIoo 1 fun s ↦ g (1 - s) := by
    funext r
    by_cases hr : 1 - r ∈ Set.Ioo (0 : ℝ) 1
    · have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [zeroExtIoo_eq_self hr, zeroExtIoo_eq_self hr']
    · have hr' : r ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hr ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [zeroExtIoo_eq_zero hr, zeroExtIoo_eq_zero hr']
  rw [heq_in]

private lemma witTFwd_eq_witTBwd_rev {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {f : Euc 1 × ℝ → ℝ} (hf : Integrable f (cylinderMeasure 1 1)) (x : Euc 1) (t : ℝ) :
    witTFwd ρ δ hδ f (x, t) = witTBwd ρ δ hδ (witRev f) (x, 1 - t) := by
  have hL := mul_cylEtaRhoDelta_eq_iterTX (d := 1) (T := 1) one_per2 (fun _ ↦ zero_lt_one)
    hρ hδ hf x t
  have hR := cylVRhoDelta_eq_iterTX (d := 1) (T := 1) hρ hδ (integrable_witRev hf) x (1 - t)
  simp only [one_mul] at hL
  rw [witTFwd, hL, witTBwd, hR]
  simp only [adaptedV_eq]
  exact fwdTimeMoll_zeroExtIoo_eq_bwdTimeMoll
    (fun s ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, s)) x) t

lemma witTFwd_isCylinderContDiff_top {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {f : Euc 1 × ℝ → ℝ} (hf : Integrable f (cylinderMeasure 1 1)) :
    IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (witTFwd ρ δ hδ f) := by
  have hcd := isCylinderContDiff_cylVRhoDelta hρ hδ (integrable_witRev hf)
  have heq : witTFwd ρ δ hδ f = fun q : Euc 1 × ℝ ↦ witTBwd ρ δ hδ (witRev f) (q.1, 1 - q.2) :=
    funext fun q ↦ witTFwd_eq_witTBwd_rev hρ hδ hf q.1 q.2
  rw [heq]
  exact ⟨hcd.1.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)),
    fun x t k ↦ hcd.2 x (1 - t) k⟩

private lemma integrable_zeroExtIoo_prod_1 {f : Euc 1 × ℝ → ℝ}
    (hf : Integrable f (cylinderMeasure 1 1)) :
    Integrable (fun q : Euc 1 × ℝ ↦ zeroExtIoo 1 (fun r ↦ f (q.1, r)) q.2)
      ((torusMeasure 1).prod volume) := by
  have heq : (fun q : Euc 1 × ℝ ↦ zeroExtIoo 1 (fun r ↦ f (q.1, r)) q.2) =
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1).indicator f := by
    ext ⟨x, t⟩
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · simp [zeroExtIoo_eq_self ht, ht]
    · simp [zeroExtIoo_eq_zero ht, ht]
  rw [heq, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioo)]
  simpa only [IntegrableOn, ← cylinderMeasure_eq_prod_Ioo] using hf

private lemma integrable_periodicMollify_slice_t_all {δ : ℝ} (hδ : 0 < δ)
    {H : Euc 1 × ℝ → ℝ} (hH : Integrable H ((torusMeasure 1).prod volume)) (x : Euc 1) :
    Integrable (fun s : ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, s)) x) volume := by
  let K := spatialMollKernel 1 δ hδ
  have hKc : Continuous K := (contDiff_spatialMollKernel hδ).continuous
  have hKs : HasCompactSupport K := hasCompactSupport_spatialMollKernel hδ
  obtain ⟨C, _hC0, hC⟩ := norm_spatialConv_periodic_le hKc hKs
  let g := hH.aestronglyMeasurable.mk H
  have hg_sm : StronglyMeasurable g := hH.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq : H =ᵐ[(torusMeasure 1).prod volume] g := hH.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g ((torusMeasure 1).prod volume) := hH.congr hg_eq
  have hF_sm : StronglyMeasurable
      (fun q : ℝ × Euc 1 ↦ K q.2 * g (wrapUnit (x - q.2), q.1)) :=
    (hKc.comp continuous_snd).stronglyMeasurable.mul
      (hg_sm.comp_measurable
        ((measurable_wrapUnit.comp (measurable_const.sub measurable_snd)).prodMk measurable_fst))
  have hconv_sm : StronglyMeasurable
      (fun s : ℝ ↦ ∫ y : Euc 1, K y * g (wrapUnit (x - y), s)) := hF_sm.integral_prod_right'
  have hae_s : ∀ᵐ s ∂volume, (fun y ↦ H (y, s)) =ᵐ[torusMeasure 1] (fun y ↦ g (y, s)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg_eq)
  have hae_eq : (fun s : ℝ ↦ periodicMollify δ hδ (fun y ↦ H (y, s)) x) =ᵐ[volume]
      fun s ↦ ∫ y : Euc 1, K y * g (wrapUnit (x - y), s) := by
    filter_upwards [hae_s] with s hs
    simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (ae_wrapUnit_of_ae_torusMeasure hs)] with y hy
    dsimp only [Function.comp_apply] at hy ⊢; rw [hy]
  have hg_norm_int : Integrable (fun s : ℝ ↦ ∫ z in unitCube 1, |g (z, s)|) volume := by
    simpa [← torusMeasure_eq, Real.norm_eq_abs] using hg_int.norm.integral_prod_right
  refine (hg_norm_int.const_mul C).mono' (hconv_sm.aestronglyMeasurable.congr hae_eq.symm) ?_
  filter_upwards [hae_eq, hae_s, hH.prod_left_ae, hg_int.prod_left_ae]
    with s hs_eq hs_ae hs_Hi _hs_gi
  rw [Real.norm_eq_abs, periodicMollify_eq_convolution]
  calc |(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ((fun y ↦ H (y, s)) ∘ wrapUnit)) x|
      ≤ C * ∫ z in unitCube 1, |H (z, s)| := hC (fun y ↦ H (y, s)) hs_Hi x
    _ = C * ∫ z in unitCube 1, |g (z, s)| := by
        congr 1; simp only [← torusMeasure_eq]
        exact integral_congr_ae (hs_ae.mono fun z hz ↦ congrArg abs hz)

private lemma integrable_doublePeriodicMollify_slice_t_all {δ : ℝ} (hδ : 0 < δ)
    {H : Euc 1 × ℝ → ℝ} (hH : Integrable H ((torusMeasure 1).prod volume)) (x : Euc 1) :
    Integrable (fun s : ℝ ↦ doublePeriodicMollify δ hδ (fun y ↦ H (y, s)) x) volume := by
  have h1 := integrable_periodicMollify_prod hδ hH
  simpa only [doublePeriodicMollify_eq] using integrable_periodicMollify_slice_t_all hδ h1 x

private lemma const_le_periodicMollify {δ : ℝ} (hδ : 0 < δ) {c : ℝ} {g : Euc 1 → ℝ}
    (hg : Integrable g (torusMeasure 1)) (hge : ∀ᵐ y ∂torusMeasure 1, c ≤ g y) (x : Euc 1) :
    c ≤ periodicMollify δ hδ g x := by
  have hc_eq : periodicMollify δ hδ (fun _ : Euc 1 ↦ c) x = c := by
    simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, Function.comp_apply, integral_mul_const, integral_spatialMollKernel hδ, one_mul]
  have hsub := congrFun (periodicMollify_sub hδ hg (integrable_const c)) x
  dsimp only [Pi.sub_apply] at hsub
  rw [hc_eq] at hsub
  have hdiff : periodicMollify δ hδ g x - c = periodicMollify δ hδ (fun y ↦ g y - c) x :=
    hsub.symm
  suffices h : 0 ≤ periodicMollify δ hδ (fun y ↦ g y - c) x by linarith
  simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  refine integral_nonneg_of_ae ?_
  have hae : (fun y : Euc 1 ↦ max (0 : ℝ) (g y - c)) =ᵐ[torusMeasure 1] fun y ↦ g y - c :=
    hge.mono fun y hy ↦ max_eq_right (sub_nonneg.mpr hy)
  have hw := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
    (ae_wrapUnit_of_ae_torusMeasure hae)
  filter_upwards [hw] with u hu
  have hnn : 0 ≤ ((fun y ↦ g y - c) ∘ wrapUnit) (x - u) := by
    dsimp only [Function.comp_apply] at hu ⊢
    rw [← hu]
    exact le_max_left _ _
  exact mul_nonneg (spatialMollKernel_nonneg hδ u) hnn

private lemma const_le_fwdTimeMoll {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ} {G : ℝ → ℝ}
    (hG : Integrable G volume) (hge : ∀ᵐ s ∂volume, c ≤ G s) (t : ℝ) :
    c ≤ fwdTimeMoll ρ G t := by
  have hK := integrable_fwdTimeKernel hρ
  obtain ⟨CK, _hCK0, hCK⟩ : ∃ CK ≥ 0, ∀ u : ℝ, |fwdTimeKernel ρ u| ≤ CK := by
    obtain ⟨CK, hCK⟩ := (contDiff_fwdTimeKernel ρ).continuous.bounded_above_of_compact_support
      (hasCompactSupport_fwdTimeKernel hρ)
    exact ⟨CK, (norm_nonneg _).trans (hCK 0), fun u ↦ by simpa [Real.norm_eq_abs] using hCK u⟩
  have hconv_int : Integrable (fun u : ℝ ↦ fwdTimeKernel ρ u * G (t - u)) volume := by
    have hGs : Integrable (fun u : ℝ ↦ G (t - u)) volume :=
      ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
        (measurableEmbedding_subLeft t)).mpr hG
    refine (hGs.norm.const_mul CK).mono'
      ((contDiff_fwdTimeKernel ρ).continuous.aestronglyMeasurable.mul hGs.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hCK u) (abs_nonneg _)
  have hc_int : Integrable (fun u : ℝ ↦ fwdTimeKernel ρ u * c) volume := hK.mul_const c
  have hle : ∫ u, fwdTimeKernel ρ u * c ∂volume ≤ ∫ u, fwdTimeKernel ρ u * G (t - u) ∂volume := by
    refine integral_mono_ae hc_int hconv_int ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hge]
      with u hu
    exact mul_le_mul_of_nonneg_left hu (fwdTimeKernel_nonneg hρ u)
  rw [integral_mul_const, integral_fwdTimeKernel hρ, one_mul] at hle
  simpa only [fwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul] using hle

lemma witTFwd_add_one_ge {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {c₁ : ℝ}
    (hc₁ : c₁ ≤ 1) {f : Euc 1 × ℝ → ℝ} (hf : Integrable f (cylinderMeasure 1 1))
    (hge : ∀ᵐ q ∂cylinderMeasure 1 1, c₁ - 1 ≤ f q) (q : Euc 1 × ℝ) :
    c₁ ≤ 1 + witTFwd ρ δ hδ f q := by
  rcases q with ⟨x, t⟩
  have heq := mul_cylEtaRhoDelta_eq_iterTX (d := 1) (T := 1) one_per2 (fun _ ↦ zero_lt_one)
    hρ hδ hf x t
  simp only [one_mul] at heq
  rw [witTFwd, heq]
  let H₀ : Euc 1 × ℝ → ℝ := fun p ↦ zeroExtIoo 1 (fun s ↦ f (p.1, s)) p.2
  have hH₀ : Integrable H₀ ((torusMeasure 1).prod volume) := integrable_zeroExtIoo_prod_1 hf
  let G : ℝ → ℝ := zeroExtIoo 1 (fun s ↦ doublePeriodicMollify δ hδ (fun y ↦ f (y, s)) x)
  have hG_eq : G = fun s ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, s)) x := by
    funext s
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · simp [G, H₀, zeroExtIoo_eq_self hs]
    · simp [G, H₀, zeroExtIoo_eq_zero hs, doublePeriodicMollify_eq, periodicMollify_eq_convolution,
        convolution_def]
  have hG_int : Integrable G volume := by
    rw [hG_eq]; exact integrable_doublePeriodicMollify_slice_t_all hδ hH₀ x
  have hG_ge : ∀ᵐ s ∂volume, c₁ - 1 ≤ G s := by
    have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        (∀ᵐ y ∂torusMeasure 1, c₁ - 1 ≤ f (y, s)) ∧
          Integrable (fun y ↦ f (y, s)) (torusMeasure 1) := by
      have hs1 := Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hge)
      exact hs1.and hf.prod_left_ae
    have hres : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), c₁ - 1 ≤ G s := by
      filter_upwards [hae_s, ae_restrict_mem measurableSet_Ioo] with s ⟨hs_ge, hs_int⟩ hs_mem
      rw [show G s = doublePeriodicMollify δ hδ (fun y ↦ f (y, s)) x from zeroExtIoo_eq_self hs_mem,
        doublePeriodicMollify_eq]
      refine const_le_periodicMollify hδ
        ((memLp_periodicMollify le_rfl hδ (memLp_one_iff_integrable.mpr hs_int)).integrable
          le_rfl)
        (ae_of_all _ fun y ↦ const_le_periodicMollify hδ hs_int hs_ge y) x
    have hIoo_ae := (ae_restrict_iff' measurableSet_Ioo).mp hres
    filter_upwards [hIoo_ae] with s hs
    by_cases hsm : s ∈ Set.Ioo (0 : ℝ) 1
    · exact hs hsm
    · rw [show G s = 0 from zeroExtIoo_eq_zero hsm]; linarith
  have hG1 : ∀ s : ℝ, c₁ - 1 ≤ fwdTimeMoll ρ G s := const_le_fwdTimeMoll hρ hG_int hG_ge
  have hG1_int : Integrable (fwdTimeMoll ρ G) volume :=
    memLp_one_iff_integrable.mp ((eLpNorm_fwdTimeMoll_le le_rfl hρ
      hG_int.aestronglyMeasurable).trans_lt (memLp_one_iff_integrable.mpr hG_int).eLpNorm_lt_top)
  linarith [const_le_fwdTimeMoll hρ hG1_int (ae_of_all _ hG1) t]

private lemma periodicMollify_abs_le_const {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (_hM : 0 ≤ M)
    {g : Euc 1 → ℝ} (hg : Integrable g (torusMeasure 1)) (hbd : ∀ x : Euc 1, |g x| ≤ M)
    (x : Euc 1) :
    |periodicMollify δ hδ g x| ≤ M := by
  have h1 := const_le_periodicMollify hδ hg (ae_of_all _ fun y ↦ neg_le_of_abs_le (hbd y)) x
  have h2 := const_le_periodicMollify hδ hg.neg (ae_of_all _ fun y ↦ by
    change -M ≤ -g y; linarith [abs_le.mp (hbd y)]) x
  have hneg : periodicMollify δ hδ (-g) x = -periodicMollify δ hδ g x := by
    simp only [periodicMollify_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, Function.comp_def, Pi.neg_apply, mul_neg, integral_neg]
  rw [hneg] at h2
  exact abs_le.mpr ⟨h1, by linarith⟩

private lemma wit_spatial_symm_cyl {δ : ℝ} (hδ : 0 < δ) {A B : Euc 1 × ℝ → ℝ}
    (hA : Integrable A (cylinderMeasure 1 1)) (hB : Integrable B (cylinderMeasure 1 1))
    (h1 : Integrable (fun q ↦ doublePeriodicMollify δ hδ (fun y ↦ A (y, q.2)) q.1 * B q)
      (cylinderMeasure 1 1))
    (h2 : Integrable (fun q ↦ A q * doublePeriodicMollify δ hδ (fun y ↦ B (y, q.2)) q.1)
      (cylinderMeasure 1 1)) :
    ∫ q in cylinderSet 1 1, doublePeriodicMollify δ hδ (fun y ↦ A (y, q.2)) q.1 * B q =
      ∫ q in cylinderSet 1 1, A q * doublePeriodicMollify δ hδ (fun y ↦ B (y, q.2)) q.1 := by
  rw [integral_cylinderSet_eq h1, integral_cylinderSet_eq h2]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hs := hA.prod_left_ae.and hB.prod_left_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hs] with t ht_imp hmem
  obtain ⟨htA, htB⟩ := ht_imp hmem
  have hm1 :=
    (memLp_periodicMollify le_rfl hδ (memLp_one_iff_integrable.mpr htA)).integrable le_rfl
  have hm2 :=
    (memLp_periodicMollify le_rfl hδ (memLp_one_iff_integrable.mpr htB)).integrable le_rfl
  simp only [doublePeriodicMollify_eq]
  have hL := integral_mul_periodicMollify_eq hδ hm1 htB
  have hR := integral_mul_periodicMollify_eq hδ hm2 htA
  calc ∫ x in unitCube 1,
      periodicMollify δ hδ (periodicMollify δ hδ fun y ↦ A (y, t)) x * B (x, t)
      = ∫ x in unitCube 1,
          B (x, t) * periodicMollify δ hδ (periodicMollify δ hδ fun y ↦ A (y, t)) x :=
        setIntegral_congr_fun (measurableSet_unitCube 1) fun x _ ↦ mul_comm _ _
    _ = ∫ x in unitCube 1, periodicMollify δ hδ (fun y ↦ B (y, t)) x *
          periodicMollify δ hδ (fun y ↦ A (y, t)) x := hL
    _ = ∫ x in unitCube 1, periodicMollify δ hδ (fun y ↦ A (y, t)) x *
          periodicMollify δ hδ (fun y ↦ B (y, t)) x :=
        setIntegral_congr_fun (measurableSet_unitCube 1) fun x _ ↦ mul_comm _ _
    _ = ∫ x in unitCube 1,
          A (x, t) * periodicMollify δ hδ (periodicMollify δ hδ fun y ↦ B (y, t)) x := hR.symm

private lemma integral_mul_witTFwd_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {f g : Euc 1 × ℝ → ℝ} (hf : Integrable f (cylinderMeasure 1 1))
    (hg : IsCylinderContDiff 1 0 g) :
    ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ f q * g q =
      ∫ q in cylinderSet 1 1, f q * witTBwd ρ δ hδ g q := by
  obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded_on_Icc
  have hg_int : Integrable g (cylinderMeasure 1 1) := hg.integrable
  have hf_cd : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (witTFwd ρ δ hδ f) :=
    witTFwd_isCylinderContDiff_top hρ hδ hf
  have hg_cd : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (witTBwd ρ δ hδ g) :=
    isCylinderContDiff_cylVRhoDelta hρ hδ hg_int
  have hRHS_int : Integrable (fun q ↦ f q * witTBwd ρ δ hδ g q) (cylinderMeasure 1 1) :=
    (integrable_smul_cylinderContDiff hf (hg_cd.of_le bot_le)).congr
      (ae_of_all _ fun q ↦ by simp only [smul_eq_mul, mul_comm])
  have heta_lp : Integrable (cylEtaRho 1 ρ f) (cylinderMeasure 1 1) :=
    (memLp_cylEtaRho hρ le_rfl ENNReal.one_ne_top hf.aestronglyMeasurable
      (memLp_one_iff_integrable.mpr hf)).1.integrable le_rfl
  let Gd : Euc 1 × ℝ → ℝ := fun q ↦ doublePeriodicMollify δ hδ (fun y ↦ g (y, q.2)) q.1
  have hGd_int : Integrable Gd (cylinderMeasure 1 1) :=
    (memLp_cylDoublePeriodicMollify hδ le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hg_int)).1.integrable le_rfl
  have hGd_bd : ∀ᵐ q ∂cylinderMeasure 1 1, |Gd q| ≤ Mg := by
    filter_upwards [ae_cyl1_snd_mem_Ioo] with q hq
    have hgt : IsPeriodicContDiff 0 (fun y ↦ g (y, q.2)) :=
      ⟨hg.1.comp (contDiff_id.prodMk contDiff_const), fun x k ↦ hg.2 x q.2 k⟩
    have hm1 := periodicMollify_abs_le_const hδ hMg0 hgt.integrable
      (fun x ↦ by simpa [Real.norm_eq_abs] using hMg x q.2 ⟨hq.1.le, hq.2.le⟩)
    have hpm1 : Integrable (periodicMollify δ hδ (fun y ↦ g (y, q.2))) (torusMeasure 1) :=
      (isPeriodicContDiff_periodicMollify hδ hgt.integrable).of_le bot_le |>.integrable
    simpa only [Gd, doublePeriodicMollify_eq] using
      periodicMollify_abs_le_const hδ hMg0 hpm1 hm1 q.1
  have hmid_int : Integrable (fun q ↦ cylEtaRho 1 ρ f q * Gd q) (cylinderMeasure 1 1) := by
    refine (heta_lp.norm.const_mul Mg).mono' (heta_lp.aestronglyMeasurable.mul
      hGd_int.aestronglyMeasurable) ?_
    filter_upwards [hGd_bd] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mg]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h1 : ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ f q * g q =
      ∫ q in cylinderSet 1 1, cylEtaRho 1 ρ f q * Gd q := by
    have heq : witTFwd ρ δ hδ f = fun q ↦ doublePeriodicMollify δ hδ
        (fun y ↦ cylEtaRho 1 ρ f (y, q.2)) q.1 := by
      funext q; simp [witTFwd, cylEtaRhoDelta, adaptedEta_eq]
    have hLHS_int : Integrable (fun q ↦ witTFwd ρ δ hδ f q * g q) (cylinderMeasure 1 1) :=
      ((hf_cd.of_le bot_le).mul hg).integrable
    rw [heq]
    exact wit_spatial_symm_cyl hδ heta_lp hg_int
      (hLHS_int.congr (ae_of_all _ fun q ↦ by dsimp only; rw [congrFun heq q])) hmid_int
  have h2 : ∫ q in cylinderSet 1 1, cylEtaRho 1 ρ f q * Gd q =
      ∫ q in cylinderSet 1 1, f q * witTBwd ρ δ hδ g q := by
    rw [integral_cylinderSet_eq_space_time hmid_int, integral_cylinderSet_eq_space_time hRHS_int]
    refine setIntegral_congr_ae (measurableSet_unitCube 1) ?_
    have hx := hf.prod_right_ae.and hGd_int.prod_right_ae
    filter_upwards [(ae_restrict_iff' (measurableSet_unitCube 1)).mp hx] with x hx_imp hmem
    obtain ⟨hfx, hGx⟩ := hx_imp hmem
    have hfx0 : Integrable (zeroExtIoo 1 (fun s ↦ f (x, s))) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hfx).congr (ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · simp [zeroExtIoo_eq_self hs, hs]
        · simp [zeroExtIoo_eq_zero hs, hs])
    have hGx0 : Integrable (zeroExtIoo 1 (fun s ↦ Gd (x, s))) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hGx).congr (ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · simp [zeroExtIoo_eq_self hs, hs]
        · simp [zeroExtIoo_eq_zero hs, hs])
    have hf1_int : Integrable (fwdTimeMoll ρ (zeroExtIoo 1 (fun s ↦ f (x, s)))) volume :=
      memLp_one_iff_integrable.mp ((eLpNorm_fwdTimeMoll_le le_rfl hρ
        hfx0.aestronglyMeasurable).trans_lt (memLp_one_iff_integrable.mpr hfx0).eLpNorm_lt_top)
    have hG1_int : Integrable (bwdTimeMoll ρ (zeroExtIoo 1 (fun s ↦ Gd (x, s)))) volume :=
      memLp_one_iff_integrable.mp ((eLpNorm_bwdTimeMoll_le le_rfl hρ
        hGx0.aestronglyMeasurable).trans_lt (memLp_one_iff_integrable.mpr hGx0).eLpNorm_lt_top)
    have htb : ∀ t, witTBwd ρ δ hδ g (x, t) =
        bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 (fun s ↦ Gd (x, s)))) t := fun t ↦ by
      simpa only [witTBwd, Gd, adaptedV_eq] using cylVRhoDelta_eq_iterTX hρ hδ hg_int x t
    simp_rw [htb]
    have hL_ind : ∫ t in Set.Ioo (0 : ℝ) 1, cylEtaRho 1 ρ f (x, t) * Gd (x, t) =
        ∫ t, cylEtaRho 1 ρ f (x, t) * zeroExtIoo 1 (fun s ↦ Gd (x, s)) t ∂volume := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [zeroExtIoo_eq_self ht, ht]
      · simp [zeroExtIoo_eq_zero ht, ht]
    have hR_ind : ∫ t in Set.Ioo (0 : ℝ) 1, f (x, t) *
          bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 (fun s ↦ Gd (x, s)))) t =
        ∫ t, zeroExtIoo 1 (fun s ↦ f (x, s)) t *
          bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 (fun s ↦ Gd (x, s)))) t ∂volume := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [zeroExtIoo_eq_self ht, ht]
      · simp [zeroExtIoo_eq_zero ht, ht]
    rw [hL_ind, hR_ind]
    change ∫ t, fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo 1 (fun s ↦ f (x, s)))) t *
        zeroExtIoo 1 (fun s ↦ Gd (x, s)) t ∂volume = _
    rw [← integral_mul_bwdTimeMoll_eq hρ hf1_int hGx0,
      ← integral_mul_bwdTimeMoll_eq hρ hfx0 hG1_int]
  exact h1.trans h2

private lemma hasDerivAt_zeroExtIoo_of_compactTest {φ : Euc 1 × ℝ → ℝ}
    (hφ : IsCylinderCompactTest 1 φ) (x : Euc 1) (s : ℝ) :
    HasDerivAt (zeroExtIoo 1 fun r ↦ φ (x, r))
      (zeroExtIoo 1 (fun r ↦ cylTimeDeriv φ (x, r)) s) s := by
  obtain ⟨hφ_cd, ε, hε, hsupp⟩ := hφ
  have hd_phi : ∀ r : ℝ, HasDerivAt (fun t ↦ φ (x, t)) (cylTimeDeriv φ (x, r)) r := fun r ↦
    ((hφ_cd.1.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) r).hasDerivAt
  by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
  · have hev : zeroExtIoo 1 (fun r ↦ φ (x, r)) =ᶠ[𝓝 s] fun r ↦ φ (x, r) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ zeroExtIoo_eq_self hr
    rw [zeroExtIoo_eq_self hs]
    exact (hd_phi s).congr_of_eventuallyEq hev
  · rw [zeroExtIoo_eq_zero hs]
    have hε0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    have h_or : s ≤ 0 ∨ 1 ≤ s :=
      (not_and_or.mp (by simpa [Set.mem_Ioo] using hs)).imp not_lt.mp not_lt.mp
    rcases h_or with hs0 | hs1
    · have hev : zeroExtIoo 1 (fun r ↦ φ (x, r)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds (lt_of_le_of_lt hs0 hε0)) fun r hr ↦ by
          by_cases hr0 : 0 < r
          · rw [zeroExtIoo_eq_self ⟨hr0, lt_trans hr (by linarith [min_le_right ε (1 / 2)])⟩]
            exact hsupp x r (Or.inl (le_trans hr.le (min_le_left _ _)))
          · exact zeroExtIoo_eq_zero fun h ↦ hr0 h.1
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : zeroExtIoo 1 (fun r ↦ φ (x, r)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds (show 1 - min ε (1 / 2) < s by linarith))
          fun r hr ↦ by
            have hr' : 1 - min ε (1 / 2) < r := hr
            by_cases hr1 : r < 1
            · have hr0 : 0 < r := by linarith [hr', min_le_right ε (1 / 2)]
              rw [zeroExtIoo_eq_self ⟨hr0, hr1⟩]
              exact hsupp x r (Or.inr (by linarith [hr', min_le_left ε (1 / 2)]))
            · exact zeroExtIoo_eq_zero fun h ↦ hr1 h.2
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma deriv_bwdTimeMoll_of_global {ρ : ℝ} (hρ : 0 < ρ) {F F' : ℝ → ℝ} {M : ℝ}
    (hF_diff : ∀ r : ℝ, HasDerivAt F (F' r) r) (hF_int : Integrable F volume)
    (hF'_cont : Continuous F') (hF'_bd : ∀ r : ℝ, |F' r| ≤ M) (t : ℝ) :
    deriv (bwdTimeMoll ρ F) t = bwdTimeMoll ρ F' t := by
  let L := bwdTimeKernel ρ
  have hL_nn : ∀ u, 0 ≤ L u := bwdTimeKernel_nonneg hρ
  have hL_int : Integrable L volume := integrable_bwdTimeKernel hρ
  have hL_cd : Continuous L := (contDiff_bwdTimeKernel ρ).continuous
  obtain ⟨CL, hCL⟩ := hL_cd.bounded_above_of_compact_support
    (hasCompactSupport_bwdTimeKernel hρ)
  let G : ℝ → ℝ → ℝ := fun s u ↦ L u * F (s - u)
  let G' : ℝ → ℝ → ℝ := fun s u ↦ L u * F' (s - u)
  have hG_asm : ∀ s, AEStronglyMeasurable (G s) volume := fun s ↦ by
    have hFc : Continuous F := continuous_iff_continuousAt.mpr fun r ↦ (hF_diff r).continuousAt
    exact (hL_cd.mul (hFc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hG_int : Integrable (G t) volume := by
    have hFs : Integrable (fun u ↦ F (t - u)) volume :=
      ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
        (measurableEmbedding_subLeft t)).mpr hF_int
    refine (hFs.norm.const_mul CL).mono' (hG_asm t) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCL u) (abs_nonneg _)
  have hG'_asm : AEStronglyMeasurable (G' t) volume :=
    (hL_cd.mul (hF'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbd : ∀ᵐ u ∂volume, ∀ s ∈ (Set.univ : Set ℝ), ‖G' s u‖ ≤ M * L u :=
    ae_of_all _ fun u s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_nn u), mul_comm]
      exact mul_le_mul_of_nonneg_right (hF'_bd _) (hL_nn u)
  have hderiv : ∀ᵐ u ∂volume, ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (fun s ↦ G s u) (G' s u) s :=
    ae_of_all _ fun u s _ ↦ by
      have hs : HasDerivAt (fun r ↦ F (r - u)) (F' (s - u)) s := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (hF_diff (s - u)).comp s ((hasDerivAt_id s).sub_const u)
      simpa only [G, G'] using hs.const_mul (L u)
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (s := Set.univ) Filter.univ_mem (Eventually.of_forall hG_asm) hG_int hG'_asm hbd
    (hL_int.const_mul M) hderiv).2
  have hfun : (fun s ↦ ∫ u, G s u ∂volume) = bwdTimeMoll ρ F := funext fun s ↦ by
    simp only [bwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, G, L]
  have hval : ∫ u, G' t u ∂volume = bwdTimeMoll ρ F' t := by
    simp only [bwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, G', L]
  rw [← hfun, ← hval]
  exact hhas.deriv

private lemma witTBwd_cylTimeDeriv_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {φ : Euc 1 × ℝ → ℝ} (hφ : IsCylinderCompactTest 1 φ) :
    cylTimeDeriv (witTBwd ρ δ hδ φ) = witTBwd ρ δ hδ (cylTimeDeriv φ) := by
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := (hφ.1.of_le bot_le).integrable
  have hφt_cd : IsCylinderCompactTest 1 (cylTimeDeriv φ) := by
    obtain ⟨hφ_cd, ε, hε, hsupp⟩ := hφ
    refine ⟨hφ_cd.timeDeriv_of_top, ε / 2, half_pos hε, fun x t ht ↦ ?_⟩
    have hnb : (fun s ↦ φ (x, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      rcases ht with ht0 | ht1
      · exact Filter.eventually_of_mem (Iio_mem_nhds (by linarith)) fun s hs ↦
          hsupp x s (Or.inl hs.le)
      · exact Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun s hs ↦
          hsupp x s (Or.inr hs.le)
    rw [cylTimeDeriv, hnb.deriv_eq, deriv_const]
  have hφt_int : Integrable (cylTimeDeriv φ) (cylinderMeasure 1 1) :=
    (hφt_cd.1.of_le bot_le).integrable
  obtain ⟨Mt, hMt0, hMt⟩ := (hφt_cd.1.of_le bot_le).bounded_on_Icc
  funext ⟨x, t⟩
  rw [witTBwd, cylTimeDeriv_cylVRhoDelta_eq_adaptedV hρ hδ hφ_int x t,
    witTBwd, cylVRhoDelta, adaptedV_eq]
  congr 1; funext y
  let F : ℝ → ℝ := zeroExtIoo 1 (fun r ↦ φ (y, r))
  let F' : ℝ → ℝ := zeroExtIoo 1 (fun r ↦ cylTimeDeriv φ (y, r))
  have hF_diff : ∀ r : ℝ, HasDerivAt F (F' r) r := hasDerivAt_zeroExtIoo_of_compactTest hφ y
  have hF'_diff : ∀ r : ℝ, HasDerivAt F' (zeroExtIoo 1 (fun s ↦ cylTimeDeriv (cylTimeDeriv φ)
      (y, s)) r) r := hasDerivAt_zeroExtIoo_of_compactTest hφt_cd y
  have hF'_cont : Continuous F' := continuous_iff_continuousAt.mpr fun r ↦ (hF'_diff r).continuousAt
  have hF_int : Integrable F volume := by
    obtain ⟨M₀, hM0, hbd0⟩ := (hφ.1.of_le bot_le).bounded_on_Icc
    have heq : F = (Set.Ioo (0 : ℝ) 1).indicator F := by
      ext r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem hr]
      · dsimp only [F]; simp [zeroExtIoo_eq_zero hr, hr]
    rw [heq, integrable_indicator_iff measurableSet_Ioo]
    exact IntegrableOn.of_bound measure_Ioo_lt_top
      (continuous_iff_continuousAt.mpr fun r ↦ (hF_diff r).continuousAt).aestronglyMeasurable
      M₀ (ae_of_all _ fun r ↦ by
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
        · dsimp only [F]; rw [zeroExtIoo_eq_self hr]; exact hbd0 y r ⟨hr.1.le, hr.2.le⟩
        · dsimp only [F]; rw [zeroExtIoo_eq_zero hr, norm_zero]; exact hM0)
  have hF'_int : Integrable F' volume := by
    have heq : F' = (Set.Ioo (0 : ℝ) 1).indicator F' := by
      ext r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem hr]
      · dsimp only [F']; simp [zeroExtIoo_eq_zero hr, hr]
    rw [heq, integrable_indicator_iff measurableSet_Ioo]
    exact IntegrableOn.of_bound measure_Ioo_lt_top hF'_cont.aestronglyMeasurable
      Mt (ae_of_all _ fun r ↦ by
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
        · dsimp only [F']; rw [zeroExtIoo_eq_self hr]; exact hMt y r ⟨hr.1.le, hr.2.le⟩
        · dsimp only [F']; rw [zeroExtIoo_eq_zero hr, norm_zero]; exact hMt0)
  have hF'_bd : ∀ r : ℝ, |F' r| ≤ Mt := fun r ↦ by
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
    · dsimp only [F']; rw [zeroExtIoo_eq_self hr]
      simpa [Real.norm_eq_abs] using hMt y r ⟨hr.1.le, hr.2.le⟩
    · dsimp only [F']; rw [zeroExtIoo_eq_zero hr, abs_zero]; exact hMt0
  have h1_int : Integrable (bwdTimeMoll ρ F) volume :=
    memLp_one_iff_integrable.mp ((eLpNorm_bwdTimeMoll_le le_rfl hρ
      hF_int.aestronglyMeasurable).trans_lt (memLp_one_iff_integrable.mpr hF_int).eLpNorm_lt_top)
  have h1_eq : deriv (bwdTimeMoll ρ F) = bwdTimeMoll ρ F' :=
    funext (deriv_bwdTimeMoll_of_global hρ hF_diff hF_int hF'_cont hF'_bd)
  have h1_diff : ∀ r : ℝ, HasDerivAt (bwdTimeMoll ρ F) (bwdTimeMoll ρ F' r) r := fun r ↦ by
    rw [← h1_eq]
    exact ((contDiff_bwdTimeMoll hρ hF_int.locallyIntegrable).differentiable
      (by simp) r).hasDerivAt
  have h1d_cont : Continuous (bwdTimeMoll ρ F') :=
    (contDiff_bwdTimeMoll hρ hF'_int.locallyIntegrable).continuous
  obtain ⟨CK, hCK⟩ := (contDiff_bwdTimeKernel ρ).continuous.bounded_above_of_compact_support
    (hasCompactSupport_bwdTimeKernel hρ)
  have h1d_bd : ∀ r : ℝ, |bwdTimeMoll ρ F' r| ≤ Mt * ∫ u, bwdTimeKernel ρ u ∂volume := fun r ↦ by
    simp only [bwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    have hint : Integrable (fun u ↦ bwdTimeKernel ρ u * F' (r - u)) volume := by
      refine ((integrable_bwdTimeKernel hρ).const_mul Mt).mono'
        (((contDiff_bwdTimeKernel ρ).continuous.mul
          (hF'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bwdTimeKernel_nonneg hρ u), mul_comm]
      exact mul_le_mul_of_nonneg_right (hF'_bd _) (bwdTimeKernel_nonneg hρ u)
    calc |∫ u, bwdTimeKernel ρ u * F' (r - u) ∂volume|
        ≤ ∫ u, ‖bwdTimeKernel ρ u * F' (r - u)‖ ∂volume :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ u, Mt * bwdTimeKernel ρ u ∂volume := by
          refine integral_mono hint.norm ((integrable_bwdTimeKernel hρ).const_mul Mt) fun u ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bwdTimeKernel_nonneg hρ u), mul_comm]
          exact mul_le_mul_of_nonneg_right (hF'_bd _) (bwdTimeKernel_nonneg hρ u)
      _ = Mt * ∫ u, bwdTimeKernel ρ u ∂volume := integral_const_mul _ _
  have h2 := deriv_bwdTimeMoll_of_global hρ h1_diff h1_int h1d_cont h1d_bd t
  change deriv (bwdTimeMoll ρ (bwdTimeMoll ρ F)) t =
    cylVRho 1 ρ (cylTimeDeriv φ) (y, t)
  exact h2

private lemma witTFwd_cylTimeDeriv_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {φ : Euc 1 × ℝ → ℝ} (hφ : IsCylinderCompactTest 1 φ) :
    cylTimeDeriv (witTFwd ρ δ hδ φ) = witTFwd ρ δ hδ (cylTimeDeriv φ) := by
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := (hφ.1.of_le bot_le).integrable
  have hφ_cd := hφ.1
  have hrev_cpt : IsCylinderCompactTest 1 (witRev φ) := by
    obtain ⟨hcd, ε, hε, hsupp⟩ := hφ
    refine ⟨⟨hcd.1.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)),
      fun x t k ↦ hcd.2 x (1 - t) k⟩, ε, hε, fun x t ht ↦ ?_⟩
    apply hsupp x (1 - t)
    rcases ht with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hrev_t : cylTimeDeriv (witRev φ) = fun q ↦ -witRev (cylTimeDeriv φ) q := by
    funext ⟨x, t⟩
    have hd := ((hφ_cd.1.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
      (by simp) (1 - t)).hasDerivAt.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    simpa [witRev, cylTimeDeriv, Function.comp_def] using hd.deriv
  have htb_neg : ∀ (h : Euc 1 × ℝ → ℝ) (q : Euc 1 × ℝ),
      witTBwd ρ δ hδ (fun p ↦ -h p) q = -witTBwd ρ δ hδ h q := fun h q ↦ by
    simp only [witTBwd, cylVRhoDelta, adaptedV_eq, doublePeriodicMollify_eq, cylVRho]
    have h0 : ∀ y, (zeroExtIoo 1 fun s ↦ -h (y, s)) = -zeroExtIoo 1 (fun s ↦ h (y, s)) :=
      fun y ↦ funext fun s ↦ by
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · simp [zeroExtIoo_eq_self hs]
        · simp [zeroExtIoo_eq_zero hs]
    have hb : ∀ (F : ℝ → ℝ) (r : ℝ), bwdTimeMoll ρ (-F) r = -bwdTimeMoll ρ F r := fun F r ↦ by
      simp [bwdTimeMoll_eq_convolution, convolution_def, integral_neg]
    have hp : ∀ (g : Euc 1 → ℝ) (z : Euc 1),
        periodicMollify δ hδ (-g) z = -periodicMollify δ hδ g z := fun g z ↦ by
      simp [periodicMollify_eq_convolution, convolution_def, integral_neg]
    have hneg1 : (fun y ↦ bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 fun s ↦ -h (y, s))) q.2) =
        -fun y ↦ bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 fun s ↦ h (y, s))) q.2 := by
      funext y; rw [h0, show (-zeroExtIoo 1 fun s ↦ h (y, s)) = _ from rfl]
      change bwdTimeMoll ρ (fun r ↦ bwdTimeMoll ρ (-zeroExtIoo 1 fun s ↦ h (y, s)) r) q.2 = _
      rw [show (fun r ↦ bwdTimeMoll ρ (-zeroExtIoo 1 fun s ↦ h (y, s)) r) =
        -bwdTimeMoll ρ (zeroExtIoo 1 fun s ↦ h (y, s)) from funext fun r ↦ hb _ r, hb]
      rfl
    rw [hneg1]
    have hneg2 : periodicMollify δ hδ
        (-fun y ↦ bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 fun s ↦ h (y, s))) q.2) =
        -periodicMollify δ hδ
          (fun y ↦ bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo 1 fun s ↦ h (y, s))) q.2) :=
      funext fun z ↦ hp _ z
    rw [hneg2, hp]
  have hφt_int : Integrable (cylTimeDeriv φ) (cylinderMeasure 1 1) :=
    ((show IsCylinderContDiff 1 ((0 + 1 : ℕ) : WithTop ℕ∞) φ from
      hφ_cd.of_le (by simp)).timeDeriv).integrable
  have htf_cd : ContDiff ℝ 1 (witTBwd ρ δ hδ (witRev φ)) :=
    (isCylinderContDiff_cylVRhoDelta hρ hδ (integrable_witRev hφ_int)).1.of_le (by simp)
  funext ⟨x, t⟩
  have heq : (fun s ↦ witTFwd ρ δ hδ φ (x, s)) =
      fun s ↦ witTBwd ρ δ hδ (witRev φ) (x, 1 - s) :=
    funext fun s ↦ witTFwd_eq_witTBwd_rev hρ hδ hφ_int x s
  have hd := ((htf_cd.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
    one_ne_zero (1 - t)).hasDerivAt.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
  have hd' : HasDerivAt (fun s ↦ witTBwd ρ δ hδ (witRev φ) (x, 1 - s))
      (-deriv (fun s ↦ witTBwd ρ δ hδ (witRev φ) (x, s)) (1 - t)) t := by
    simpa [Function.comp_def, mul_neg_one] using hd
  rw [cylTimeDeriv, heq, hd'.deriv]
  have htb_dt := congrFun (witTBwd_cylTimeDeriv_eq hρ hδ hrev_cpt) (x, 1 - t)
  simp only [cylTimeDeriv] at htb_dt
  calc -deriv (fun s ↦ witTBwd ρ δ hδ (witRev φ) (x, s)) (1 - t)
      = -witTBwd ρ δ hδ (cylTimeDeriv (witRev φ)) (x, 1 - t) := by rw [htb_dt]
    _ = -witTBwd ρ δ hδ (fun q ↦ -witRev (cylTimeDeriv φ) q) (x, 1 - t) := by rw [hrev_t]
    _ = -(-witTBwd ρ δ hδ (witRev (cylTimeDeriv φ)) (x, 1 - t)) := by rw [htb_neg]
    _ = witTBwd ρ δ hδ (witRev (cylTimeDeriv φ)) (x, 1 - t) := neg_neg _
    _ = witTFwd ρ δ hδ (cylTimeDeriv φ) (x, t) :=
        (witTFwd_eq_witTBwd_rev hρ hδ hφt_int x t).symm

private lemma hasDerivAt_bwdTimeMoll_spatial {ρ : ℝ} (hρ : 0 < ρ)
    (F Fx : Euc 1 × ℝ → ℝ) (i : Fin 1) {M : ℝ}
    (hF_diff : ∀ (y : Euc 1) (s r : ℝ),
      HasDerivAt (fun a ↦ F (y + a • EuclideanSpace.single i (1 : ℝ), s))
        (Fx (y + r • EuclideanSpace.single i (1 : ℝ), s)) r)
    (hF_int : ∀ y : Euc 1, Integrable (fun s ↦ F (y, s)) volume)
    (_hFx_cont : ∀ y : Euc 1, Continuous (fun a : ℝ ↦ Fx (y + a • EuclideanSpace.single i 1, 0)) ∨
      AEStronglyMeasurable (fun s ↦ Fx (y, s)) volume)
    (hF_meas : ∀ (y : Euc 1) (s : ℝ),
      AEStronglyMeasurable (fun u ↦ bwdTimeKernel ρ u * F (y, s - u)) volume)
    (hFx_meas : ∀ (y : Euc 1) (s : ℝ),
      AEStronglyMeasurable (fun u ↦ bwdTimeKernel ρ u * Fx (y, s - u)) volume)
    (hFx_bd : ∀ y s, |Fx (y, s)| ≤ M) (x : Euc 1) (t r : ℝ) :
    HasDerivAt (fun a ↦ bwdTimeMoll ρ (fun s ↦ F (x + a • EuclideanSpace.single i 1, s)) t)
      (bwdTimeMoll ρ (fun s ↦ Fx (x + r • EuclideanSpace.single i 1, s)) t) r := by
  let L := bwdTimeKernel ρ
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hL_nn : ∀ u, 0 ≤ L u := bwdTimeKernel_nonneg hρ
  have hL_int : Integrable L volume := integrable_bwdTimeKernel hρ
  have hL_cd : Continuous L := (contDiff_bwdTimeKernel ρ).continuous
  obtain ⟨CL, hCL⟩ := hL_cd.bounded_above_of_compact_support
    (hasCompactSupport_bwdTimeKernel hρ)
  let G : ℝ → ℝ → ℝ := fun a u ↦ L u * F (x + a • ei, t - u)
  let G' : ℝ → ℝ → ℝ := fun a u ↦ L u * Fx (x + a • ei, t - u)
  have hG_asm : ∀ a, AEStronglyMeasurable (G a) volume := fun a ↦ hF_meas (x + a • ei) t
  have hG_int : Integrable (G r) volume := by
    have hFs : Integrable (fun u ↦ F (x + r • ei, t - u)) volume :=
      ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
        (measurableEmbedding_subLeft t)).mpr (hF_int (x + r • ei))
    refine (hFs.norm.const_mul CL).mono' (hG_asm r) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCL u) (abs_nonneg _)
  have hG'_asm : AEStronglyMeasurable (G' r) volume := hFx_meas (x + r • ei) t
  have hbd : ∀ᵐ u ∂volume, ∀ a ∈ (Set.univ : Set ℝ), ‖G' a u‖ ≤ M * L u :=
    ae_of_all _ fun u a _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_nn u), mul_comm]
      exact mul_le_mul_of_nonneg_right (hFx_bd _ _) (hL_nn u)
  have hderiv : ∀ᵐ u ∂volume, ∀ a ∈ (Set.univ : Set ℝ), HasDerivAt (fun c ↦ G c u) (G' a u) a :=
    ae_of_all _ fun u a _ ↦ (hF_diff x (t - u) a).const_mul (L u)
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := r)
    (s := Set.univ) Filter.univ_mem (Eventually.of_forall hG_asm) hG_int hG'_asm hbd
    (hL_int.const_mul M) hderiv).2
  simpa only [bwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, G, G'] using hhas

private lemma isCylinderContDiff_top_partialDeriv {f : Euc 1 × ℝ → ℝ}
    (hf : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) f) (j : Fin 1) :
    IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (cylPartialDeriv j f) := by
  have hf0 : IsCylinderContDiff 1 ((0 + 1 : ℕ) : WithTop ℕ∞) f :=
    hf.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨contDiff_infty.mpr fun m ↦ ?_, (hf0.partialDeriv j).2⟩
  have hfm : IsCylinderContDiff 1 ((m + 1 : ℕ) : WithTop ℕ∞) f :=
    hf.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (hfm.partialDeriv j).1

private lemma witTBwd_cylPartialDeriv_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {φ : Euc 1 × ℝ → ℝ} (hφ : IsCylinderCompactTest 1 φ) (i : Fin 1) :
    cylPartialDeriv i (witTBwd ρ δ hδ φ) = witTBwd ρ δ hδ (cylPartialDeriv i φ) := by
  have hφ_cd := hφ.1
  have hφ1 : IsCylinderContDiff 1 1 φ := hφ_cd.of_le (by exact_mod_cast (by simp : (1 : ℕ∞) ≤ ⊤))
  have hφi_cd : IsCylinderContDiff 1 0 (cylPartialDeriv i φ) :=
    (hφ_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := (hφ_cd.of_le bot_le).integrable
  have hφi_int : Integrable (cylPartialDeriv i φ) (cylinderMeasure 1 1) := hφi_cd.integrable
  obtain ⟨Mi, hMi, hbdi⟩ := hφi_cd.bounded_on_Icc
  let H₀ : Euc 1 × ℝ → ℝ := fun q ↦ zeroExtIoo 1 (fun r ↦ φ (q.1, r)) q.2
  let Hi₀ : Euc 1 × ℝ → ℝ := fun q ↦ zeroExtIoo 1 (fun r ↦ cylPartialDeriv i φ (q.1, r)) q.2
  let F0 : Euc 1 × ℝ → ℝ := fun q ↦ doublePeriodicMollify δ hδ (fun y ↦ H₀ (y, q.2)) q.1
  let Fx0 : Euc 1 × ℝ → ℝ := fun q ↦ doublePeriodicMollify δ hδ (fun y ↦ Hi₀ (y, q.2)) q.1
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hF0_eq : ∀ y s, F0 (y, s) =
      zeroExtIoo 1 (fun r ↦ doublePeriodicMollify δ hδ (fun z ↦ φ (z, r)) y) s := fun y s ↦ by
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · simp [F0, H₀, zeroExtIoo_eq_self hs]
    · simp [F0, H₀, zeroExtIoo_eq_zero hs, doublePeriodicMollify_eq,
        periodicMollify_eq_convolution, convolution_def]
  have hFx0_eq : ∀ y s, Fx0 (y, s) =
      zeroExtIoo 1 (fun r ↦ doublePeriodicMollify δ hδ
        (fun z ↦ cylPartialDeriv i φ (z, r)) y) s := fun y s ↦ by
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · simp [Fx0, Hi₀, zeroExtIoo_eq_self hs]
    · simp [Fx0, Hi₀, zeroExtIoo_eq_zero hs, doublePeriodicMollify_eq,
        periodicMollify_eq_convolution, convolution_def]
  have hdiff0 : ∀ (y : Euc 1) (s r : ℝ),
      HasDerivAt (fun a ↦ F0 (y + a • ei, s)) (Fx0 (y + r • ei, s)) r := fun y s r ↦ by
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · have hs1 : IsPeriodicContDiff 1 (fun z : Euc 1 ↦ φ (z, s)) :=
        ⟨hφ1.1.comp (contDiff_id.prodMk contDiff_const), fun x k ↦ hφ1.2 x s k⟩
      let g : Euc 1 → ℝ := periodicMollify δ hδ (fun z ↦ φ (z, s))
      have hg1 : IsPeriodicContDiff 1 g := (isPeriodicContDiff_periodicMollify hδ
        hs1.integrable).of_le (WithTop.coe_le_coe.mpr le_top)
      have hdg1 : IsPeriodicContDiff 1 (periodicMollify δ hδ g) :=
        (isPeriodicContDiff_periodicMollify hδ hg1.integrable).of_le (WithTop.coe_le_coe.mpr le_top)
      have hpd : partialDeriv i (periodicMollify δ hδ g) =
          doublePeriodicMollify δ hδ (fun z ↦ cylPartialDeriv i φ (z, s)) := by
        rw [partialDeriv_periodicMollify_of_contDiff hδ hg1 i,
          partialDeriv_periodicMollify_of_contDiff hδ hs1 i, doublePeriodicMollify_eq]
        rfl
      have heq_f : (fun a : ℝ ↦ F0 (y + a • ei, s)) = fun a ↦ periodicMollify δ hδ g (y + a • ei) :=
        funext fun a ↦ by simp only [F0, H₀, zeroExtIoo_eq_self hs, doublePeriodicMollify_eq, g]
      have hfd := (hdg1.1.differentiable one_ne_zero (y + r • ei)).hasFDerivAt
      have hline : HasDerivAt (fun a : ℝ ↦ y + a • ei) ei r := by
        simpa using ((hasDerivAt_id r).smul_const ei).const_add y
      have hder := hfd.comp_hasDerivAt r hline
      rw [heq_f]
      simpa [Fx0, Hi₀, zeroExtIoo_eq_self hs, ← hpd, partialDeriv_apply, Function.comp_def, ei]
        using hder
    · have hz1 : (fun a : ℝ ↦ F0 (y + a • ei, s)) = fun _ ↦ (0 : ℝ) :=
        funext fun a ↦ by simp [hF0_eq, zeroExtIoo_eq_zero hs]
      rw [hz1, show Fx0 (y + r • ei, s) = 0 by simp [hFx0_eq, zeroExtIoo_eq_zero hs]]
      exact hasDerivAt_const r 0
  have hF0_int : ∀ y : Euc 1, Integrable (fun s ↦ F0 (y, s)) volume := fun y ↦
    integrable_doublePeriodicMollify_slice_t_all hδ (integrable_zeroExtIoo_prod_1 hφ_int) y
  have hFx0_int : ∀ y : Euc 1, Integrable (fun s ↦ Fx0 (y, s)) volume := fun y ↦
    integrable_doublePeriodicMollify_slice_t_all hδ (integrable_zeroExtIoo_prod_1 hφi_int) y
  have hF0_meas : ∀ (y : Euc 1) (s : ℝ),
      AEStronglyMeasurable (fun u ↦ bwdTimeKernel ρ u * F0 (y, s - u)) volume := fun y s ↦
    (contDiff_bwdTimeKernel ρ).continuous.aestronglyMeasurable.mul
      ((hF0_int y).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume s).quasiMeasurePreserving)
  have hFx0_meas : ∀ (y : Euc 1) (s : ℝ),
      AEStronglyMeasurable (fun u ↦ bwdTimeKernel ρ u * Fx0 (y, s - u)) volume := fun y s ↦
    (contDiff_bwdTimeKernel ρ).continuous.aestronglyMeasurable.mul
      ((hFx0_int y).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume s).quasiMeasurePreserving)
  have hFx0_bd : ∀ y s, |Fx0 (y, s)| ≤ Mi := fun y s ↦ by
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · have hs0 : IsPeriodicContDiff 0 (fun z : Euc 1 ↦ cylPartialDeriv i φ (z, s)) :=
        ⟨hφi_cd.1.comp (contDiff_id.prodMk contDiff_const), fun x k ↦ hφi_cd.2 x s k⟩
      have hm1 := periodicMollify_abs_le_const hδ hMi hs0.integrable
        (fun z ↦ by simpa [Real.norm_eq_abs] using hbdi z s ⟨hs.1.le, hs.2.le⟩)
      have hpm1 : Integrable (periodicMollify δ hδ (fun z ↦ cylPartialDeriv i φ (z, s)))
          (torusMeasure 1) :=
        (isPeriodicContDiff_periodicMollify hδ hs0.integrable).of_le bot_le |>.integrable
      simpa only [Fx0, Hi₀, zeroExtIoo_eq_self hs, doublePeriodicMollify_eq] using
        periodicMollify_abs_le_const hδ hMi hpm1 hm1 y
    · rw [hFx0_eq, zeroExtIoo_eq_zero hs, abs_zero]; exact hMi
  have h1_diff := hasDerivAt_bwdTimeMoll_spatial hρ F0 Fx0 i hdiff0 hF0_int
    (fun y ↦ Or.inr (hFx0_int y).aestronglyMeasurable) hF0_meas hFx0_meas hFx0_bd
  let F1 : Euc 1 × ℝ → ℝ := fun q ↦ bwdTimeMoll ρ (fun s ↦ F0 (q.1, s)) q.2
  let Fx1 : Euc 1 × ℝ → ℝ := fun q ↦ bwdTimeMoll ρ (fun s ↦ Fx0 (q.1, s)) q.2
  have hF1_int : ∀ y : Euc 1, Integrable (fun s ↦ F1 (y, s)) volume := fun y ↦
    memLp_one_iff_integrable.mp ((eLpNorm_bwdTimeMoll_le le_rfl hρ
      (hF0_int y).aestronglyMeasurable).trans_lt
      (memLp_one_iff_integrable.mpr (hF0_int y)).eLpNorm_lt_top)
  have hFx1_bd : ∀ y s, |Fx1 (y, s)| ≤ Mi * ∫ u, bwdTimeKernel ρ u ∂volume := fun y s ↦ by
    have hK := integrable_bwdTimeKernel hρ
    simp only [Fx1, bwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    have hint : Integrable (fun u ↦ bwdTimeKernel ρ u * Fx0 (y, s - u)) volume := by
      refine (hK.const_mul Mi).mono' (hFx0_meas y s) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bwdTimeKernel_nonneg hρ u), mul_comm]
      exact mul_le_mul_of_nonneg_right (hFx0_bd _ _) (bwdTimeKernel_nonneg hρ u)
    calc |∫ u, bwdTimeKernel ρ u * Fx0 (y, s - u) ∂volume|
        ≤ ∫ u, ‖bwdTimeKernel ρ u * Fx0 (y, s - u)‖ ∂volume :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ u, Mi * bwdTimeKernel ρ u ∂volume := by
          refine integral_mono hint.norm (hK.const_mul Mi) fun u ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bwdTimeKernel_nonneg hρ u), mul_comm]
          exact mul_le_mul_of_nonneg_right (hFx0_bd _ _) (bwdTimeKernel_nonneg hρ u)
      _ = Mi * ∫ u, bwdTimeKernel ρ u ∂volume := integral_const_mul _ _
  have hF1_meas : ∀ (y : Euc 1) (s : ℝ),
      AEStronglyMeasurable (fun u ↦ bwdTimeKernel ρ u * F1 (y, s - u)) volume := fun y s ↦
    ((contDiff_bwdTimeKernel ρ).continuous.mul
      ((contDiff_bwdTimeMoll hρ (hF0_int y).locallyIntegrable).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hFx1_meas : ∀ (y : Euc 1) (s : ℝ),
      AEStronglyMeasurable (fun u ↦ bwdTimeKernel ρ u * Fx1 (y, s - u)) volume := fun y s ↦
    ((contDiff_bwdTimeKernel ρ).continuous.mul
      ((contDiff_bwdTimeMoll hρ (hFx0_int y).locallyIntegrable).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h2_diff := hasDerivAt_bwdTimeMoll_spatial hρ F1 Fx1 i h1_diff hF1_int
    (fun y ↦ Or.inr
      (contDiff_bwdTimeMoll hρ (hFx0_int y).locallyIntegrable).continuous.aestronglyMeasurable)
    hF1_meas hFx1_meas hFx1_bd
  have htb_cd : ContDiff ℝ 1 (witTBwd ρ δ hδ φ) :=
    (isCylinderContDiff_cylVRhoDelta hρ hδ hφ_int).1.of_le (by simp)
  funext ⟨x, t⟩
  have heqL : (fun a : ℝ ↦ bwdTimeMoll ρ (fun r ↦ F1 (x + a • ei, r)) t) =
      fun a ↦ witTBwd ρ δ hδ φ (x + a • ei, t) := funext fun a ↦ by
    have hr := cylVRhoDelta_eq_iterTX (d := 1) (T := 1) hρ hδ hφ_int (x + a • ei) t
    simp only [witTBwd, hr, adaptedV_eq]
    congr 1; funext r; dsimp only [F1]; congr 2; funext s; exact hF0_eq _ s
  have heqR : bwdTimeMoll ρ (fun r ↦ Fx1 (x + (0 : ℝ) • ei, r)) t =
      witTBwd ρ δ hδ (cylPartialDeriv i φ) (x, t) := by
    have hr := cylVRhoDelta_eq_iterTX (d := 1) (T := 1) hρ hδ hφi_int x t
    simp only [witTBwd, hr, adaptedV_eq, zero_smul, add_zero]
    congr 1; funext r; dsimp only [Fx1]; congr 2; funext s; exact hFx0_eq x s
  have hd_lhs : HasDerivAt (fun a : ℝ ↦ witTBwd ρ δ hδ φ (x + a • ei, t))
      (cylPartialDeriv i (witTBwd ρ δ hδ φ) (x, t)) 0 := by
    have hfd := (htb_cd.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
      one_ne_zero (x + (0 : ℝ) • ei) |>.hasFDerivAt
    have hline : HasDerivAt (fun a : ℝ ↦ x + a • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
    simpa [cylPartialDeriv, partialDeriv_apply, zero_smul, add_zero, Function.comp_def, ei] using
      hfd.comp_hasDerivAt 0 hline
  have hd_rhs := h2_diff x t 0
  rw [heqL, heqR] at hd_rhs
  exact hd_lhs.unique hd_rhs

private lemma integral_mul_witTFwd_eq_left {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {f g : Euc 1 × ℝ → ℝ} (hf : IsCylinderContDiff 1 0 f)
    (hg : Integrable g (cylinderMeasure 1 1)) :
    ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ f q * g q =
      ∫ q in cylinderSet 1 1, f q * witTBwd ρ δ hδ g q := by
  have hf_int : Integrable f (cylinderMeasure 1 1) := hf.integrable
  have hrev_cd : IsCylinderContDiff 1 0 (witRev f) :=
    ⟨hf.1.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)), fun x t k ↦ by
      simp [witRev, hf.2 x (1 - t) k]⟩
  let revE : Euc 1 × ℝ ≃ᵐ Euc 1 × ℝ :=
    (MeasurableEquiv.refl (Euc 1)).prodCongr (MeasurableEquiv.subLeft (1 : ℝ))
  have hrev_app : ∀ q : Euc 1 × ℝ, revE q = (q.1, 1 - q.2) := fun ⟨x, t⟩ ↦ rfl
  have hmp_e : MeasurePreserving (fun q ↦ (q.1, 1 - q.2))
      (cylinderMeasure 1 1) (cylinderMeasure 1 1) := measurePreserving_witRev
  have hemb := revE.measurableEmbedding
  have hmp_e' : MeasurePreserving revE (cylinderMeasure 1 1) (cylinderMeasure 1 1) := hmp_e
  let F1 : Euc 1 × ℝ → ℝ := fun p ↦ witTBwd ρ δ hδ (witRev f) p * witRev g p
  let F2 : Euc 1 × ℝ → ℝ := fun p ↦ witTBwd ρ δ hδ g p * f p
  have h1 : (fun q : Euc 1 × ℝ ↦ witTFwd ρ δ hδ f q * g q) = fun q ↦ F1 (revE q) :=
    funext fun q ↦ by
      simp only [F1, hrev_app q, witRev, witTFwd_eq_witTBwd_rev hρ hδ hf_int q.1 q.2,
        sub_sub_cancel]
  have h2 : (fun q : Euc 1 × ℝ ↦ witTFwd ρ δ hδ (witRev g) q * witRev f q) =
      fun q ↦ F2 (revE q) := funext fun q ↦ by
    have htf := witTFwd_eq_witTBwd_rev hρ hδ (integrable_witRev hg) q.1 q.2
    have hrr : witRev (witRev g) = g := funext fun p ↦ by simp [witRev]
    simp only [F2, hrev_app q, witRev, htf, hrr]
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  rw [h1, hmp_e'.integral_comp hemb]
  have hadj := integral_mul_witTFwd_eq hρ hδ (integrable_witRev hg) hrev_cd
  simp_rw [setIntegral_cylinderSet_eq_cylinder,
    mul_comm (witRev g _) (witTBwd ρ δ hδ (witRev f) _)] at hadj ⊢
  change ∫ p, F1 p ∂cylinderMeasure 1 1 = _
  dsimp only [F1]
  rw [← hadj, h2, hmp_e'.integral_comp hemb]
  exact integral_congr_ae (ae_of_all _ fun q ↦ mul_comm _ _)

private lemma witTFwd_cylPartialDeriv_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {φ : Euc 1 × ℝ → ℝ} (hφ : IsCylinderCompactTest 1 φ) (i : Fin 1) :
    cylPartialDeriv i (witTFwd ρ δ hδ φ) = witTFwd ρ δ hδ (cylPartialDeriv i φ) := by
  have hφ_cd := hφ.1
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := (hφ_cd.of_le bot_le).integrable
  have hφi_cd : IsCylinderContDiff 1 0 (cylPartialDeriv i φ) :=
    (hφ_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have hφi_int : Integrable (cylPartialDeriv i φ) (cylinderMeasure 1 1) := hφi_cd.integrable
  have hrev_cpt : IsCylinderCompactTest 1 (witRev φ) := by
    obtain ⟨hcd, ε, hε, hsupp⟩ := hφ
    refine ⟨⟨hcd.1.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)),
      fun x t k ↦ hcd.2 x (1 - t) k⟩, ε, hε, fun x t ht ↦ ?_⟩
    apply hsupp x (1 - t)
    rcases ht with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hrev_i : cylPartialDeriv i (witRev φ) = witRev (cylPartialDeriv i φ) := by
    funext ⟨x, t⟩; rfl
  funext ⟨x, t⟩
  have heq : (fun y : Euc 1 ↦ witTFwd ρ δ hδ φ (y, t)) =
      fun y ↦ witTBwd ρ δ hδ (witRev φ) (y, 1 - t) :=
    funext fun y ↦ witTFwd_eq_witTBwd_rev hρ hδ hφ_int y t
  have h1 : cylPartialDeriv i (witTFwd ρ δ hδ φ) (x, t) =
      cylPartialDeriv i (witTBwd ρ δ hδ (witRev φ)) (x, 1 - t) := by
    change partialDeriv i (fun y ↦ witTFwd ρ δ hδ φ (y, t)) x =
      partialDeriv i (fun y ↦ witTBwd ρ δ hδ (witRev φ) (y, 1 - t)) x
    rw [heq]
  rw [h1, witTBwd_cylPartialDeriv_eq hρ hδ hrev_cpt i, hrev_i,
    ← witTFwd_eq_witTBwd_rev hρ hδ hφi_int x t]

lemma witTBwd_cylWeakTimeDeriv_ae_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w : Euc 1 × ℝ → ℝ} (hw : MemCylinderW1p 1 p w)
    (hw_term : HasTerminalTrace 1 w (fun _ ↦ 0)) :
    cylTimeDeriv (witTBwd ρ δ hδ w) =ᵐ[cylinderMeasure 1 1]
      witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) := by
  have hw_int : Integrable w (cylinderMeasure 1 1) := hw.memLp.integrable hp
  have hwt_int : Integrable (cylWeakTimeDeriv 1 w) (cylinderMeasure 1 1) :=
    (hw.memLp_timeDeriv zero_lt_one).integrable hp
  have htb_cd := isCylinderContDiff_cylVRhoDelta hρ hδ hw_int
  have htb1 : IsCylinderContDiff 1 1 (witTBwd ρ δ hδ w) :=
    htb_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hdt_int : Integrable (cylTimeDeriv (witTBwd ρ δ hδ w)) (cylinderMeasure 1 1) :=
    (htb1.timeDeriv).of_le bot_le |>.integrable
  have hwd_int : Integrable (witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w)) (cylinderMeasure 1 1) :=
    ((isCylinderContDiff_cylVRhoDelta hρ hδ hwt_int).of_le bot_le).integrable
  suffices h : (fun q ↦ cylTimeDeriv (witTBwd ρ δ hδ w) q -
      witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q) =ᵐ[cylinderMeasure 1 1] 0 from
    h.mono fun q hq ↦ sub_eq_zero.mp hq
  refine ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero zero_lt_one (hdt_int.sub hwd_int)
    fun φ hφ ↦ ?_
  have hφ_cd := hφ.1
  have hφ0 : IsCylinderContDiff 1 0 φ := hφ_cd.of_le bot_le
  have hφt0 : IsCylinderContDiff 1 0 (cylTimeDeriv φ) :=
    (hφ_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).timeDeriv
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := hφ0.integrable
  have h1 : Integrable (fun q ↦ cylTimeDeriv (witTBwd ρ δ hδ w) q * φ q) (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hdt_int hφ0
  have h2 : Integrable (fun q ↦ witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hwd_int hφ0
  rw [setIntegral_cylinderSet_eq_cylinder,
    show (fun q ↦ (cylTimeDeriv (witTBwd ρ δ hδ w) q -
        witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q) * φ q) =
      fun q ↦ cylTimeDeriv (witTBwd ρ δ hδ w) q * φ q -
        witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q * φ q by funext q; ring,
    integral_sub h1 h2]
  simp_rw [← setIntegral_cylinderSet_eq_cylinder]
  have hid_tb := (htb1.hasCylinderWeakTimeDeriv zero_lt_one).2.2 φ hφ
  have hL_int : Integrable (fun q ↦ witTBwd ρ δ hδ w q * cylTimeDeriv φ q)
      (cylinderMeasure 1 1) := by
    simpa only [witTBwd, smul_eq_mul, mul_comm] using
      integrable_smul_cylinderContDiff (htb_cd.of_le bot_le).integrable hφt0
  rw [setIntegral_cylinderSet_eq_cylinder, integral_add hL_int h1] at hid_tb
  have hL_eq : ∫ q in cylinderSet 1 1, cylTimeDeriv (witTBwd ρ δ hδ w) q * φ q =
      - ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ w q * cylTimeDeriv φ q := by
    simp_rw [setIntegral_cylinderSet_eq_cylinder]; linarith
  have htf_cd : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (witTFwd ρ δ hδ φ) :=
    witTFwd_isCylinderContDiff_top hρ hδ hφ_int
  have htf_0 : ∀ x : Euc 1, witTFwd ρ δ hδ φ (x, 0) = 0 := fun x ↦
    cylEtaRhoDelta_eq_zero_of_le_zero one_per2 (fun _ ↦ zero_lt_one) hρ hδ hφ_int x le_rfl
  have hterm := hw_term.integral_eq_of_contDiff_one zero_lt_one
    (htf_cd.of_le (WithTop.coe_le_coe.mpr (by simp))) htf_0
  have hT1 : Integrable (fun q ↦ w q * cylTimeDeriv (witTFwd ρ δ hδ φ) q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hw_int
      ((htf_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).timeDeriv)
  have hT2 : Integrable (fun q ↦ cylWeakTimeDeriv 1 w q * witTFwd ρ δ hδ φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_smul_cylinderContDiff hwt_int (htf_cd.of_le bot_le)
  rw [setIntegral_cylinderSet_eq_cylinder, integral_add hT1 hT2] at hterm
  have hterm0 : ∫ x in unitCube 1, (0 : ℝ) * witTFwd ρ δ hδ φ (x, 1) = 0 := by simp
  rw [hterm0] at hterm
  have hadj1 : ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ w q * cylTimeDeriv φ q =
      ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ (cylTimeDeriv φ) q * w q := by
    rw [integral_mul_witTFwd_eq_left hρ hδ hφt0 hw_int]
    refine setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  have hadj2 : ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q * φ q =
      ∫ q in cylinderSet 1 1, cylWeakTimeDeriv 1 w q * witTFwd ρ δ hδ φ q := by
    rw [show (fun q ↦ witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q * φ q) =
        fun q ↦ φ q * witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q by funext q; ring,
      ← integral_mul_witTFwd_eq_left hρ hδ hφ0 hwt_int]
    refine setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  rw [hL_eq, hadj1, ← witTFwd_cylTimeDeriv_eq hρ hδ hφ, hadj2]
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  rw [show ∫ q, cylTimeDeriv (witTFwd ρ δ hδ φ) q * w q ∂cylinderMeasure 1 1 =
      ∫ q, w q * cylTimeDeriv (witTFwd ρ δ hδ φ) q ∂cylinderMeasure 1 1 from
    integral_congr_ae (ae_of_all _ fun q ↦ mul_comm _ _)]
  linarith

lemma witTFwd_cylWeakTimeDeriv_ae_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {z : Euc 1 × ℝ → ℝ} (hz : MemCylinderW1p 1 p z)
    (hz_init : HasInitialTrace 1 z (fun _ ↦ 0)) :
    cylTimeDeriv (witTFwd ρ δ hδ z) =ᵐ[cylinderMeasure 1 1]
      witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z) := by
  have hz_int : Integrable z (cylinderMeasure 1 1) := hz.memLp.integrable hp
  have hzt_int : Integrable (cylWeakTimeDeriv 1 z) (cylinderMeasure 1 1) :=
    (hz.memLp_timeDeriv zero_lt_one).integrable hp
  have htf_cd := witTFwd_isCylinderContDiff_top hρ hδ hz_int
  have htf1 : IsCylinderContDiff 1 1 (witTFwd ρ δ hδ z) :=
    htf_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hdt_int : Integrable (cylTimeDeriv (witTFwd ρ δ hδ z)) (cylinderMeasure 1 1) :=
    (htf1.timeDeriv).of_le bot_le |>.integrable
  have hwd_int : Integrable (witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z)) (cylinderMeasure 1 1) :=
    ((witTFwd_isCylinderContDiff_top hρ hδ hzt_int).of_le bot_le).integrable
  suffices h : (fun q ↦ cylTimeDeriv (witTFwd ρ δ hδ z) q -
      witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z) q) =ᵐ[cylinderMeasure 1 1] 0 from
    h.mono fun q hq ↦ sub_eq_zero.mp hq
  refine ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero zero_lt_one (hdt_int.sub hwd_int)
    fun φ hφ ↦ ?_
  have hφ_cd := hφ.1
  have hφ0 : IsCylinderContDiff 1 0 φ := hφ_cd.of_le bot_le
  have hφt0 : IsCylinderContDiff 1 0 (cylTimeDeriv φ) :=
    (hφ_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).timeDeriv
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := hφ0.integrable
  have h1 : Integrable (fun q ↦ cylTimeDeriv (witTFwd ρ δ hδ z) q * φ q) (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hdt_int hφ0
  have h2 : Integrable (fun q ↦ witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hwd_int hφ0
  rw [setIntegral_cylinderSet_eq_cylinder,
    show (fun q ↦ (cylTimeDeriv (witTFwd ρ δ hδ z) q -
        witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z) q) * φ q) =
      fun q ↦ cylTimeDeriv (witTFwd ρ δ hδ z) q * φ q -
        witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z) q * φ q by funext q; ring,
    integral_sub h1 h2]
  simp_rw [← setIntegral_cylinderSet_eq_cylinder]
  have hid_tf := (htf1.hasCylinderWeakTimeDeriv zero_lt_one).2.2 φ hφ
  have hL_int : Integrable (fun q ↦ witTFwd ρ δ hδ z q * cylTimeDeriv φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_smul_cylinderContDiff (htf_cd.of_le bot_le).integrable hφt0
  rw [setIntegral_cylinderSet_eq_cylinder, integral_add hL_int h1] at hid_tf
  have hL_eq : ∫ q in cylinderSet 1 1, cylTimeDeriv (witTFwd ρ δ hδ z) q * φ q =
      - ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ z q * cylTimeDeriv φ q := by
    simp_rw [setIntegral_cylinderSet_eq_cylinder]; linarith
  have htb_cd : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (witTBwd ρ δ hδ φ) :=
    isCylinderContDiff_cylVRhoDelta hρ hδ hφ_int
  have htb_1 : ∀ x : Euc 1, witTBwd ρ δ hδ φ (x, 1) = 0 := fun x ↦
    cylVRhoDelta_eq_zero_of_ge hρ hδ hφ_int x le_rfl
  have hinit := hz_init.integral_eq_of_contDiff_one zero_lt_one
    (htb_cd.of_le (WithTop.coe_le_coe.mpr (by simp))) htb_1
  have hT1 : Integrable (fun q ↦ z q * cylTimeDeriv (witTBwd ρ δ hδ φ) q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hz_int
      ((htb_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).timeDeriv)
  have hT2 : Integrable (fun q ↦ cylWeakTimeDeriv 1 z q * witTBwd ρ δ hδ φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_smul_cylinderContDiff hzt_int (htb_cd.of_le bot_le)
  rw [setIntegral_cylinderSet_eq_cylinder, integral_add hT1 hT2] at hinit
  have hinit0 : - ∫ x in unitCube 1, (0 : ℝ) * witTBwd ρ δ hδ φ (x, 0) = 0 := by simp
  rw [hinit0] at hinit
  rw [hL_eq, integral_mul_witTFwd_eq hρ hδ hz_int hφt0,
    ← witTBwd_cylTimeDeriv_eq hρ hδ hφ,
    integral_mul_witTFwd_eq hρ hδ hzt_int hφ0]
  simp_rw [setIntegral_cylinderSet_eq_cylinder] at hinit ⊢
  linarith

private lemma memCylinderSpaceW1p_integral_mul_cylPartialDeriv {p : ℝ} (hp : 1 < p)
    {u : Euc 1 × ℝ → ℝ} (hu : MemCylinderSpaceW1p 1 (ENNReal.ofReal p) u)
    {ψ : Euc 1 × ℝ → ℝ} (hψ : IsCylinderContDiff 1 1 ψ) (i : Fin 1) :
    ∫ q in cylinderSet 1 1, u q * cylPartialDeriv i ψ q =
      - ∫ q in cylinderSet 1 1, ψ q * cylWeakGrad 1 u q i := by
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  let ei := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let F : Euc 1 × ℝ → Euc 1 := fun q ↦ ψ q • ei
  have hF : IsCylinderContDiff 1 1 F :=
    ⟨hψ.1.smul contDiff_const, fun x t k ↦ by simp [F, hψ.2 x t k]⟩
  have hIBP := memCylinderSpaceW1p_integral_inner_eq_neg_mul_cylSpatialDiv zero_lt_one hp hu hF
  have hL : (fun q ↦ ⟪cylWeakGrad 1 u q, F q⟫_ℝ) = fun q ↦ ψ q * cylWeakGrad 1 u q 0 := by
    funext q; simp [F, ei, PiLp.inner_apply, EuclideanSpace.single]
  have hR : cylSpatialDiv F = cylPartialDeriv 0 ψ := by
    funext q; simp [cylSpatialDiv, spatialDiv, F, ei, cylPartialDeriv]
  rw [hL, hR] at hIBP
  linarith [hIBP]

lemma witTBwd_cylWeakPartialDeriv_ae_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {p : ℝ} (hp : 1 < p) {w : Euc 1 × ℝ → ℝ} (hw : MemCylinderSpaceW1p 1 (ENNReal.ofReal p) w)
    (i : Fin 1) :
    cylPartialDeriv i (witTBwd ρ δ hδ w) =ᵐ[cylinderMeasure 1 1]
      witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hw_int : Integrable w (cylinderMeasure 1 1) := hw.1.integrable hp1
  have hwg_int : Integrable (fun q ↦ cylWeakGrad 1 w q i) (cylinderMeasure 1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).integrable_comp
      ((hw.memLp_grad zero_lt_one).integrable hp1))
  have htb_cd := isCylinderContDiff_cylVRhoDelta hρ hδ hw_int
  have htb1 : IsCylinderContDiff 1 1 (witTBwd ρ δ hδ w) :=
    htb_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hpd_cd : IsCylinderContDiff 1 0 (cylPartialDeriv i (witTBwd ρ δ hδ w)) :=
    (htb_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have hpd_int : Integrable (cylPartialDeriv i (witTBwd ρ δ hδ w)) (cylinderMeasure 1 1) :=
    hpd_cd.integrable
  have hwd_int : Integrable (witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i))
      (cylinderMeasure 1 1) :=
    ((isCylinderContDiff_cylVRhoDelta hρ hδ hwg_int).of_le bot_le).integrable
  suffices h : (fun q ↦ cylPartialDeriv i (witTBwd ρ δ hδ w) q -
      witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q) =ᵐ[cylinderMeasure 1 1] 0 from
    h.mono fun q hq ↦ sub_eq_zero.mp hq
  refine ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero zero_lt_one (hpd_int.sub hwd_int)
    fun φ hφ ↦ ?_
  have hφ_cd := hφ.1
  have hφ0 : IsCylinderContDiff 1 0 φ := hφ_cd.of_le bot_le
  have hφi0 : IsCylinderContDiff 1 0 (cylPartialDeriv i φ) :=
    (hφ_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := hφ0.integrable
  have h1 : Integrable (fun q ↦ cylPartialDeriv i (witTBwd ρ δ hδ w) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hpd_int hφ0
  have h2 : Integrable (fun q ↦ witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hwd_int hφ0
  rw [setIntegral_cylinderSet_eq_cylinder,
    show (fun q ↦ (cylPartialDeriv i (witTBwd ρ δ hδ w) q -
        witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q) * φ q) =
      fun q ↦ cylPartialDeriv i (witTBwd ρ δ hδ w) q * φ q -
        witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q * φ q by funext q; ring,
    integral_sub h1 h2]
  simp_rw [← setIntegral_cylinderSet_eq_cylinder]
  have hid := htb1.hasCylinderWeakGrad.integral_mul_cylPartialDeriv hφ i
  have hpd_eq : ∀ q, cylPartialDeriv i (witTBwd ρ δ hδ w) q =
      cylGrad (witTBwd ρ δ hδ w) q i := fun q ↦
    (gradient_apply_eq_partialDeriv (fun y ↦ witTBwd ρ δ hδ w (y, q.2)) q.1 i).symm
  have hL : ∫ q in cylinderSet 1 1, cylPartialDeriv i (witTBwd ρ δ hδ w) q * φ q =
      - ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ w q * cylPartialDeriv i φ q := by
    have hL' : ∫ q in cylinderSet 1 1, φ q * cylPartialDeriv i (witTBwd ρ δ hδ w) q =
        ∫ q in cylinderSet 1 1, cylPartialDeriv i (witTBwd ρ δ hδ w) q * φ q :=
      setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
    rw [← hL']; simp_rw [hpd_eq]; linarith [hid]
  have htf_cd : IsCylinderContDiff 1 1 (witTFwd ρ δ hδ φ) :=
    (witTFwd_isCylinderContDiff_top hρ hδ hφ_int).of_le (WithTop.coe_le_coe.mpr (by simp))
  have hadj1 : ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ w q * cylPartialDeriv i φ q =
      ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ (cylPartialDeriv i φ) q * w q := by
    rw [integral_mul_witTFwd_eq_left hρ hδ hφi0 hw_int]
    refine setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  have hadj2 : ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q * φ q =
      ∫ q in cylinderSet 1 1, cylWeakGrad 1 w q i * witTFwd ρ δ hδ φ q := by
    rw [show (fun q ↦ witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q * φ q) =
        fun q ↦ φ q * witTBwd ρ δ hδ (fun q ↦ cylWeakGrad 1 w q i) q by funext q; ring,
      ← integral_mul_witTFwd_eq_left hρ hδ hφ0 hwg_int]
    refine setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  have hIBP := memCylinderSpaceW1p_integral_mul_cylPartialDeriv hp hw htf_cd i
  rw [hL, hadj1, ← witTFwd_cylPartialDeriv_eq hρ hδ hφ i, hadj2]
  have hL2 : ∫ q in cylinderSet 1 1, cylPartialDeriv i (witTFwd ρ δ hδ φ) q * w q =
      ∫ q in cylinderSet 1 1, w q * cylPartialDeriv i (witTFwd ρ δ hδ φ) q :=
    setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  have hR2 : ∫ q in cylinderSet 1 1, cylWeakGrad 1 w q i * witTFwd ρ δ hδ φ q =
      ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ φ q * cylWeakGrad 1 w q i :=
    setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  rw [hL2, hR2, hIBP, neg_neg, sub_self]

lemma witTFwd_cylWeakPartialDeriv_ae_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {p : ℝ} (hp : 1 < p) {z : Euc 1 × ℝ → ℝ} (hz : MemCylinderSpaceW1p 1 (ENNReal.ofReal p) z)
    (i : Fin 1) :
    cylPartialDeriv i (witTFwd ρ δ hδ z) =ᵐ[cylinderMeasure 1 1]
      witTFwd ρ δ hδ (fun q ↦ cylWeakGrad 1 z q i) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hz_int : Integrable z (cylinderMeasure 1 1) := hz.1.integrable hp1
  have hzg_int : Integrable (fun q ↦ cylWeakGrad 1 z q i) (cylinderMeasure 1 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).integrable_comp
      ((hz.memLp_grad zero_lt_one).integrable hp1))
  have htf_cd := witTFwd_isCylinderContDiff_top hρ hδ hz_int
  have htf1 : IsCylinderContDiff 1 1 (witTFwd ρ δ hδ z) :=
    htf_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hpd_cd : IsCylinderContDiff 1 0 (cylPartialDeriv i (witTFwd ρ δ hδ z)) :=
    (htf_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have hpd_int : Integrable (cylPartialDeriv i (witTFwd ρ δ hδ z)) (cylinderMeasure 1 1) :=
    hpd_cd.integrable
  have hwd_int : Integrable (witTFwd ρ δ hδ (fun q ↦ cylWeakGrad 1 z q i))
      (cylinderMeasure 1 1) :=
    ((witTFwd_isCylinderContDiff_top hρ hδ hzg_int).of_le bot_le).integrable
  suffices h : (fun q ↦ cylPartialDeriv i (witTFwd ρ δ hδ z) q -
      witTFwd ρ δ hδ (fun q ↦ cylWeakGrad 1 z q i) q) =ᵐ[cylinderMeasure 1 1] 0 from
    h.mono fun q hq ↦ sub_eq_zero.mp hq
  refine ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero zero_lt_one (hpd_int.sub hwd_int)
    fun φ hφ ↦ ?_
  have hφ_cd := hφ.1
  have hφ0 : IsCylinderContDiff 1 0 φ := hφ_cd.of_le bot_le
  have hφi0 : IsCylinderContDiff 1 0 (cylPartialDeriv i φ) :=
    (hφ_cd.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := hφ0.integrable
  have h1 : Integrable (fun q ↦ cylPartialDeriv i (witTFwd ρ δ hδ z) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hpd_int hφ0
  have h2 : Integrable (fun q ↦ witTFwd ρ δ hδ (fun q ↦ cylWeakGrad 1 z q i) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hwd_int hφ0
  rw [setIntegral_cylinderSet_eq_cylinder,
    show (fun q ↦ (cylPartialDeriv i (witTFwd ρ δ hδ z) q -
        witTFwd ρ δ hδ (fun q ↦ cylWeakGrad 1 z q i) q) * φ q) =
      fun q ↦ cylPartialDeriv i (witTFwd ρ δ hδ z) q * φ q -
        witTFwd ρ δ hδ (fun q ↦ cylWeakGrad 1 z q i) q * φ q by funext q; ring,
    integral_sub h1 h2]
  simp_rw [← setIntegral_cylinderSet_eq_cylinder]
  have hid := htf1.hasCylinderWeakGrad.integral_mul_cylPartialDeriv hφ i
  have hpd_eq : ∀ q, cylPartialDeriv i (witTFwd ρ δ hδ z) q =
      cylGrad (witTFwd ρ δ hδ z) q i := fun q ↦
    (gradient_apply_eq_partialDeriv (fun y ↦ witTFwd ρ δ hδ z (y, q.2)) q.1 i).symm
  have hL : ∫ q in cylinderSet 1 1, cylPartialDeriv i (witTFwd ρ δ hδ z) q * φ q =
      - ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ z q * cylPartialDeriv i φ q := by
    have hL' : ∫ q in cylinderSet 1 1, φ q * cylPartialDeriv i (witTFwd ρ δ hδ z) q =
        ∫ q in cylinderSet 1 1, cylPartialDeriv i (witTFwd ρ δ hδ z) q * φ q :=
      setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
    rw [← hL']; simp_rw [hpd_eq]; linarith [hid]
  have htb_cd : IsCylinderContDiff 1 1 (witTBwd ρ δ hδ φ) :=
    (isCylinderContDiff_cylVRhoDelta hρ hδ hφ_int).of_le (WithTop.coe_le_coe.mpr (by simp))
  have hIBP := memCylinderSpaceW1p_integral_mul_cylPartialDeriv hp hz htb_cd i
  rw [hL, integral_mul_witTFwd_eq hρ hδ hz_int hφi0, ← witTBwd_cylPartialDeriv_eq hρ hδ hφ i,
    integral_mul_witTFwd_eq hρ hδ hzg_int hφ0, hIBP, neg_neg]
  have hR2 : ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ φ q * cylWeakGrad 1 z q i =
      ∫ q in cylinderSet 1 1, cylWeakGrad 1 z q i * witTBwd ρ δ hδ φ q :=
    setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  rw [hR2, sub_self]

private def hessRowCLM (i : Fin 1) : (Fin 1 → Fin 1 → ℝ) →L[ℝ] Euc 1 :=
  let lm : (Fin 1 → Fin 1 → ℝ) →ₗ[ℝ] Euc 1 :=
    { toFun := fun M ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (M i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := lm.continuous_of_finiteDimensional }

private lemma memCylinderSpaceW2p_grad_coord_memCylinderSpaceW1p {p : ℝ} (hp : 1 ≤ p)
    {v : Euc 1 × ℝ → ℝ} (hv : MemCylinderSpaceW2p 1 (ENNReal.ofReal p) v) (i : Fin 1) :
    MemCylinderSpaceW1p 1 (ENNReal.ofReal p) (fun q ↦ cylWeakGrad 1 v q i) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  let vi : Euc 1 × ℝ → ℝ := fun q ↦ cylWeakGrad 1 v q i
  have hvi_mem : MemLp vi (ENNReal.ofReal p) (cylinderMeasure 1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).comp_memLp'
      (hv.memCylinderSpaceW1p.memLp_grad zero_lt_one)
  let Hi : Euc 1 × ℝ → Euc 1 := fun q ↦
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun j ↦ cylWeakHessian 1 v q i j)
  have hHi_mem : MemLp Hi (ENNReal.ofReal p) (cylinderMeasure 1 1) :=
    (hessRowCLM i).comp_memLp' (hv.memLp_hessian zero_lt_one)
  refine ⟨hvi_mem, Hi, hHi_mem, hasCylinderWeakGrad_of_forall_partialDeriv
    (hvi_mem.integrable hp1) (hHi_mem.integrable hp1) fun φ hφ j ↦ ?_⟩
  have hhess := hv.hasCylinderWeakHessian zero_lt_one
  simpa [vi, Hi] using hhess.2.2 φ hφ i j

lemma witTBwd_cylWeakHessian_ae_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {p : ℝ} (hp : 1 < p) {v : Euc 1 × ℝ → ℝ} (hv : MemCylinderSpaceW2p 1 (ENNReal.ofReal p) v)
    (i j : Fin 1) :
    (fun q ↦ cylWeakHessian 1 (witTBwd ρ δ hδ v) q i j) =ᵐ[cylinderMeasure 1 1]
      witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hv_int : Integrable v (cylinderMeasure 1 1) := hv.memCylinderSpaceW1p.1.integrable hp1
  have hH_int : Integrable (fun q ↦ cylWeakHessian 1 v q i j) (cylinderMeasure 1 1) :=
    ((hessEntryCLM i j).integrable_comp ((hv.memLp_hessian zero_lt_one).integrable hp1))
  have htb_cd := isCylinderContDiff_cylVRhoDelta hρ hδ hv_int
  have htb2 : IsCylinderContDiff 1 2 (witTBwd ρ δ hδ v) :=
    htb_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have htb_hess := htb2.hasCylinderWeakHessian
  have hwh_eq : (fun q ↦ cylWeakHessian 1 (witTBwd ρ δ hδ v) q i j) =ᵐ[cylinderMeasure 1 1]
      fun q ↦ cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q :=
    (htb_hess.cylWeakHessian_ae_eq zero_lt_one).mono fun q hq ↦ congrFun (congrFun hq i) j
  have hpd2_cd : IsCylinderContDiff 1 0
      (cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v))) :=
    (isCylinderContDiff_top_partialDeriv htb_cd i).of_le
      (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤)) |>.partialDeriv j
  have hpd2_int : Integrable (cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)))
      (cylinderMeasure 1 1) := hpd2_cd.integrable
  have hwd_int : Integrable (witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j))
      (cylinderMeasure 1 1) :=
    ((isCylinderContDiff_cylVRhoDelta hρ hδ hH_int).of_le bot_le).integrable
  suffices h : (fun q ↦ cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q -
      witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q) =ᵐ[cylinderMeasure 1 1] 0 by
    refine hwh_eq.trans (h.mono fun q hq ↦ sub_eq_zero.mp hq)
  refine ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero zero_lt_one (hpd2_int.sub hwd_int)
    fun φ hφ ↦ ?_
  have hφ_cd := hφ.1
  have hφ0 : IsCylinderContDiff 1 0 φ := hφ_cd.of_le bot_le
  have hφ_int : Integrable φ (cylinderMeasure 1 1) := hφ0.integrable
  have hφj_cpt : IsCylinderCompactTest 1 (cylPartialDeriv j φ) := by
    obtain ⟨hcd, ε, hε, hsupp⟩ := hφ
    refine ⟨isCylinderContDiff_top_partialDeriv hcd j, ε, hε, fun x t ht ↦ ?_⟩
    have hconst : (fun y : Euc 1 ↦ φ (y, t)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hsupp y t ht
    change partialDeriv j (fun y ↦ φ (y, t)) x = 0
    rw [hconst]; simp [partialDeriv_apply]
  have hφji0 : IsCylinderContDiff 1 0 (cylPartialDeriv i (cylPartialDeriv j φ)) :=
    (hφj_cpt.1.of_le (by exact_mod_cast (by simp : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have h1 : Integrable (fun q ↦ cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hpd2_int hφ0
  have h2 : Integrable (fun q ↦ witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q * φ q)
      (cylinderMeasure 1 1) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hwd_int hφ0
  rw [setIntegral_cylinderSet_eq_cylinder,
    show (fun q ↦ (cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q -
        witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q) * φ q) =
      fun q ↦ cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q * φ q -
        witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q * φ q by funext q; ring,
    integral_sub h1 h2]
  simp_rw [← setIntegral_cylinderSet_eq_cylinder]
  have hL1 : ∫ q in cylinderSet 1 1,
      cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q * φ q =
      - ∫ q in cylinderSet 1 1, cylGrad (witTBwd ρ δ hδ v) q i * cylPartialDeriv j φ q := by
    rw [show (fun q ↦ cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q * φ q) =
        fun q ↦ φ q * cylPartialDeriv j (cylPartialDeriv i (witTBwd ρ δ hδ v)) q by
          funext q; ring]
    linarith [htb_hess.2.2 φ hφ i j]
  have hL2 : ∫ q in cylinderSet 1 1, cylGrad (witTBwd ρ δ hδ v) q i * cylPartialDeriv j φ q =
      - ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ v q * cylPartialDeriv i (cylPartialDeriv j φ) q := by
    have hL2' := htb_hess.1.integral_mul_cylPartialDeriv hφj_cpt i
    rw [show (fun q ↦ cylGrad (witTBwd ρ δ hδ v) q i * cylPartialDeriv j φ q) =
        fun q ↦ cylPartialDeriv j φ q * cylGrad (witTBwd ρ δ hδ v) q i by funext q; ring]
    linarith [hL2']
  have hadj1 : ∫ q in cylinderSet 1 1,
      witTBwd ρ δ hδ v q * cylPartialDeriv i (cylPartialDeriv j φ) q =
      ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ (cylPartialDeriv i (cylPartialDeriv j φ)) q * v q := by
    rw [integral_mul_witTFwd_eq_left hρ hδ hφji0 hv_int]
    refine setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  have htf_cd := witTFwd_isCylinderContDiff_top hρ hδ hφ_int
  have htf_pdj : IsCylinderContDiff 1 1 (cylPartialDeriv j (witTFwd ρ δ hδ φ)) :=
    (isCylinderContDiff_top_partialDeriv htf_cd j).of_le (WithTop.coe_le_coe.mpr (by simp))
  have htf_1 : IsCylinderContDiff 1 1 (witTFwd ρ δ hδ φ) :=
    htf_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hcomm_test : witTFwd ρ δ hδ (cylPartialDeriv i (cylPartialDeriv j φ)) =
      cylPartialDeriv i (cylPartialDeriv j (witTFwd ρ δ hδ φ)) := by
    rw [← witTFwd_cylPartialDeriv_eq hρ hδ hφj_cpt i, ← witTFwd_cylPartialDeriv_eq hρ hδ hφ j]
  have hvi_w1p := memCylinderSpaceW2p_grad_coord_memCylinderSpaceW1p hp.le hv i
  have hvi_grad : (fun q ↦ cylWeakGrad 1 (fun p ↦ cylWeakGrad 1 v p i) q j) =ᵐ[cylinderMeasure 1 1]
      fun q ↦ cylWeakHessian 1 v q i j := by
    let Hi : Euc 1 × ℝ → Euc 1 := fun q ↦
      (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun k ↦ cylWeakHessian 1 v q i k)
    have hgr : HasCylinderWeakGrad 1 (fun q ↦ cylWeakGrad 1 v q i) Hi := by
      have hH_mem : MemLp Hi (ENNReal.ofReal p) (cylinderMeasure 1 1) :=
        (hessRowCLM i).comp_memLp' (hv.memLp_hessian zero_lt_one)
      refine hasCylinderWeakGrad_of_forall_partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).integrable_comp
          ((hv.memCylinderSpaceW1p.memLp_grad zero_lt_one).integrable hp1))
        (hH_mem.integrable hp1) fun ψ hψ k ↦ ?_
      simpa [Hi] using (hv.hasCylinderWeakHessian zero_lt_one).2.2 ψ hψ i k
    exact (hgr.cylWeakGrad_ae_eq zero_lt_one).mono fun q hq ↦ by simp [hq, Hi]
  have hibp1 := memCylinderSpaceW1p_integral_mul_cylPartialDeriv hp hv.memCylinderSpaceW1p htf_pdj i
  have hibp2 := memCylinderSpaceW1p_integral_mul_cylPartialDeriv hp hvi_w1p htf_1 j
  have hibp2' : ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ φ q *
      cylWeakGrad 1 (fun p ↦ cylWeakGrad 1 v p i) q j =
      ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ φ q * cylWeakHessian 1 v q i j := by
    rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder]
    exact integral_congr_ae (hvi_grad.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq])
  have hadj2 : ∫ q in cylinderSet 1 1, witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q * φ q =
      ∫ q in cylinderSet 1 1, witTFwd ρ δ hδ φ q * cylWeakHessian 1 v q i j := by
    rw [show (fun q ↦ witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q * φ q) =
        fun q ↦ φ q * witTBwd ρ δ hδ (fun q ↦ cylWeakHessian 1 v q i j) q by funext q; ring,
      ← integral_mul_witTFwd_eq_left hρ hδ hφ0 hH_int]
  rw [hL1, hL2, neg_neg, hadj1, hcomm_test]
  have hmul : ∫ q in cylinderSet 1 1,
      cylPartialDeriv i (cylPartialDeriv j (witTFwd ρ δ hδ φ)) q * v q =
      ∫ q in cylinderSet 1 1, v q * cylPartialDeriv i (cylPartialDeriv j (witTFwd ρ δ hδ φ)) q :=
    setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  rw [hmul, hibp1]
  have hmul2 : ∫ q in cylinderSet 1 1, cylPartialDeriv j (witTFwd ρ δ hδ φ) q *
      cylWeakGrad 1 v q i =
      ∫ q in cylinderSet 1 1, cylWeakGrad 1 v q i * cylPartialDeriv j (witTFwd ρ δ hδ φ) q :=
    setIntegral_congr_fun (measurableSet_cylinderSet 1 1) fun q _ ↦ mul_comm _ _
  rw [hmul2, hibp2, hibp2', neg_neg, hadj2, sub_self]

end EvolutionaryWitnessHelpers

end Papers.arxiv_2604_00681
