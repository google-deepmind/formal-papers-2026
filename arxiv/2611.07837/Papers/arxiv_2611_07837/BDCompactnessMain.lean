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

public import Papers.arxiv_2611_07837.BDCompactnessEst

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Compact Embedding `BD(Ω) ↪↪ L¹(Ω; ℝ²)` on Bounded Lipschitz Domains

Completes the axiom-free proof of the Temam–Strang / Anzellotti–Giaquinta compact embedding
`BD(Ω) ↪↪ L¹(Ω; ℝ²)` on any bounded Lipschitz domain `Ω ⊂ ℝ²`:

1. **Dilation and mollification** on a strictly star-shaped domain `IsStarShapedWrtBall U x₀ ρ`
   (`exists_smooth_approx_starShaped`): for any `w ∈ BD(U)` and `η > 0`, produces
   `w_s ∈ C^∞(ℝ²; ℝ²)` with `∫_U ‖w_s - w‖ < η`, `∫_U ‖w_s‖ ≤ 4 ∫_U ‖w‖`, and
   `∫_U ‖symmVelGrad w_s‖ ≤ 8 |Ew|(U)`.
2. **Total boundedness on star-shaped domains** (`bd_totallyBounded_of_starShaped`) via
   `smooth_temam_strang_split_vec`, `temamMain_bound_and_lipschitz`, `temamTail_L1_bound`, and
   `BoundedContinuousFunction.arzela_ascoli` on `closure U`.
3. **Finite star-shaped cover** (`exists_finite_starShaped_cover`) of any bounded Lipschitz domain
   `Ω ⊂ ℝ²` by Lipschitz boundary cylinders and interior balls.
4. **Compact embedding** (`bd_compact_embedding_L1`): every `BD(Ω)`-bounded sequence admits a
   subsequence converging strongly in `L¹(Ω; ℝ²)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Distributions ENNReal
  InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Elementary `ℝ²` and Signed-Measure Helpers -/

private lemma integral_comp_affine_R2' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R2 → E) {a : ℝ} (b : R2) :
    ∫ y : R2, f (a • y + b) = a⁻¹ ^ 2 • ∫ z : R2, f z := by
  have h1 : ∫ y : R2, f (a • y + b) = ∫ y : R2, f (b + a • y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [add_comm])
  have hsm := MeasureTheory.Measure.integral_comp_smul volume (fun z : R2 ↦ f (b + z)) a
  have hfin : Module.finrank ℝ R2 = 2 := by simp [R2]
  rw [hfin, ← inv_pow, abs_of_nonneg (sq_nonneg a⁻¹)] at hsm
  rw [h1, hsm, integral_add_left_eq_self f b]

private lemma integrable_comp_affine_R2 {E : Type*} [NormedAddCommGroup E]
    {f : R2 → E} (hf : Integrable f volume) {a : ℝ} (ha : a ≠ 0) (b : R2) :
    Integrable (fun y : R2 ↦ f (a • y + b)) volume := by
  have hadd : Integrable (fun z : R2 ↦ f (b + z)) volume := hf.comp_add_left b
  have hsm : Integrable (fun y : R2 ↦ f (b + a • y)) volume :=
    (MeasureTheory.integrable_comp_smul_iff volume (fun z ↦ f (b + z)) ha).mpr hadd
  exact hsm.congr (ae_of_all _ fun y ↦ by dsimp only; rw [add_comm])

private lemma norm_frobenius_le_sum_abs (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ≤ ∑ j : Fin 2, ∑ k : Fin 2, |A j k| := by
  have hsq : ‖A‖ ^ 2 ≤ (∑ j : Fin 2, ∑ k : Fin 2, |A j k|) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hnn : 0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, ‖A p q‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by positivity
    rw [Real.sq_sqrt hnn]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two]
    nlinarith [abs_nonneg (A 0 0), abs_nonneg (A 0 1), abs_nonneg (A 1 0), abs_nonneg (A 1 1)]
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma abs_integral_signed_le_variation {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : σ.Integrable f) :
    |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]| ≤ ∫ x, f x ∂σ.variation := by
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hf]
  have hf' : Integrable f σ.totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation]; exact hf
  have hpos_int : Integrable f σ.toJordanDecomposition.posPart :=
    hf'.mono_measure (Measure.le_add_right le_rfl)
  have hneg_int : Integrable f σ.toJordanDecomposition.negPart :=
    hf'.mono_measure (Measure.le_add_left le_rfl)
  have h1 : 0 ≤ ∫ x, f x ∂σ.toJordanDecomposition.posPart := integral_nonneg hf_nn
  have h2 : 0 ≤ ∫ x, f x ∂σ.toJordanDecomposition.negPart := integral_nonneg hf_nn
  have hsum : ∫ x, f x ∂σ.variation =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart +
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
      integral_add_measure hpos_int hneg_int]
  rw [hsum, abs_le]
  constructor <;> linarith

private lemma abs_integral_matrixEntry_le_variation {α : Type*} [MeasurableSpace α]
    (μ : VectorMeasure α (Matrix (Fin 2) (Fin 2) ℝ)) (j k : Fin 2)
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : Integrable f μ.variation) :
    |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.matrixEntry j k]| ≤ ∫ x, f x ∂μ.variation := by
  have hle : (μ.matrixEntry j k).variation ≤ μ.variation :=
    VectorMeasure.variation_matrixEntry_le μ j k
  have hfσ : (μ.matrixEntry j k).Integrable f := hf.mono_measure hle
  calc |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.matrixEntry j k]|
      ≤ ∫ x, f x ∂(μ.matrixEntry j k).variation := abs_integral_signed_le_variation _ hf_nn hfσ
    _ ≤ ∫ x, f x ∂μ.variation := integral_mono_measure hle (ae_of_all _ hf_nn) hf

/-! ### 2. Dilation and Mollification on Star-Shaped Domains -/

private def stdBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : R2) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma stdBump_normed_symm (δ : ℝ) (hδ : 0 < δ) (x : R2) :
    (stdBump δ hδ).normed volume (-x) = (stdBump δ hδ).normed volume x :=
  (stdBump δ hδ).normed_neg x

private lemma fderiv_conv_coord_eq {φ : R2 → ℝ} {g : R2 → R2}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (hg : Integrable g volume) (x : R2) (a b' : Fin 2) :
    fderiv ℝ (fun u ↦ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) u a) x
        (EuclideanSpace.single b' 1) =
      ∫ z : R2, fderiv ℝ φ (x - z) (EuclideanSpace.single b' 1) * g z a := by
  let e : R2 := EuclideanSpace.single b' 1
  let ws : R2 → R2 := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hws_cd : ContDiff ℝ ∞ ws :=
    hφ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd hg.locallyIntegrable
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hwa_fd : HasFDerivAt (fun u : R2 ↦ ws u a)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ ws x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x
      (hws_cd.differentiable (by simp) x).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ ws (x + t • e) a)
      (fderiv ℝ (fun u ↦ ws u a) x e) 0 := by
    have hwa_fd' : HasFDerivAt (fun u : R2 ↦ ws u a)
        ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ ws x)) (x + (0 : ℝ) • e) := by
      simpa using hwa_fd
    have hcomp := hwa_fd'.comp_hasDerivAt (0 : ℝ) hline
    have hval : ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ ws x)) e =
        fderiv ℝ (fun u ↦ ws u a) x e := by rw [← hwa_fd.fderiv]
    rw [hval] at hcomp
    exact hcomp
  have hrewrite : ∀ t : ℝ, ws (x + t • e) a = ∫ z : R2, φ (x + t • e - z) * g z a := by
    intro t
    have hswap : ws (x + t • e) = ∫ z : R2, φ (x + t • e - z) • g z := by
      dsimp only [ws]
      rw [MeasureTheory.convolution_eq_swap]
      rfl
    rw [hswap]
    have hφ_int : Integrable (fun z : R2 ↦ φ (x + t • e - z) • g z) volume := by
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
      refine (hg.norm.const_mul (max M 0)).mono'
        (((hφ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
          hg.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
    have hc := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) a) hφ_int
    simpa [smul_eq_mul] using hc.symm
  obtain ⟨B, hB⟩ :=
    (hφ_cpt.fderiv ℝ).exists_bound_of_continuous (hφ_cd.continuous_fderiv (by simp))
  have he_norm : ‖e‖ = 1 := by simp [e]
  let F : ℝ → R2 → ℝ := fun t z ↦ φ (x + t • e - z) * g z a
  let F' : ℝ → R2 → ℝ := fun t z ↦ fderiv ℝ φ (x + t • e - z) e * g z a
  have hga_int : Integrable (fun z : R2 ↦ g z a) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp hg
  have hF_meas : ∀ᶠ t : ℝ in nhds 0, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      ((hφ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hga_int.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
    refine (hga_int.norm.const_mul (max M 0)).mono'
      (((hφ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hga_int.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (((hφ_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const).aestronglyMeasurable.mul hga_int.aestronglyMeasurable
  have hbound : ∀ᵐ z : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F' t z‖ ≤ max B 0 * ‖g z a‖ := ae_of_all _ fun z t _ ↦ by
    dsimp only [F']
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖fderiv ℝ φ (x + t • e - z) e‖
        ≤ ‖fderiv ℝ φ (x + t • e - z)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ φ (x + t • e - z)‖ := by rw [he_norm, mul_one]
      _ ≤ max B 0 := (hB _).trans (le_max_left B 0)
  have hdiff : ∀ᵐ z : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F s z) (F' t z) t := ae_of_all _ fun z t _ ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ x + s • e - z) e t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add x).sub_const z
    have hd :=
      (hφ_cd.differentiable (by simp) (x + t • e - z)).hasFDerivAt.comp_hasDerivAt t hinner
    simpa [F, F'] using hd.mul_const (g z a)
  have h2 : HasDerivAt (fun t : ℝ ↦ ∫ z : R2, F t z) (∫ z : R2, F' 0 z) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      hF_meas hF_int hF'_meas hbound (hga_int.norm.const_mul (max B 0)) hdiff).2
  have h1' : HasDerivAt (fun t : ℝ ↦ ∫ z : R2, F t z) (fderiv ℝ (fun u ↦ ws u a) x e) 0 := by
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hrewrite t).symm)
  simpa [F'] using h1'.unique h2

private lemma integral_symmVelGrad_mollify_dil_le {U : Set R2} {x₀ : R2} {ρ lam δ : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ)
    (hlam_ge : (1 / 2 : ℝ) ≤ lam) (hlam_lt : lam < 1)
    (hδ_pos : 0 < δ) (hδ_lt_star : δ < (1 - lam) * (ρ / 2))
    {w : R2 → R2}
    {Ew : VectorMeasure (⟨U, hU.isOpen⟩ : Opens R2) (Matrix (Fin 2) (Fin 2) ℝ)}
    (hw : HasSymmDeriv ⟨U, hU.isOpen⟩ w Ew) :
    let b : ContDiffBump (0 : R2) := stdBump δ hδ_pos
    let φ : R2 → ℝ := b.normed volume
    let w0 : R2 → R2 := U.indicator w
    let dil : (R2 → R2) → (R2 → R2) := fun f z ↦ f (x₀ + lam • (z - x₀))
    let ws : R2 → R2 := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil w0)
    ∫ x in U, ‖symmVelGrad ws x‖ ≤ 8 * (Ew.variation Set.univ).toReal := by
  intro b φ w0 dil ws
  let Uo : Opens R2 := ⟨U, hU.isOpen⟩
  have hU_meas : MeasurableSet U := hU.isOpen.measurableSet
  have hw_int : IntegrableOn w U volume := (hasSymmDeriv_def.mp hw).1
  have hw0_int : Integrable w0 volume := hw_int.integrable_indicator hU_meas
  have hlam_pos : 0 < lam := by linarith
  have hvolU_lt : volume U < (⊤ : ℝ≥0∞) := hU.isBounded.measure_lt_top
  have hφ_cd : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hφ_cpt : HasCompactSupport φ := b.hasCompactSupport_normed
  have hφ_nn : ∀ u : R2, 0 ≤ φ u := b.nonneg_normed
  have hφ_int : ∫ u : R2, φ u = 1 := b.integral_normed
  have hφ_int_m : Integrable φ volume := b.integrable_normed
  have hφ_supp : ∀ u : R2, ‖u‖ > δ → φ u = 0 := fun u hu ↦ by
    by_contra hne
    have hmem : u ∈ Function.support φ := hne
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    change ‖u‖ < δ at hmem; linarith
  have hdw_int : Integrable (dil w0) volume := by
    have : dil w0 = fun z ↦ w0 (lam • z + (x₀ - lam • x₀)) :=
      funext fun z ↦ congrArg w0 (by module)
    rw [this]; exact integrable_comp_affine_R2 hw0_int hlam_pos.ne' (x₀ - lam • x₀)
  have hws_cd : ContDiff ℝ ∞ ws :=
    hφ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd hdw_int.locallyIntegrable
  let K : R2 → R2 → ℝ := fun x y ↦ lam⁻¹ ^ 2 * φ (x - (x₀ + lam⁻¹ • (y - x₀)))
  have hK_nn : ∀ x y, 0 ≤ K x y := fun x y ↦ mul_nonneg (sq_nonneg _) (hφ_nn _)
  have hK_cd : ∀ x : R2, ContDiff ℝ ∞ (K x) := fun x ↦
    contDiff_const.mul (hφ_cd.comp (contDiff_const.sub
      (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul lam⁻¹))))
  have hK_supp : ∀ x ∈ U, tsupport (K x) ⊆ U := by
    intro x hx y hy
    have hmem : y ∈ Metric.closedBall (x₀ + lam • (x - x₀)) (lam * δ) := by
      have h1 : x - (x₀ + lam⁻¹ • (y - x₀)) ∈ Metric.closedBall (0 : R2) δ := by
        have : tsupport (K x) ⊆ (fun y ↦ x - (x₀ + lam⁻¹ • (y - x₀))) ⁻¹' tsupport φ :=
          closure_minimal (fun z hz ↦ subset_tsupport φ (by
            intro h0; exact hz (by simp [K, h0])))
            (hφ_cpt.isClosed.preimage (continuous_const.sub
              (continuous_const.add ((continuous_id.sub continuous_const).const_smul lam⁻¹))))
        rw [show δ = b.rOut from rfl, ← b.tsupport_normed_eq (μ := volume)]
        exact this hy
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : y - (x₀ + lam • (x - x₀)) = (-lam) • (x - (x₀ + lam⁻¹ • (y - x₀))) := by
        conv_rhs => rw [neg_smul, smul_sub, smul_add, smul_inv_smul₀ hlam_pos.ne']
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam_pos.le]
      exact mul_le_mul_of_nonneg_left h1 hlam_pos.le
    have hball := ball_subset_starShaped_combo hU hx
      (Metric.mem_closedBall_self (by linarith [hU.pos_radius]))
      (by linarith : 0 < 1 - lam) (by linarith : 1 - lam ≤ 1)
    have hctr : (1 - lam) • x₀ + (1 - (1 - lam)) • x = x₀ + lam • (x - x₀) := by module
    rw [hctr] at hball
    exact hball (Metric.closedBall_subset_ball (by nlinarith [hδ_lt_star, hlam_lt]) hmem)
  have hK_cpt : ∀ x : R2, HasCompactSupport (K x) := fun x ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x₀ + lam • (x - x₀)) (lam * δ)) fun y hy ↦ ?_
    have hne : φ (x - (x₀ + lam⁻¹ • (y - x₀))) ≠ 0 := fun h0 ↦ hy (by simp [K, h0])
    have hlt : ‖x - (x₀ + lam⁻¹ • (y - x₀))‖ ≤ δ := by
      by_contra hgt; push Not at hgt; exact hne (hφ_supp _ hgt)
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y - (x₀ + lam • (x - x₀)) = (-lam) • (x - (x₀ + lam⁻¹ • (y - x₀))) := by
      conv_rhs => rw [neg_smul, smul_sub, smul_add, smul_inv_smul₀ hlam_pos.ne']
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam_pos.le]
    exact mul_le_mul_of_nonneg_left hlt hlam_pos.le
  -- Pointwise identity: `symmVelGrad ws x j k = lam * ∫ᵛ y : Uo, K x y ∂[mul; Ew.matrixEntry j k]`.
  have hE_eq : ∀ x ∈ U, ∀ j k : Fin 2,
      symmVelGrad ws x j k =
        lam * ∫ᵛ y : Uo, K x y ∂[ContinuousLinearMap.mul ℝ ℝ; Ew.matrixEntry j k] := by
    intro x hx j k
    let Ktf : 𝓓(Uo, ℝ) := ⟨K x, hK_cd x, hK_cpt x, hK_supp x hx⟩
    have hpd_ws : ∀ a b' : Fin 2,
        fderiv ℝ (fun u ↦ ws u a) x (EuclideanSpace.single b' 1) =
          -lam * ∫ y in U, w y a * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1) := by
      intro a b'
      have hdir : fderiv ℝ (fun u ↦ ws u a) x (EuclideanSpace.single b' 1) =
          ∫ z : R2, (fderiv ℝ φ (x - z) (EuclideanSpace.single b' 1)) * dil w0 z a :=
        fderiv_conv_coord_eq hφ_cd hφ_cpt hdw_int x a b'
      have hcov : ∫ z : R2, (fderiv ℝ φ (x - z) (EuclideanSpace.single b' 1)) * dil w0 z a =
          lam⁻¹ ^ 2 * ∫ y : R2,
            (fderiv ℝ φ (x - (x₀ + lam⁻¹ • (y - x₀))) (EuclideanSpace.single b' 1)) * w0 y a := by
        let F : R2 → ℝ := fun y ↦
          (fderiv ℝ φ (x - (x₀ + lam⁻¹ • (y - x₀))) (EuclideanSpace.single b' 1)) * w0 y a
        have hrew : (fun z : R2 ↦ (fderiv ℝ φ (x - z) (EuclideanSpace.single b' 1)) * dil w0 z a) =
            fun z ↦ F (lam • z + (x₀ - lam • x₀)) := by
          ext z; dsimp only [F, dil]
          have hz : x₀ + lam⁻¹ • ((lam • z + (x₀ - lam • x₀)) - x₀) = z := by
            have : (lam • z + (x₀ - lam • x₀)) - x₀ = lam • (z - x₀) := by module
            rw [this, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]; abel
          have hz2 : lam • z + (x₀ - lam • x₀) = x₀ + lam • (z - x₀) := by module
          rw [hz, hz2]
        rw [hrew, integral_comp_affine_R2' F (x₀ - lam • x₀), smul_eq_mul]
      have hld_K : ∀ y : R2,
          lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1) =
            -(lam⁻¹ ^ 3) *
              fderiv ℝ φ (x - (x₀ + lam⁻¹ • (y - x₀))) (EuclideanSpace.single b' 1) := by
        intro y
        have hdiff_K : DifferentiableAt ℝ (K x) y := (hK_cd x).differentiable (by simp) y
        rw [show (Ktf : R2 → ℝ) = K x from rfl, hdiff_K.lineDeriv_eq_fderiv]
        have haff : HasFDerivAt (fun y : R2 ↦ x - (x₀ + lam⁻¹ • (y - x₀)))
            ((-lam⁻¹) • ContinuousLinearMap.id ℝ R2) y := by
          have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀).const_smul lam⁻¹
          have h2 := h1.const_add x₀
          simpa [neg_smul] using h2.const_sub x
        have hcomp := ((hφ_cd.differentiable (by simp) _).hasFDerivAt.comp y haff).const_mul
          (lam⁻¹ ^ 2)
        have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single b' 1)) hcomp.fderiv
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, map_smul] at this
        change fderiv ℝ (fun y ↦ lam⁻¹ ^ 2 * (φ ∘ fun y ↦ x - (x₀ + lam⁻¹ • (y - x₀))) y) y
          (EuclideanSpace.single b' 1) = _
        rw [this]; ring
      rw [hdir, hcov]
      have hU_eq : ∫ y : R2,
            (fderiv ℝ φ (x - (x₀ + lam⁻¹ • (y - x₀))) (EuclideanSpace.single b' 1)) * w0 y a =
          ∫ y in U,
            (fderiv ℝ φ (x - (x₀ + lam⁻¹ • (y - x₀))) (EuclideanSpace.single b' 1)) * w y a :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [w0, hy]).symm.trans
          (setIntegral_congr_fun hU_meas fun y hy ↦ by simp [w0, Set.indicator_of_mem hy])
      rw [hU_eq, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun hU_meas fun y _ ↦ ?_
      rw [hld_K y]; field_simp [hlam_pos.ne']
    have hfd_p : ∀ a b' : Fin 2,
        (fderiv ℝ ws x (EuclideanSpace.single b' 1)) a =
          fderiv ℝ (fun u ↦ ws u a) x (EuclideanSpace.single b' 1) := fun a b' ↦ by
      have hd := hws_cd.differentiable (by simp) x
      have hcmp := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) a) ∘ ws) x
        (EuclideanSpace.single b' 1)
      rw [hcmp]; rfl
    rw [symmVelGrad_apply, fderivMatrix_apply, fderivMatrix_apply, hfd_p j k, hfd_p k j,
      hpd_ws j k, hpd_ws k j]
    have hsd := (hasSymmDeriv_iff_testFunction.mp hw).2.2 Ktf j k
    have hint_w_ld : ∀ a b' : Fin 2, IntegrableOn
        (fun y ↦ w y a * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1))
        U volume := fun a b' ↦ by
      obtain ⟨B, hB⟩ := (Ktf.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
        (Ktf.contDiff.continuous_fderiv (by simp))
      have he1 : ‖(EuclideanSpace.single b' (1 : ℝ) : R2)‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        fin_cases b' <;> simp
      have hld_c : Continuous (fun y : R2 ↦
          lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1)) := by
        have heq : (fun y : R2 ↦ lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1)) =
            fun y ↦ fderiv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1) :=
          funext fun y ↦ (Ktf.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
        rw [heq]
        exact (Ktf.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      have hm1 : AEStronglyMeasurable (fun y : R2 ↦ w y a) (volume.restrict U) :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_aestronglyMeasurable
          hw_int.aestronglyMeasurable
      refine (hw_int.norm.const_mul (max B 0)).mono' (hm1.mul hld_c.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hwa : |w y a| ≤ ‖w y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w y) a
      have hld_bd : |lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1)| ≤ max B 0 := by
        rw [(Ktf.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv]
        calc |fderiv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1)|
            = ‖fderiv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1)‖ := by
                simp [Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ (Ktf : R2 → ℝ) y‖ * ‖(EuclideanSpace.single b' (1 : ℝ) : R2)‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (Ktf : R2 → ℝ) y‖ := by rw [he1, mul_one]
          _ ≤ max B 0 := (hB y).trans (le_max_left B 0)
      calc |w y a| * |lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single b' 1)|
          ≤ ‖w y‖ * max B 0 := mul_le_mul hwa hld_bd (abs_nonneg _) (norm_nonneg _)
        _ = max B 0 * ‖w y‖ := mul_comm _ _
    have hrew : (1 / 2 : ℝ) *
        (-lam * (∫ y in U, w y j * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single k 1)) +
          -lam * (∫ y in U, w y k * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single j 1))) =
        -lam * ((1 / 2 : ℝ) *
          ∫ y in U, (w y j * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single k 1) +
            w y k * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single j 1))) := by
      rw [integral_add (hint_w_ld j k) (hint_w_ld k j)]
      ring
    rw [hrew]
    have hsd' : (1 / 2 : ℝ) *
        ∫ y in U, (w y j * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single k 1) +
          w y k * lineDeriv ℝ (Ktf : R2 → ℝ) y (EuclideanSpace.single j 1)) =
        -∫ᵛ y : Uo, K x y ∂[ContinuousLinearMap.mul ℝ ℝ; Ew.matrixEntry j k] := hsd
    rw [hsd']; ring
  have hK_int_var : ∀ x : R2, Integrable (fun y : Uo ↦ K x y) Ew.variation := fun x ↦ by
    obtain ⟨B, hB⟩ := (hK_cpt x).exists_bound_of_continuous (hK_cd x).continuous
    have : IsFiniteMeasure Ew.variation := VectorMeasure.isFiniteMeasure_variation_matrix Ew
    exact (integrable_const (max B 0)).mono'
      ((hK_cd x).continuous.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (hB y.1).trans (le_max_left B 0))
  have hK_bd_var : ∀ x ∈ U, ‖symmVelGrad ws x‖ ≤
      4 * lam * ∫ y : Uo, K x y ∂Ew.variation := by
    intro x hx
    have hjk : ∀ j k : Fin 2, |symmVelGrad ws x j k| ≤
        lam * ∫ y : Uo, K x y ∂Ew.variation := fun j k ↦ by
      rw [hE_eq x hx j k, abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_matrixEntry_le_variation Ew j k (fun y ↦ hK_nn x y.1) (hK_int_var x))
        hlam_pos.le
    calc ‖symmVelGrad ws x‖ ≤ ∑ j : Fin 2, ∑ k : Fin 2, |symmVelGrad ws x j k| :=
          norm_frobenius_le_sum_abs _
      _ ≤ 4 * lam * ∫ y : Uo, K x y ∂Ew.variation := by
          simp only [Fin.sum_univ_two]; linarith [hjk 0 0, hjk 0 1, hjk 1 0, hjk 1 1]
  have : IsFiniteMeasure Ew.variation := VectorMeasure.isFiniteMeasure_variation_matrix Ew
  have hK_cont : Continuous (fun p : R2 × Uo ↦ K p.1 p.2.1) :=
    continuous_const.mul (hφ_cd.continuous.comp (continuous_fst.sub
      (continuous_const.add (((continuous_subtype_val.comp continuous_snd).sub
        continuous_const).const_smul lam⁻¹))))
  have htonelli : ∫ x in U, (∫ y : Uo, K x y ∂Ew.variation) ≤
      lam⁻¹ ^ 2 * (Ew.variation Set.univ).toReal := by
    have hlint : ∫⁻ x in U, ∫⁻ y : Uo, ENNReal.ofReal (K x y) ∂Ew.variation ≤
        ENNReal.ofReal (lam⁻¹ ^ 2 * (Ew.variation Set.univ).toReal) := by
      have hm : AEMeasurable (fun p : R2 × Uo ↦ ENNReal.ofReal (K p.1 p.2.1))
          ((volume.restrict U).prod Ew.variation) :=
        (ENNReal.measurable_ofReal.comp hK_cont.measurable).aemeasurable
      rw [lintegral_lintegral_swap hm]
      have hinner : ∀ y : Uo, ∫⁻ x in U, ENNReal.ofReal (K x y) ≤ ENNReal.ofReal (lam⁻¹ ^ 2) := by
        intro y
        calc ∫⁻ x in U, ENNReal.ofReal (K x y)
            ≤ ∫⁻ x : R2, ENNReal.ofReal (K x y) := setLIntegral_le_lintegral U _
          _ = ENNReal.ofReal (∫ x : R2, K x y) := by
              refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x ↦ hK_nn x y.1)).symm
              exact (hφ_int_m.comp_sub_right (x₀ + lam⁻¹ • (y.1 - x₀))).const_mul (lam⁻¹ ^ 2)
          _ = ENNReal.ofReal (lam⁻¹ ^ 2) := by
              congr 1; dsimp only [K]
              rw [integral_const_mul, integral_sub_right_eq_self φ _, hφ_int, mul_one]
      calc ∫⁻ y : Uo, (∫⁻ x in U, ENNReal.ofReal (K x y)) ∂Ew.variation
          ≤ ∫⁻ _ : Uo, ENNReal.ofReal (lam⁻¹ ^ 2) ∂Ew.variation := lintegral_mono hinner
        _ = ENNReal.ofReal (lam⁻¹ ^ 2) * Ew.variation Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal (lam⁻¹ ^ 2 * (Ew.variation Set.univ).toReal) := by
            rw [ENNReal.ofReal_mul (sq_nonneg _),
              ENNReal.ofReal_toReal (measure_lt_top Ew.variation Set.univ).ne]
    have hprod_int : Integrable (fun x : R2 ↦ ∫ y : Uo, K x y ∂Ew.variation)
        (volume.restrict U) := by
      obtain ⟨B, hB⟩ := (hφ_cpt.exists_bound_of_continuous hφ_cd.continuous)
      have hK_ub : ∀ x y, K x y ≤ lam⁻¹ ^ 2 * max B 0 := fun x y ↦
        mul_le_mul_of_nonneg_left
          ((by simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)] using hB _ : φ _ ≤ B).trans
            (le_max_left B 0)) (sq_nonneg _)
      have hcont_Kx : Continuous (fun x : R2 ↦ ∫ y : Uo, K x y ∂Ew.variation) :=
        continuous_of_dominated (bound := fun _ ↦ lam⁻¹ ^ 2 * max B 0)
          (fun x ↦ ((hK_cd x).continuous.comp continuous_subtype_val).aestronglyMeasurable)
          (fun x ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (hK_nn x y.1)]; exact hK_ub x y.1)
          (integrable_const _)
          (ae_of_all _ fun y ↦
            continuous_const.mul (hφ_cd.continuous.comp (continuous_id.sub continuous_const)))
      refine (integrableOn_const (C := lam⁻¹ ^ 2 * max B 0 * (Ew.variation Set.univ).toReal)
        hvolU_lt.ne).mono' hcont_Kx.aestronglyMeasurable
        (ae_restrict_of_forall_mem hU_meas fun x _ ↦ ?_)
      have hnn_int : 0 ≤ ∫ y : Uo, K x y ∂Ew.variation :=
        integral_nonneg (μ := Ew.variation) fun y ↦ hK_nn x y.1
      rw [Real.norm_of_nonneg hnn_int]
      calc ∫ y : Uo, K x y ∂Ew.variation
          ≤ ∫ _ : Uo, lam⁻¹ ^ 2 * max B 0 ∂Ew.variation :=
            integral_mono (hK_int_var x) (integrable_const _) (fun y ↦ hK_ub x y.1)
        _ = lam⁻¹ ^ 2 * max B 0 * (Ew.variation Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
    have hofR : ENNReal.ofReal (∫ x in U, ∫ y : Uo, K x y ∂Ew.variation) =
        ∫⁻ x in U, ∫⁻ y : Uo, ENNReal.ofReal (K x y) ∂Ew.variation := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod_int
        (ae_of_all _ fun x ↦ integral_nonneg (μ := Ew.variation) fun y ↦ hK_nn x y.1)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact ofReal_integral_eq_lintegral_ofReal (hK_int_var x)
        (ae_of_all _ fun y ↦ hK_nn x y.1)
    have hrhs_nn : 0 ≤ lam⁻¹ ^ 2 * (Ew.variation Set.univ).toReal :=
      mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (hofR ▸ hlint)
  have hE_ws_int : IntegrableOn (fun x : R2 ↦ ‖symmVelGrad ws x‖) U volume := by
    have hE_cont : Continuous (fun z : R2 ↦ ‖symmVelGrad ws z‖) := by
      have hcomp_cd : ∀ p : Fin 2, ContDiff ℝ ∞ (fun u : R2 ↦ ws u p) := fun p ↦
        (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff (n := ∞) |>.comp hws_cd
      have hE_e : ∀ a b' : Fin 2, Continuous (fun z ↦ symmVelGrad ws z a b') := fun a b' ↦ by
        have heq : (fun z ↦ symmVelGrad ws z a b') = fun z ↦
            (1 / 2 : ℝ) * (fderiv ℝ (fun u ↦ ws u a) z (EuclideanSpace.single b' 1) +
              fderiv ℝ (fun u ↦ ws u b') z (EuclideanSpace.single a 1)) := by
          ext z; rw [symmVelGrad_apply, fderivMatrix_apply, fderivMatrix_apply]
          have h1 : ∀ p q : Fin 2, (fderiv ℝ ws z (EuclideanSpace.single q 1)) p =
              fderiv ℝ (fun u ↦ ws u p) z (EuclideanSpace.single q 1) := fun p q ↦ by
            have hd := hws_cd.differentiable (by simp) z
            have hc := ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
            change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) p) ∘ ws) z
              (EuclideanSpace.single q 1)
            rw [hc]; rfl
          rw [h1 a b', h1 b' a]
        rw [heq]
        exact continuous_const.mul
          ((((hcomp_cd a).continuous_fderiv (by simp)).clm_apply continuous_const).add
            (((hcomp_cd b').continuous_fderiv (by simp)).clm_apply continuous_const))
      have hsq : (fun z : R2 ↦ ‖symmVelGrad ws z‖) =
          fun z ↦ Real.sqrt (∑ p : Fin 2, ∑ q : Fin 2, symmVelGrad ws z p q ^ 2) := by
        ext z; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        simp [Real.norm_eq_abs]
      rw [hsq]; simp only [Fin.sum_univ_two]
      exact ((((hE_e 0 0).pow 2).add ((hE_e 0 1).pow 2)).add
        (((hE_e 1 0).pow 2).add ((hE_e 1 1).pow 2))).sqrt
    exact (hE_cont.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
      subset_closure
  have hRHS_int : IntegrableOn (fun x : R2 ↦ 4 * lam * ∫ y : Uo, K x y ∂Ew.variation) U volume := by
    obtain ⟨B, hB⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
    have hK_ub : ∀ x y, K x y ≤ lam⁻¹ ^ 2 * max B 0 := fun x y ↦
      mul_le_mul_of_nonneg_left
        ((by simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)] using hB _ : φ _ ≤ B).trans
          (le_max_left B 0)) (sq_nonneg _)
    have hcont_Kx : Continuous (fun x : R2 ↦ ∫ y : Uo, K x y ∂Ew.variation) :=
      continuous_of_dominated (bound := fun _ ↦ lam⁻¹ ^ 2 * max B 0)
        (fun x ↦ ((hK_cd x).continuous.comp continuous_subtype_val).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (hK_nn x y.1)]; exact hK_ub x y.1)
        (integrable_const _)
        (ae_of_all _ fun y ↦
          continuous_const.mul (hφ_cd.continuous.comp (continuous_id.sub continuous_const)))
    refine (integrableOn_const
      (C := 4 * lam * (lam⁻¹ ^ 2 * max B 0 * (Ew.variation Set.univ).toReal)) hvolU_lt.ne).mono'
      (continuous_const.mul hcont_Kx).aestronglyMeasurable
      (ae_restrict_of_forall_mem hU_meas fun x _ ↦ ?_)
    have hnn_int : 0 ≤ ∫ y : Uo, K x y ∂Ew.variation :=
      integral_nonneg (μ := Ew.variation) fun y ↦ hK_nn x y.1
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hnn_int)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc ∫ y : Uo, K x y ∂Ew.variation
        ≤ ∫ _ : Uo, lam⁻¹ ^ 2 * max B 0 ∂Ew.variation :=
          integral_mono (hK_int_var x) (integrable_const _) (fun y ↦ hK_ub x y.1)
      _ = lam⁻¹ ^ 2 * max B 0 * (Ew.variation Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
  calc ∫ x in U, ‖symmVelGrad ws x‖
      ≤ ∫ x in U, 4 * lam * ∫ y : Uo, K x y ∂Ew.variation :=
        setIntegral_mono_on hE_ws_int hRHS_int hU_meas hK_bd_var
    _ = 4 * lam * ∫ x in U, ∫ y : Uo, K x y ∂Ew.variation := integral_const_mul _ _
    _ ≤ 4 * lam * (lam⁻¹ ^ 2 * (Ew.variation Set.univ).toReal) :=
        mul_le_mul_of_nonneg_left htonelli (by positivity)
    _ = 4 * lam⁻¹ * (Ew.variation Set.univ).toReal := by field_simp [hlam_pos.ne']
    _ ≤ 8 * (Ew.variation Set.univ).toReal := by
        have h1 : lam⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlam_ge
          norm_num at this; exact this
        nlinarith [ENNReal.toReal_nonneg (a := Ew.variation Set.univ)]

/-- For `w ∈ BD(U)` on a strictly star-shaped domain `IsStarShapedWrtBall U x₀ ρ` and any `η > 0`,
there exists a smooth vector field `w_s ∈ C^∞(ℝ²; ℝ²)` such that
`∫_U ‖w_s - w‖ < η`, `∫_U ‖w_s‖ ≤ 4 ∫_U ‖w‖`, and `∫_U ‖symmVelGrad w_s‖ ≤ 8 |Ew|(U)`. -/
theorem exists_smooth_approx_starShaped {U : Set R2} {x₀ : R2} {ρ : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) {w : R2 → R2}
    {Ew : VectorMeasure (⟨U, hU.isOpen⟩ : Opens R2) (Matrix (Fin 2) (Fin 2) ℝ)}
    (hw : HasSymmDeriv ⟨U, hU.isOpen⟩ w Ew) {η : ℝ} (hη : 0 < η) :
    ∃ ws : R2 → R2, ContDiff ℝ ∞ ws ∧
      (∫ x in U, ‖ws x - w x‖) < η ∧
      (∫ x in U, ‖ws x‖) ≤ 4 * (∫ x in U, ‖w x‖) ∧
      (∫ x in U, ‖symmVelGrad ws x‖) ≤ 8 * (Ew.variation Set.univ).toReal := by
  let Uo : Opens R2 := ⟨U, hU.isOpen⟩
  have hU_meas : MeasurableSet U := hU.isOpen.measurableSet
  have hw_int : IntegrableOn w U volume := (hasSymmDeriv_def.mp hw).1
  let w0 : R2 → R2 := U.indicator w
  have hw0_int : Integrable w0 volume := hw_int.integrable_indicator hU_meas
  -- Step 1: pick a compactly supported continuous approximation `g` of `w0` in `L¹(ℝ²)`.
  obtain ⟨g, hg_cpt, hg_L1, hg_cont, hg_int⟩ :=
    hw0_int.exists_hasCompactSupport_integral_sub_le (ε := η / 12) (by linarith)
  -- Step 2: choose dilation `lam ∈ [1/2, 1)` so `∫_U ‖g(x₀ + lam(x - x₀)) - g x‖ < η / 4`.
  have hg_uc : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
  obtain ⟨R_U, hRU_sub⟩ := hU.isBounded.subset_closedBall x₀
  let R_U' : ℝ := max R_U 0 + 1
  have hRU'_pos : 0 < R_U' := by positivity
  have hvolU_lt : volume U < (⊤ : ℝ≥0∞) := hU.isBounded.measure_lt_top
  let volU : ℝ := volume.real U
  have hvolU_nn : 0 ≤ volU := ENNReal.toReal_nonneg
  let tol : ℝ := η / (8 * (volU + 1))
  have htol_pos : 0 < tol := by positivity
  obtain ⟨σ, hσ_pos, hσ_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc tol htol_pos
  let lam : ℝ := max (1 / 2) (1 - σ / (2 * R_U'))
  have hlam_ge : (1 / 2 : ℝ) ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hlam_lt : lam < 1 := by
    refine max_lt (by norm_num) ?_
    have : 0 < σ / (2 * R_U') := by positivity
    linarith
  have hlam_close : 1 - lam ≤ σ / (2 * R_U') := by
    have := le_max_right (1 / 2 : ℝ) (1 - σ / (2 * R_U'))
    linarith
  let dil : (R2 → R2) → (R2 → R2) := fun f z ↦ f (x₀ + lam • (z - x₀))
  have hgl_diff : ∀ x ∈ U, ‖dil g x - g x‖ ≤ tol := by
    intro x hx
    have hx_bd : ‖x - x₀‖ ≤ R_U' :=
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hRU_sub hx) : ‖x - x₀‖ ≤ R_U).trans
        (by dsimp only [R_U']; linarith [le_max_left R_U 0])
    have hdist : dist (x₀ + lam • (x - x₀)) x < σ := by
      rw [dist_eq_norm]
      have hsub : x₀ + lam • (x - x₀) - x = -(1 - lam) • (x - x₀) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      calc (1 - lam) * ‖x - x₀‖ ≤ (σ / (2 * R_U')) * R_U' :=
            mul_le_mul hlam_close hx_bd (norm_nonneg _) (by positivity)
        _ = σ / 2 := by field_simp
        _ < σ := by linarith
    exact (hσ_uc hdist).le
  -- Step 3: choose mollifier radius `δ ∈ (0, (1 - lam) * (ρ / 2))` so
  -- `‖ρ_δ ⋆ dil g - dil g‖ ≤ tol` everywhere on `ℝ²`.
  have hgl_uc : UniformContinuous (dil g) := by
    have hdil_lip : LipschitzWith (Real.toNNReal lam) (fun z : R2 ↦ x₀ + lam • (z - x₀)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [dist_eq_norm, Real.coe_toNNReal lam hlam_pos.le]
        have : (x₀ + lam • (a - x₀)) - (x₀ + lam • (b - x₀)) = lam • (a - b) := by module
        rw [this, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    exact hg_uc.comp hdil_lip.uniformContinuous
  obtain ⟨τ, hτ_pos, hτ_uc⟩ := Metric.uniformContinuous_iff.mp hgl_uc tol htol_pos
  let δ : ℝ := min ((1 - lam) * (ρ / 4)) (τ / 2)
  have hδ_pos : 0 < δ := lt_min (by nlinarith [hU.pos_radius]) (by linarith)
  have hδ_lt_star : δ < (1 - lam) * (ρ / 2) :=
    (min_le_left _ _).trans_lt (by nlinarith [hU.pos_radius])
  have hδ_lt_τ : δ < τ := (min_le_right _ _).trans_lt (by linarith)
  let b : ContDiffBump (0 : R2) := stdBump δ hδ_pos
  let φ : R2 → ℝ := b.normed volume
  have hφ_cd : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hφ_cpt : HasCompactSupport φ := b.hasCompactSupport_normed
  have hφ_nn : ∀ u : R2, 0 ≤ φ u := b.nonneg_normed
  have hφ_int : ∫ u : R2, φ u = 1 := b.integral_normed
  have hφ_supp : ∀ u : R2, ‖u‖ > δ → φ u = 0 := fun u hu ↦ by
    by_contra hne
    have hmem : u ∈ Function.support φ := hne
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    change ‖u‖ < δ at hmem
    linarith
  have hφ_int_m : Integrable φ volume := b.integrable_normed
  -- Define `ws := φ ⋆ dil w0`.
  let ws : R2 → R2 := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil w0)
  have hdil_int : ∀ {f : R2 → R2}, Integrable f volume → Integrable (dil f) volume :=
    fun {f} hf ↦ by
    have : dil f = fun z ↦ f (lam • z + (x₀ - lam • x₀)) :=
      funext fun z ↦ congrArg f (by module)
    rw [this]
    exact integrable_comp_affine_R2 hf hlam_pos.ne' (x₀ - lam • x₀)
  have hdw_int : Integrable (dil w0) volume := hdil_int hw0_int
  have hdg_int : Integrable (dil g) volume := hdil_int hg_int
  have hws_cd : ContDiff ℝ ∞ ws :=
    hφ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd hdw_int.locallyIntegrable
  -- Helper: convolution with `φ` is an `L¹` contraction on `ℝ²`.
  have hconv_L1 : ∀ {f : R2 → R2}, Integrable f volume →
      Integrable (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) volume ∧
      ∫ x : R2, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ ≤ ∫ y : R2, ‖f y‖ := by
    intro f hf
    have hconv_int : Integrable (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) volume :=
      hφ_int_m.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
    have hswap_int : Integrable (fun p : R2 × R2 ↦ φ p.2 * ‖f (p.1 - p.2)‖)
        (volume.prod volume) := by
      refine (hφ_int_m.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf).norm.congr
        (ae_of_all _ fun p ↦ ?_)
      dsimp only [ContinuousLinearMap.lsmul_apply]
      rw [norm_smul, Real.norm_of_nonneg (hφ_nn p.2)]
    have hbd_ae : ∀ x : R2, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ ≤
        ∫ u : R2, φ u * ‖f (x - u)‖ := fun x ↦ by
      rw [MeasureTheory.convolution_def]
      calc ‖∫ u : R2, φ u • f (x - u)‖ ≤ ∫ u : R2, ‖φ u • f (x - u)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ u : R2, φ u * ‖f (x - u)‖ :=
            integral_congr_ae (ae_of_all _ fun u ↦ by
              dsimp only; rw [norm_smul, Real.norm_of_nonneg (hφ_nn u)])
    have hrhs_int : Integrable (fun x : R2 ↦ ∫ u : R2, φ u * ‖f (x - u)‖) volume :=
      hswap_int.integral_prod_left
    refine ⟨hconv_int, ?_⟩
    calc ∫ x : R2, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖
        ≤ ∫ x : R2, ∫ u : R2, φ u * ‖f (x - u)‖ :=
          integral_mono hconv_int.norm hrhs_int hbd_ae
      _ = ∫ u : R2, ∫ x : R2, φ u * ‖f (x - u)‖ := integral_integral_swap hswap_int
      _ = ∫ u : R2, φ u * ∫ y : R2, ‖f y‖ :=
          integral_congr_ae (ae_of_all _ fun u ↦ by
            dsimp only; rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ ‖f y‖) u])
      _ = (∫ u : R2, φ u) * ∫ y : R2, ‖f y‖ := integral_mul_const _ _
      _ = ∫ y : R2, ‖f y‖ := by rw [hφ_int, one_mul]
  -- Helper: `L¹(ℝ²)` norm of `dil f`.
  have hdil_L1 : ∀ f : R2 → R2, ∫ z : R2, ‖dil f z‖ = lam⁻¹ ^ 2 * ∫ y : R2, ‖f y‖ := fun f ↦ by
    have heq : (fun z : R2 ↦ ‖dil f z‖) = fun z ↦ ‖f (lam • z + (x₀ - lam • x₀))‖ :=
      funext fun z ↦ congrArg (fun u ↦ ‖f u‖) (by module)
    rw [heq, integral_comp_affine_R2' (fun y ↦ ‖f y‖) (x₀ - lam • x₀), smul_eq_mul]
  have hlam_inv_sq : lam⁻¹ ^ 2 ≤ 4 := by
    have h1 : lam⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlam_ge
      norm_num at this; exact this
    nlinarith [inv_nonneg.mpr hlam_pos.le]
  -- Bound (1): `∫_U ‖ws‖ ≤ 4 ∫_U ‖w‖`.
  have hws_L1_bd : ∫ x in U, ‖ws x‖ ≤ 4 * ∫ y in U, ‖w y‖ := by
    calc ∫ x in U, ‖ws x‖ ≤ ∫ x : R2, ‖ws x‖ :=
          setIntegral_le_integral (hconv_L1 hdw_int).1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ ≤ ∫ z : R2, ‖dil w0 z‖ := (hconv_L1 hdw_int).2
      _ = lam⁻¹ ^ 2 * ∫ y : R2, ‖w0 y‖ := hdil_L1 w0
      _ = lam⁻¹ ^ 2 * ∫ y in U, ‖w y‖ := by
          rw [show (fun y ↦ ‖w0 y‖) = U.indicator (fun y ↦ ‖w y‖) from by
            ext y; by_cases hy : y ∈ U <;> simp [w0, hy], integral_indicator hU_meas]
      _ ≤ 4 * ∫ y in U, ‖w y‖ :=
          mul_le_mul_of_nonneg_right hlam_inv_sq
            (setIntegral_nonneg hU_meas fun _ _ ↦ norm_nonneg _)
  -- Bound (2): `∫_U ‖ws - w‖ < η`.
  have hws_approx : ∫ x in U, ‖ws x - w x‖ < η := by
    let gs : R2 → R2 := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil g)
    have hsub_eq : ws - gs = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil (w0 - g)) := by
      funext x
      have hi1 : Integrable (fun u ↦ φ u • dil w0 (x - u)) volume :=
        hφ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd.continuous
          hdw_int.locallyIntegrable x
      have hi2 : Integrable (fun u ↦ φ u • dil g (x - u)) volume :=
        hφ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd.continuous
          hdg_int.locallyIntegrable x
      change (∫ u : R2, φ u • dil w0 (x - u)) - (∫ u : R2, φ u • dil g (x - u)) =
        ∫ u : R2, φ u • dil (w0 - g) (x - u)
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp [dil, smul_sub]
    have hgs_unif : ∀ x : R2, ‖gs x - dil g x‖ ≤ tol := fun x ↦ by
      have harg_c : Continuous (fun u : R2 ↦ x₀ + lam • (x - u - x₀)) :=
        continuous_const.add ((continuous_const.sub continuous_id |>.sub continuous_const)
          |>.const_smul lam)
      have hdg_u_c : Continuous (fun u : R2 ↦ dil g (x - u)) := hg_cont.comp harg_c
      have heq : gs x - dil g x = ∫ u : R2, φ u • (dil g (x - u) - dil g x) := by
        have h1 : dil g x = ∫ u : R2, φ u • dil g x := by
          rw [integral_smul_const, hφ_int, one_smul]
        rw [show gs x = ∫ u : R2, φ u • dil g (x - u) from rfl]; nth_rw 1 [h1]
        have hi1 : Integrable (fun u ↦ φ u • dil g (x - u)) volume := by
          obtain ⟨B, hB⟩ := hg_cpt.exists_bound_of_continuous hg_cont
          exact (hφ_int_m.mul_const B).mono'
            (hφ_cd.continuous.smul hdg_u_c).aestronglyMeasurable
            (ae_of_all _ fun u ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hφ_nn u)]
              exact mul_le_mul_of_nonneg_left (hB _) (hφ_nn u))
        rw [← integral_sub hi1 (hφ_int_m.smul_const (dil g x))]
        refine integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [smul_sub])
      rw [heq]
      calc ‖∫ u : R2, φ u • (dil g (x - u) - dil g x)‖
          ≤ ∫ u : R2, ‖φ u • (dil g (x - u) - dil g x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : R2, φ u * tol := by
            refine integral_mono ?_ (hφ_int_m.mul_const tol) fun u ↦ ?_
            · obtain ⟨B, hB⟩ := hg_cpt.exists_bound_of_continuous hg_cont
              refine (hφ_int_m.mul_const (2 * B)).mono'
                (hφ_cd.continuous.smul (hdg_u_c.sub continuous_const)).norm.aestronglyMeasurable
                (ae_of_all _ fun u ↦ ?_)
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (hφ_nn u)]
              have h1 := hB (x₀ + lam • (x - u - x₀))
              have h2 := hB (x₀ + lam • (x - x₀))
              have hsub : ‖dil g (x - u) - dil g x‖ ≤ 2 * B :=
                (norm_sub_le _ _).trans (by dsimp only [dil]; linarith)
              exact mul_le_mul_of_nonneg_left hsub (hφ_nn u)
            · rw [norm_smul, Real.norm_of_nonneg (hφ_nn u)]
              by_cases hu : ‖u‖ ≤ δ
              · have hd : dist (x - u) x < τ := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                  exact hu.trans_lt hδ_lt_τ
                exact mul_le_mul_of_nonneg_left (hτ_uc hd).le (hφ_nn u)
              · push Not at hu; rw [hφ_supp u hu, zero_mul, zero_mul]
        _ = tol := by rw [integral_mul_const, hφ_int, one_mul]
    have ht1 : ∫ x in U, ‖ws x - gs x‖ ≤ η / 3 := by
      have hconv := hconv_L1 (hdil_int (hw0_int.sub hg_int))
      have heq_sub : (fun x : R2 ↦ ‖ws x - gs x‖) =
          fun x ↦ ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil (w0 - g))) x‖ :=
        funext fun x ↦ by
          have := congrFun hsub_eq x
          exact congrArg norm this
      rw [heq_sub]
      calc ∫ x in U, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil (w0 - g))) x‖
          ≤ ∫ x : R2, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (dil (w0 - g))) x‖ :=
            setIntegral_le_integral hconv.1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        _ ≤ ∫ z : R2, ‖dil (w0 - g) z‖ := hconv.2
        _ = lam⁻¹ ^ 2 * ∫ y : R2, ‖w0 y - g y‖ := hdil_L1 (w0 - g)
        _ ≤ 4 * (η / 12) := mul_le_mul hlam_inv_sq hg_L1
            (integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num)
        _ = η / 3 := by ring
    have ht2 : ∫ x in U, ‖gs x - dil g x‖ ≤ volU * tol := by
      have hgs_c : Continuous gs :=
        (hφ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd
          hdg_int.locallyIntegrable).continuous
      have hgl_c : Continuous (dil g) := hg_cont.comp (continuous_const.add
        ((continuous_id.sub continuous_const).const_smul lam))
      calc ∫ x in U, ‖gs x - dil g x‖ ≤ ∫ _ in U, tol :=
            setIntegral_mono_on
              ((integrableOn_const (C := tol) hvolU_lt.ne).mono'
                (hgs_c.sub hgl_c).norm.aestronglyMeasurable
                (ae_of_all _ fun x ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgs_unif x))
              (integrableOn_const hvolU_lt.ne) hU_meas (fun x _ ↦ hgs_unif x)
        _ = volU * tol := by rw [setIntegral_const, smul_eq_mul]
    have ht3 : ∫ x in U, ‖dil g x - g x‖ ≤ volU * tol := by
      have hgl_c : Continuous (dil g) := hg_cont.comp (continuous_const.add
        ((continuous_id.sub continuous_const).const_smul lam))
      calc ∫ x in U, ‖dil g x - g x‖ ≤ ∫ _ in U, tol :=
            setIntegral_mono_on
              ((integrableOn_const (C := tol) hvolU_lt.ne).mono'
                (hgl_c.sub hg_cont).norm.aestronglyMeasurable
                (ae_restrict_of_forall_mem hU_meas fun x hx ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgl_diff x hx))
              (integrableOn_const hvolU_lt.ne) hU_meas hgl_diff
        _ = volU * tol := by rw [setIntegral_const, smul_eq_mul]
    have ht4 : ∫ x in U, ‖g x - w x‖ ≤ η / 12 := by
      have heq : ∫ x in U, ‖g x - w x‖ = ∫ x in U, ‖w0 x - g x‖ :=
        setIntegral_congr_fun hU_meas fun x hx ↦ by
          simp [w0, Set.indicator_of_mem hx, norm_sub_rev]
      rw [heq]
      exact (setIntegral_le_integral (hw0_int.sub hg_int).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).trans hg_L1
    have htri : ∀ x : R2, ‖ws x - w x‖ ≤
        ‖ws x - gs x‖ + ‖gs x - dil g x‖ + ‖dil g x - g x‖ + ‖g x - w x‖ := fun x ↦ by
      calc ‖ws x - w x‖ = ‖(ws x - gs x) + (gs x - dil g x) + (dil g x - g x) + (g x - w x)‖ := by
            congr 1; abel
        _ ≤ ‖(ws x - gs x) + (gs x - dil g x) + (dil g x - g x)‖ + ‖g x - w x‖ := norm_add_le _ _
        _ ≤ ‖(ws x - gs x) + (gs x - dil g x)‖ + ‖dil g x - g x‖ + ‖g x - w x‖ := by
            linarith [norm_add_le ((ws x - gs x) + (gs x - dil g x)) (dil g x - g x)]
        _ ≤ _ := by linarith [norm_add_le (ws x - gs x) (gs x - dil g x)]
    have hvt_lt : volU * tol < η / 8 := by
      dsimp only [tol]
      calc volU * (η / (8 * (volU + 1))) < (volU + 1) * (η / (8 * (volU + 1))) := by
            gcongr; linarith
        _ = η / 8 := by field_simp
    have hsum_int : IntegrableOn (fun x ↦
        ‖ws x - gs x‖ + ‖gs x - dil g x‖ + ‖dil g x - g x‖ + ‖g x - w x‖) U volume :=
      ((((hconv_L1 hdw_int).1.sub (hconv_L1 hdg_int).1).norm.integrableOn.add
        (((hconv_L1 hdg_int).1.sub hdg_int).norm.integrableOn)).add
        ((hdg_int.sub hg_int).norm.integrableOn)).add
        ((hg_int.integrableOn.sub hw_int).norm)
    have hI1 : IntegrableOn (fun x ↦ ‖ws x - gs x‖) U volume :=
      ((hconv_L1 hdw_int).1.sub (hconv_L1 hdg_int).1).norm.integrableOn
    have hI2 : IntegrableOn (fun x ↦ ‖gs x - dil g x‖) U volume :=
      ((hconv_L1 hdg_int).1.sub hdg_int).norm.integrableOn
    have hI3 : IntegrableOn (fun x ↦ ‖dil g x - g x‖) U volume :=
      (hdg_int.sub hg_int).norm.integrableOn
    have hI4 : IntegrableOn (fun x ↦ ‖g x - w x‖) U volume :=
      (hg_int.integrableOn.sub hw_int).norm
    have hI12 : IntegrableOn (fun x ↦ ‖ws x - gs x‖ + ‖gs x - dil g x‖) U volume := hI1.add hI2
    have hI123 : IntegrableOn
        (fun x ↦ (‖ws x - gs x‖ + ‖gs x - dil g x‖) + ‖dil g x - g x‖) U volume := hI12.add hI3
    have hlhs_int : IntegrableOn (fun x ↦ ‖ws x - w x‖) U volume :=
      (hws_cd.continuous.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure
        |>.mono_set subset_closure).sub hw_int |>.norm
    calc ∫ x in U, ‖ws x - w x‖
        ≤ ∫ x in U, (((‖ws x - gs x‖ + ‖gs x - dil g x‖) + ‖dil g x - g x‖) + ‖g x - w x‖) :=
          setIntegral_mono_on hlhs_int (hI123.add hI4) hU_meas fun x _ ↦ htri x
      _ = (∫ x in U, ((‖ws x - gs x‖ + ‖gs x - dil g x‖) + ‖dil g x - g x‖)) +
            ∫ x in U, ‖g x - w x‖ := integral_add hI123 hI4
      _ = (∫ x in U, (‖ws x - gs x‖ + ‖gs x - dil g x‖)) + (∫ x in U, ‖dil g x - g x‖) +
            ∫ x in U, ‖g x - w x‖ := by rw [integral_add hI12 hI3]
      _ = (∫ x in U, ‖ws x - gs x‖) + (∫ x in U, ‖gs x - dil g x‖) +
            (∫ x in U, ‖dil g x - g x‖) + ∫ x in U, ‖g x - w x‖ := by rw [integral_add hI1 hI2]
      _ < η := by linarith
  -- Bound (3): `∫_U ‖symmVelGrad ws x‖ ≤ 8 * (Ew.variation Set.univ).toReal`.
  have hws_E_bd : ∫ x in U, ‖symmVelGrad ws x‖ ≤ 8 * (Ew.variation Set.univ).toReal :=
    integral_symmVelGrad_mollify_dil_le hU hlam_ge hlam_lt hδ_pos hδ_lt_star hw
  exact ⟨ws, hws_cd, hws_approx, hws_L1_bd, hws_E_bd⟩

/-! ### 3. Total Boundedness on a Star-Shaped Domain -/

private lemma exists_normalized_bump_in_ball (x₀ : R2) {r : ℝ} (hr : 0 < r) :
    ∃ η : R2 → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.closedBall x₀ r ∧ ∫ y : R2, η y = 1 := by
  let b : ContDiffBump x₀ := ⟨r / 2, r, by linarith, by linarith⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    b.tsupport_normed_eq.subset, b.integral_normed⟩

/-- Any `BD`-bounded family on a strictly star-shaped domain `U ⊂ ℝ²` is totally bounded in
`L¹(U; ℝ²)` (finite `η`-net for every `η > 0`). -/
theorem bd_totallyBounded_of_starShaped {U : Set R2} {x₀ : R2} {ρ M : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) (hM : 0 ≤ M)
    (w : ℕ → R2 → R2)
    (Ew : ℕ → VectorMeasure (⟨U, hU.isOpen⟩ : Opens R2) (Matrix (Fin 2) (Fin 2) ℝ))
    (hw : ∀ n, HasSymmDeriv ⟨U, hU.isOpen⟩ (w n) (Ew n))
    (hbd : ∀ n, (∫ x in U, ‖w n x‖) + ((Ew n).variation Set.univ).toReal ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (R2 → R2), ∀ n, ∃ g ∈ S,
      IntegrableOn g U volume ∧ (∫ x in U, ‖w n x - g x‖) < η := by
  obtain ⟨χ, hχ_cd, hχ_cpt, hχ_supp, hχ_int⟩ :=
    exists_normalized_bump_in_ball x₀ (by linarith [hU.pos_radius] : 0 < ρ / 2)
  obtain ⟨C₀, hC₀_nn, htail_bd⟩ := temamTail_L1_bound hU hχ_cd hχ_cpt hχ_supp
  let ε : ℝ := min (1 / 2) (η / (8 * (C₀ + 1) * (8 * M + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have htail_lt : C₀ * ε * (8 * M) < η / 4 := by
    calc C₀ * ε * (8 * M) ≤ (C₀ + 1) * (η / (8 * (C₀ + 1) * (8 * M + 1))) * (8 * M) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ < (C₀ + 1) * (η / (8 * (C₀ + 1) * (8 * M + 1))) * (8 * M + 1) := by gcongr; linarith
      _ = η / 8 := by field_simp
      _ < η / 4 := by linarith
  obtain ⟨B, L, hB_nn, hL_nn, hmain_bd⟩ := temamMain_bound_and_lipschitz hU hε0 hε1 hχ_cd hχ_cpt
  let N0 : ℝ := 8 * M
  have hN0_nn : 0 ≤ N0 := by positivity
  -- Smooth approximations `ws n`.
  have happrox : ∀ n, ∃ ws : R2 → R2, ContDiff ℝ ∞ ws ∧
      (∫ x in U, ‖ws x - w n x‖) < η / 4 ∧
      (∫ x in U, ‖ws x‖) ≤ 4 * (∫ x in U, ‖w n x‖) ∧
      (∫ x in U, ‖symmVelGrad ws x‖) ≤ 8 * ((Ew n).variation Set.univ).toReal := fun n ↦
    exists_smooth_approx_starShaped hU (hw n) (by linarith)
  choose ws hws_cd hws_app hws_L1 hws_E using happrox
  have hN_le : ∀ n, (∫ z in U, ‖ws n z‖) + ∫ z in U, ‖symmVelGrad (ws n) z‖ ≤ N0 := fun n ↦ by
    have h1 := hws_L1 n
    have h2 := hws_E n
    have h3 := hbd n
    have hIw : 0 ≤ ∫ z in U, ‖w n z‖ :=
      setIntegral_nonneg hU.isOpen.measurableSet fun _ _ ↦ norm_nonneg _
    dsimp only [N0]; linarith
  -- Apply Arzelà–Ascoli to the family `A ⊆ (closure U →ᵇ R2)`.
  have : CompactSpace ↥(closure U) :=
    isCompact_iff_compactSpace.mp hU.isBounded.isCompact_closure
  let A : Set (↥(closure U) →ᵇ R2) :=
    {f | (∀ x : ↥(closure U), ‖f x‖ ≤ B * N0) ∧
      (∀ x x' : ↥(closure U), ‖f x - f x'‖ ≤ L * N0 * ‖(x : R2) - (x' : R2)‖)}
  have hA_cpt : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : R2) (B * N0))
      (isCompact_closedBall _ _) A ?_ ?_
    · intro f x hf
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hf.1 x
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro r hr
      refine ⟨r / (L * N0 + 1), by positivity, fun x' hx' f => ?_⟩
      rw [dist_eq_norm]
      have hlip := f.2.2 x x'
      have hdx : ‖(x : R2) - (x' : R2)‖ < r / (L * N0 + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hx'
      calc ‖f.1 x - f.1 x'‖ ≤ L * N0 * ‖(x : R2) - (x' : R2)‖ := hlip
        _ ≤ (L * N0 + 1) * ‖(x : R2) - (x' : R2)‖ := by gcongr; linarith
        _ < (L * N0 + 1) * (r / (L * N0 + 1)) := by gcongr
        _ = r := by field_simp
  have hA_tb : TotallyBounded A := hA_cpt.totallyBounded.subset subset_closure
  let volU : ℝ := volume.real U
  have hvolU_lt : volume U < (⊤ : ℝ≥0∞) := hU.isBounded.measure_lt_top
  let γ : ℝ := η / (4 * (volU + 1))
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp hA_tb γ hγ_pos
  -- Build a `Finset (R2 → R2)` from `T` by extending each `f ∈ T` by `0` outside `closure U`.
  classical
  let extFn : (↥(closure U) →ᵇ R2) → (R2 → R2) := fun f x ↦
    if hx : x ∈ closure U then f ⟨x, hx⟩ else 0
  let S : Finset (R2 → R2) := hT_fin.toFinset.image extFn
  refine ⟨S, fun n ↦ ?_⟩
  let fn : ↥(closure U) →ᵇ R2 := BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ temamMain U χ ε (ws n) x.1, by
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (L * N0)) fun a b ↦ ?_).continuous
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact ((hmain_bd (ws n) (hws_cd n)).2 a.1 a.2 b.1 b.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN_le n) hL_nn) (norm_nonneg _))⟩
  have hfn_mem : fn ∈ A := by
    refine ⟨fun x ↦ ((hmain_bd (ws n) (hws_cd n)).1 x.1 x.2).trans
      (mul_le_mul_of_nonneg_left (hN_le n) hB_nn),
      fun x x' ↦ ((hmain_bd (ws n) (hws_cd n)).2 x.1 x.2 x'.1 x'.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN_le n) hL_nn) (norm_nonneg _))⟩
  have hcov_n := hT_cov hfn_mem
  rw [Set.mem_iUnion₂] at hcov_n
  obtain ⟨f, hfT, hdist_f⟩ := hcov_n
  refine ⟨extFn f, Finset.mem_image.mpr ⟨f, hT_fin.mem_toFinset.mpr hfT, rfl⟩, ?_, ?_⟩
  · -- `extFn f` is integrable on `U`.
    have hc : ContinuousOn (extFn f) (closure U) := by
      have heq : EqOn (extFn f) (fun x ↦ if hx : x ∈ closure U then f ⟨x, hx⟩ else 0)
          (closure U) := fun _ _ ↦ rfl
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have : (closure U).domRestrict (extFn f) = fun x : ↥(closure U) ↦ f x :=
        funext fun x ↦ by simp [extFn]
      rw [this]; exact f.continuous
    exact (hc.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure
  · -- Triangle inequality: `w n` → `ws n` → `temamMain (ws n)` → `extFn f`.
    have hsplit : ∀ x ∈ U, ‖w n x - extFn f x‖ ≤
        ‖w n x - ws n x‖ + ‖temamMain U χ ε (ws n) x - extFn f x‖ +
          ‖temamTail χ ε (ws n) x‖ := by
      intro x hx
      have hs := smooth_temam_strang_split_vec hU hε0 hε1 hχ_cd hχ_cpt hχ_supp hχ_int
        (hws_cd n) hx
      calc ‖w n x - extFn f x‖
          = ‖(w n x - ws n x) + (temamMain U χ ε (ws n) x - extFn f x) +
              temamTail χ ε (ws n) x‖ := by congr 1; rw [hs]; abel
        _ ≤ ‖(w n x - ws n x) + (temamMain U χ ε (ws n) x - extFn f x)‖ +
              ‖temamTail χ ε (ws n) x‖ := norm_add_le _ _
        _ ≤ _ := by linarith [norm_add_le (w n x - ws n x) (temamMain U χ ε (ws n) x - extFn f x)]
    have hmid_int : IntegrableOn (fun x ↦ ‖temamMain U χ ε (ws n) x - extFn f x‖) U volume := by
      have hc : ContinuousOn (fun x ↦ temamMain U χ ε (ws n) x - extFn f x) (closure U) := by
        refine continuousOn_iff_continuous_domRestrict.mpr ?_
        have : (closure U).domRestrict (fun x ↦ temamMain U χ ε (ws n) x - extFn f x) =
            fun x : ↥(closure U) ↦ fn x - f x := funext fun x ↦ by simp [fn, extFn]
        rw [this]; exact fn.continuous.sub f.continuous
      exact (hc.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure |>.norm
    have hmid_le : ∫ x in U, ‖temamMain U χ ε (ws n) x - extFn f x‖ ≤ volU * γ := by
      calc ∫ x in U, ‖temamMain U χ ε (ws n) x - extFn f x‖
          ≤ ∫ _ in U, γ :=
            setIntegral_mono_on hmid_int (integrableOn_const hvolU_lt.ne) hU.isOpen.measurableSet
              fun x hx ↦ by
                have hd : dist (fn ⟨x, subset_closure hx⟩) (f ⟨x, subset_closure hx⟩) ≤ γ :=
                  (BoundedContinuousFunction.dist_coe_le_dist _).trans
                    (Metric.mem_ball.mp hdist_f).le
                simpa [fn, extFn, subset_closure hx, dist_eq_norm] using hd
        _ = volU * γ := by rw [setIntegral_const, smul_eq_mul]
    have htail_le : ∫ x in U, ‖temamTail χ ε (ws n) x‖ ≤ C₀ * ε * (8 * M) :=
      (htail_bd ε hε0 hε1 (ws n) (hws_cd n)).trans (by
        have h1 := hws_E n
        have h2 := hbd n
        have hIw : 0 ≤ ∫ z in U, ‖w n z‖ :=
          setIntegral_nonneg hU.isOpen.measurableSet fun _ _ ↦ norm_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have htail_int : IntegrableOn (fun x ↦ ‖temamTail χ ε (ws n) x‖) U volume := by
      have hws_int : IntegrableOn (ws n) U volume :=
        ((hws_cd n).continuous.continuousOn.integrableOn_compact
          hU.isBounded.isCompact_closure).mono_set subset_closure
      have hmain_int : IntegrableOn (temamMain U χ ε (ws n)) U volume := by
        have hc : ContinuousOn (temamMain U χ ε (ws n)) (closure U) := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have : (closure U).domRestrict (temamMain U χ ε (ws n)) =
              fun x : ↥(closure U) ↦ fn x := rfl
          rw [this]; exact fn.continuous
        exact (hc.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure
      have hdiff_int : IntegrableOn (fun x ↦ ‖ws n x - temamMain U χ ε (ws n) x‖) U volume :=
        (hws_int.sub hmain_int).norm
      refine hdiff_int.congr_fun (fun x hx ↦ ?_) hU.isOpen.measurableSet
      have hs := smooth_temam_strang_split_vec hU hε0 hε1 hχ_cd hχ_cpt hχ_supp hχ_int
        (hws_cd n) hx
      simp [hs]
    have h1_int : IntegrableOn (fun x ↦ ‖w n x - ws n x‖) U volume :=
      ((hasSymmDeriv_def.mp (hw n)).1.sub
        (((hws_cd n).continuous.continuousOn.integrableOn_compact
          hU.isBounded.isCompact_closure).mono_set subset_closure)).norm
    have h1_eq : ∫ x in U, ‖w n x - ws n x‖ = ∫ x in U, ‖ws n x - w n x‖ :=
      setIntegral_congr_fun hU.isOpen.measurableSet fun x _ ↦ norm_sub_rev _ _
    have h2_int : IntegrableOn (fun x ↦ ‖w n x - extFn f x‖) U volume :=
      ((hasSymmDeriv_def.mp (hw n)).1.sub (by
        have hc : ContinuousOn (extFn f) (closure U) := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have : (closure U).domRestrict (extFn f) = fun x : ↥(closure U) ↦ f x :=
            funext fun x ↦ by simp [extFn]
          rw [this]; exact f.continuous
        exact (hc.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
          subset_closure)).norm
    have hvγ_lt : volU * γ < η / 4 := by
      have hvolU_nn : 0 ≤ volU := ENNReal.toReal_nonneg
      dsimp only [γ]
      calc volU * (η / (4 * (volU + 1))) < (volU + 1) * (η / (4 * (volU + 1))) := by
            gcongr; linarith
        _ = η / 4 := by field_simp
    calc ∫ x in U, ‖w n x - extFn f x‖
        ≤ ∫ x in U, ((‖w n x - ws n x‖ + ‖temamMain U χ ε (ws n) x - extFn f x‖) +
            ‖temamTail χ ε (ws n) x‖) :=
          setIntegral_mono_on h2_int ((h1_int.add hmid_int).add htail_int)
            hU.isOpen.measurableSet hsplit
      _ = (∫ x in U, (‖w n x - ws n x‖ + ‖temamMain U χ ε (ws n) x - extFn f x‖)) +
            ∫ x in U, ‖temamTail χ ε (ws n) x‖ :=
          integral_add (h1_int.add hmid_int) htail_int
      _ = (∫ x in U, ‖w n x - ws n x‖) + (∫ x in U, ‖temamMain U χ ε (ws n) x - extFn f x‖) +
            ∫ x in U, ‖temamTail χ ε (ws n) x‖ := by
          rw [integral_add h1_int hmid_int]
      _ < η := by linarith [hws_app n, h1_eq, hmid_le, htail_le, htail_lt, hvγ_lt]


end Papers.arxiv_2611_07837
