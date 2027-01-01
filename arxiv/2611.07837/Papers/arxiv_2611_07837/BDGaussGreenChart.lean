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

public import Papers.arxiv_2611_07837.BDGaussGreenConv

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Section 5.5 (Part 4a): Chart Helpers & Oblique `L¹` Trace Estimate

Support lemmas for `BDGaussGreen.lean`:
* `partialDeriv2_symm_of_contDiff`, `trace_fderiv_smul_perpGradFn` (smooth divergence-free
  property of `perpGradFn`), and `integral_inner_grad_perpGrad_eq_zero` for `u ∈ W^{1,1}_0(Ω)`.
* `ae_td2_eq_zero_outside_tsupport`: `G_χ = 0` a.e. on `Ω \ tsupport χ`.
* `exists_inner_cylinder_of_compact`, `norm_stressNormal_le`, `exists_smooth_1d_cutoff`.
* `oblique_trace_l1_le`: quantitative `L¹` trace bound on a Lipschitz boundary graph via
  the oblique pair `(1, ±ε₀)` and `lintegral_oblique_strip_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Elementary Norm, Cutoff, and Smooth Divergence Helpers -/

lemma abs_coord_le_norm (x : R2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases i
  · change x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2; nlinarith [sq_nonneg (x 1)]
  · change x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2; nlinarith [sq_nonneg (x 0)]

lemma abs_fst_le_norm_lp (z : WithLp 2 (ℝ × ℝ)) : |z.fst| ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg z.snd]

lemma abs_snd_le_norm_lp (z : WithLp 2 (ℝ × ℝ)) : |z.snd| ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg z.fst]

lemma contDiff_one_partialDeriv_of_two {v : R2 → ℝ} (hv : ContDiff ℝ 2 v) (i : Fin 2) :
    ContDiff ℝ 1 (partialDeriv i v) := by
  have heq : partialDeriv i v = fun x ↦ fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)) := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hv.fderiv_right (m := 1) (by norm_num))

lemma contDiff_one_perpGradFn_of_two {v : R2 → ℝ} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (perpGradFn v) := by
  have heq : perpGradFn v = fun p ↦
      partialDeriv 1 v p • EuclideanSpace.single 0 (1 : ℝ) -
      partialDeriv 0 v p • EuclideanSpace.single 1 (1 : ℝ) := by
    funext p; ext i; fin_cases i <;> simp [perpGradFn_def]
  rw [heq]
  exact ((contDiff_one_partialDeriv_of_two hv 1).smul contDiff_const).sub
    ((contDiff_one_partialDeriv_of_two hv 0).smul contDiff_const)

lemma partialDeriv2_symm_of_contDiff {v : R2 → ℝ} (hv : ContDiff ℝ 2 v) (x : R2) :
    partialDeriv2 1 0 v x = partialDeriv2 0 1 v x := by
  have hv2 : ContDiffAt ℝ (2 : ℕ∞ω) v x := hv.contDiffAt
  have hs := hv2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hc : ∀ a b : Fin 2, partialDeriv2 a b v x =
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
    fun a b ↦ by
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt
      have hf_eq : partialDeriv b v =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘ fderiv ℝ v := rfl
      change fderiv ℝ (partialDeriv b v) x (EuclideanSpace.single a 1) = _
      rw [hf_eq, hcomp.fderiv]; rfl
  rw [hc 1 0, hc 0 1]; exact hs.eq _ _

lemma trace_fderiv_smul_perpGradFn {v η : R2 → ℝ}
    (hv : ContDiff ℝ 2 v) (hη : ContDiff ℝ 1 η) (x : R2) :
    LinearMap.trace ℝ R2
      (fderiv ℝ (fun p : R2 ↦ η p • perpGradFn v p) x : R2 →ₗ[ℝ] R2) =
      ⟪∇ η x, perpGradFn v x⟫_ℝ := by
  have hηd : DifferentiableAt ℝ η x := hη.differentiable one_ne_zero x
  have hpd : ∀ i : Fin 2, DifferentiableAt ℝ (partialDeriv i v) x := fun i ↦
    (contDiff_one_partialDeriv_of_two hv i).differentiable one_ne_zero x
  have hpgd : DifferentiableAt ℝ (perpGradFn v) x :=
    (contDiff_one_perpGradFn_of_two hv).differentiable one_ne_zero x
  have hf_eq : fderiv ℝ (fun p : R2 ↦ η p • perpGradFn v p) x =
      η x • fderiv ℝ (perpGradFn v) x + (fderiv ℝ η x).smulRight (perpGradFn v x) :=
    (hηd.hasFDerivAt.smul hpgd.hasFDerivAt).fderiv
  have htr_eq : ∀ L : R2 →L[ℝ] R2,
      LinearMap.trace ℝ R2 (L : R2 →ₗ[ℝ] R2) =
        L (EuclideanSpace.single 0 1) 0 + L (EuclideanSpace.single 1 1) 1 := fun L ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
      EuclideanSpace.basisFun_apply]
  have hpg_d : ∀ i : Fin 2, fderiv ℝ (perpGradFn v) x (EuclideanSpace.single i 1) =
      mkR2 (partialDeriv2 i 1 v x) (-partialDeriv2 i 0 v x) := fun i ↦ by
    have heq : perpGradFn v =
        (fun p ↦ partialDeriv 1 v p • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        (fun p ↦ partialDeriv 0 v p • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      funext p; ext j; fin_cases j <;> simp [perpGradFn_def]
    have hfd := (((hpd 1).hasFDerivAt.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).sub
      ((hpd 0).hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).fderiv
    rw [heq, hfd]
    ext j; fin_cases j <;> simp [partialDeriv2]
  rw [hf_eq, htr_eq]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hpg_d 0, hpg_d 1, mkR2_apply_zero, mkR2_apply_one]
  have hsym := partialDeriv2_symm_of_contDiff hv x
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hg : ∀ i : Fin 2, (∇ η x) i = fderiv ℝ η x (EuclideanSpace.single i 1) := fun i ↦ by
    have := EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) (∇ η x)
    rw [one_mul, starRingEnd_apply, star_trivial] at this
    rw [← this, real_inner_comm]
    change ⟪EuclideanSpace.single i 1,
      (InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ η x)⟫_ℝ = _
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change η x * partialDeriv2 0 1 v x +
      fderiv ℝ η x (EuclideanSpace.single 0 1) * (perpGradFn v x) 0 +
      (η x * -partialDeriv2 1 0 v x +
        fderiv ℝ η x (EuclideanSpace.single 1 1) * (perpGradFn v x) 1) =
    (perpGradFn v x) 0 * (∇ η x) 0 + (perpGradFn v x) 1 * (∇ η x) 1
  rw [hg 0, hg 1, hsym]
  ring

lemma integral_inner_grad_perpGrad_eq_zero {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {η : R2 → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {u : W1p volume Ω 1} (hu : u ∈ w1p0Submodule volume Ω 1) :
    ∫ x in (Ω : Set R2), ⟪∇ η x, perpGrad Ω u x⟫_ℝ = 0 := by
  obtain ⟨M, hM⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous
    ((hη.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right (m := 0)
      (by norm_num)).continuous
  have hM_grad : ∀ x : R2, ‖∇ η x‖ ≤ max M 0 := fun x ↦ by
    have : ‖∇ η x‖ = ‖fderiv ℝ η x‖ := (InnerProductSpace.toDual ℝ R2).symm.norm_map _
    rw [this]; exact (hM x).trans (le_max_left _ _)
  let F : W1p volume Ω 1 → ℝ := fun w ↦ ∫ x in (Ω : Set R2), ⟪∇ η x, perpGrad Ω w x⟫_ℝ
  have hcont : Continuous F := by
    have hgrad_c : Continuous (∇ η) := by
      have : ∇ η = fun x ↦ (InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ η x) := rfl
      rw [this]
      exact (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
        ((hη.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right (m := 0)
          (by norm_num)).continuous
    have hlip : ∀ w₁ w₂ : W1p volume Ω 1, |F w₁ - F w₂| ≤ max M 0 * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
      have hi : ∀ w : W1p volume Ω 1,
          IntegrableOn (fun x ↦ ⟪∇ η x, perpGrad Ω w x⟫_ℝ) (Ω : Set R2) volume := fun w ↦
        ((integrableOn_perpGrad Ω w).norm.const_mul (max M 0)).mono'
          (hgrad_c.aestronglyMeasurable.inner (integrableOn_perpGrad Ω w).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hM_grad x) (norm_nonneg _)))
      have hsub_ae : (fun x ↦ perpGrad Ω w₁ x - perpGrad Ω w₂ x)
          =ᵐ[volume.restrict (Ω : Set R2)] perpGrad Ω (w₁ - w₂) := by
        filter_upwards [Lp.coeFn_sub (W1p.gradient w₁) (W1p.gradient w₂)] with x hx
        have hgx : W1p.gradient (w₁ - w₂) x = W1p.gradient w₁ x - W1p.gradient w₂ x := by
          have hg := congrArg (fun u : Lp R2 1 (volume.restrict (Ω : Set R2)) ↦ u x)
            (map_sub (W1p.gradientL (mu := volume) (Omega := Ω) (p := 1)) w₁ w₂)
          simpa only [W1p.gradientL_apply, hx, Pi.sub_apply] using hg
        rw [perpGrad_def, perpGrad_def, perpGrad_def, hgx]
        ext i; fin_cases i <;>
          simp [perpVec_apply_zero, perpVec_apply_one, PiLp.sub_apply]
        ring
      rw [show F w₁ - F w₂ = ∫ x in (Ω : Set R2), ⟪∇ η x, perpGrad Ω (w₁ - w₂) x⟫_ℝ by
        rw [← integral_sub (hi w₁) (hi w₂)]
        refine integral_congr_ae ?_
        filter_upwards [hsub_ae] with x hx
        rw [← inner_sub_right, hx]]
      calc |∫ x in (Ω : Set R2), ⟪∇ η x, perpGrad Ω (w₁ - w₂) x⟫_ℝ|
          ≤ ∫ x in (Ω : Set R2), max M 0 * ‖perpGrad Ω (w₁ - w₂) x‖ := by
            refine abs_integral_le_integral_abs.trans
              (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                ((integrableOn_perpGrad Ω (w₁ - w₂)).norm.const_mul _)
                (ae_of_all _ fun x ↦ (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hM_grad x) (norm_nonneg _))))
        _ = max M 0 * ∫ x in (Ω : Set R2), ‖W1p.gradient (w₁ - w₂) x‖ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [perpGrad_def, norm_perpVec])
        _ = max M 0 * ‖W1p.gradient (w₁ - w₂)‖ := by rw [L1.norm_eq_integral_norm]
        _ ≤ max M 0 * ‖w₁ - w₂‖ :=
            mul_le_mul_of_nonneg_left (W1p.norm_gradient_le (w₁ - w₂)) (le_max_right _ _)
    rw [Metric.continuous_iff]
    intro w ε hε
    refine ⟨ε / (max M 0 + 1), div_pos hε (by positivity), fun w' hw' ↦ ?_⟩
    rw [Real.dist_eq]
    calc |F w' - F w| ≤ max M 0 * ‖w' - w‖ := hlip w' w
      _ ≤ (max M 0 + 1) * ‖w' - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) :=
          mul_lt_mul_of_pos_left (by rwa [dist_eq_norm] at hw') (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hclosed : IsClosed {w : W1p volume Ω 1 | F w = 0} := isClosed_singleton.preimage hcont
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
  have hpg_ae : perpGrad Ω (W1p.ofTestFunctionₗ volume Ω 1 φ) =ᵐ[volume.restrict (Ω : Set R2)]
      perpGradFn (φ : R2 → ℝ) := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 φ] with x hx
    rw [perpGrad_def, W1p.gradient_ofTestFunctionₗ, hx]
    have hg : ∀ i : Fin 2, (∇ (φ : R2 → ℝ) x) i = partialDeriv i (φ : R2 → ℝ) x := fun i ↦ by
      have := EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) (∇ (φ : R2 → ℝ) x)
      rw [one_mul, starRingEnd_apply, star_trivial] at this
      rw [← this, real_inner_comm]
      change ⟪EuclideanSpace.single i 1,
        (InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ (φ : R2 → ℝ) x)⟫_ℝ = _
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
    ext i; fin_cases i
    · change (perpVec (∇ (φ : R2 → ℝ) x)) 0 = (perpGradFn (φ : R2 → ℝ) x) 0
      rw [perpVec_apply_zero, perpGradFn_def, mkR2_apply_zero, hg 1]
    · change (perpVec (∇ (φ : R2 → ℝ) x)) 1 = (perpGradFn (φ : R2 → ℝ) x) 1
      rw [perpVec_apply_one, perpGradFn_def, mkR2_apply_one, hg 0]
  have hFeq : F (W1p.ofTestFunctionₗ volume Ω 1 φ) =
      ∫ x in (Ω : Set R2), ⟪∇ η x, perpGradFn (φ : R2 → ℝ) x⟫_ℝ :=
    integral_congr_ae (hpg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  change F (W1p.ofTestFunctionₗ volume Ω 1 φ) = 0
  rw [hFeq]
  have hφ2 : ContDiff ℝ 2 (φ : R2 → ℝ) :=
    φ.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [integral_congr_ae (ae_of_all _ fun x ↦ (trace_fderiv_smul_perpGradFn hφ2 hη1 x).symm)]
  have hgg := hΩ.integral_trace_fderiv_eq_integral_inner_outerNormal
    (φ := η • perpGradFn (φ : R2 → ℝ)) isOpen_univ (subset_univ _)
    ((hη1.smul (contDiff_one_perpGradFn_of_two hφ2)).contDiffOn)
  refine hgg.trans (setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_)
  have hnot : y ∉ tsupport (φ : R2 → ℝ) := fun hm ↦
    (TauCeti.reducedBoundary_subset_frontier hy).2 (by
      rw [Ω.isOpen.interior_eq]; exact φ.tsupport_subset hm)
  have hev : (φ : R2 → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hpg0 : perpGradFn (φ : R2 → ℝ) y = 0 := by
    ext i; fin_cases i <;> simp [perpGradFn_def, partialDeriv, hev.fderiv_eq]
  simp [hpg0]

/-- For `χ ∈ 𝓓(⊤, ℝ)` and `HasDistTD2L1 Ω (smoothSMul χ u) G`, we have `G = 0` a.e. on
`Ω \ tsupport χ`. -/
theorem ae_td2_eq_zero_outside_tsupport {Ω : Opens R2} (χ : 𝓓((⊤ : Opens R2), ℝ))
    {u : W1p volume Ω 1} {G : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hG : HasDistTD2L1 Ω (smoothSMul χ u) G) :
    ∀ᵐ y ∂volume.restrict (Ω : Set R2), y ∉ tsupport (χ : R2 → ℝ) → G y = 0 := by
  let V : Set R2 := (Ω : Set R2) \ tsupport (χ : R2 → ℝ)
  have hV : IsOpen V := Ω.isOpen.sdiff (isClosed_tsupport _)
  have hGi_zero : ∀ k : Fin 2, ∀ᵐ y ∂volume.restrict V, G y k = 0 := fun k ↦ by
    have hGk : IntegrableOn (fun y : R2 ↦ G y k) (Ω : Set R2) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (L1.integrable_coeFn G)
    have hloc : LocallyIntegrableOn (fun y : R2 ↦ G y k) V volume :=
      (hGk.mono_set Set.sdiff_subset).locallyIntegrableOn
    rw [ae_restrict_iff' hV.measurableSet]
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφs ↦ ?_
    let θ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs.trans Set.sdiff_subset⟩
    have h0_t : ∫ y in (Ω : Set R2), W1p.value (smoothSMul χ u) y *
        (if k = 0 then td2Test0 Ω θ y else td2Test1 Ω θ y) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero R2 ℝ)
      filter_upwards [value_smoothSMul_ae χ u] with y hy
      rw [hy]
      by_cases hyt : y ∈ tsupport (χ : R2 → ℝ)
      · have hnot : y ∉ tsupport φ := fun hm ↦ (hφs hm).2 hyt
        have hev : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hld1 : ∀ j : Fin 2, (fun z ↦ lineDeriv ℝ φ z
            (EuclideanSpace.single j 1)) =ᶠ[𝓝 y] 0 := fun j ↦ by
          filter_upwards [eventually_eventually_nhds.mpr hev] with z hz
          have hfz : fderiv ℝ φ z = 0 := by simpa using Filter.EventuallyEq.fderiv_eq hz
          rw [((hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
            one_ne_zero z).lineDeriv_eq_fderiv, hfz]
          simp
        have h0c : HasFDerivAt (fun _ : R2 ↦ (0 : ℝ)) (0 : R2 →L[ℝ] ℝ) y :=
          hasFDerivAt_const (0 : ℝ) y
        have htd0 : td2Test0 Ω θ y = 0 := by
          have h := ((h0c.congr_of_eventuallyEq (hld1 1)).hasLineDerivAt
            (EuclideanSpace.single 0 (1 : ℝ))).lineDeriv
          have h0eq : (fun z : R2 ↦ lineDeriv ℝ (θ : R2 → ℝ) z
              (EuclideanSpace.single 1 (1 : ℝ))) =
              fun z : R2 ↦ lineDeriv ℝ φ z (EuclideanSpace.single 1 (1 : ℝ)) := rfl
          simp only [td2Test0, h0eq, h]; simp
        have htd1 : td2Test1 Ω θ y = 0 := by
          have h0' := ((h0c.congr_of_eventuallyEq (hld1 0)).hasLineDerivAt
            (EuclideanSpace.single 0 (1 : ℝ))).lineDeriv
          have h1' := ((h0c.congr_of_eventuallyEq (hld1 1)).hasLineDerivAt
            (EuclideanSpace.single 1 (1 : ℝ))).lineDeriv
          have h0eq : (fun z : R2 ↦ lineDeriv ℝ (θ : R2 → ℝ) z
              (EuclideanSpace.single 0 (1 : ℝ))) =
              fun z : R2 ↦ lineDeriv ℝ φ z (EuclideanSpace.single 0 (1 : ℝ)) := rfl
          have h1eq : (fun z : R2 ↦ lineDeriv ℝ (θ : R2 → ℝ) z
              (EuclideanSpace.single 1 (1 : ℝ))) =
              fun z : R2 ↦ lineDeriv ℝ φ z (EuclideanSpace.single 1 (1 : ℝ)) := rfl
          simp only [td2Test1, h0eq, h1eq, h0', h1']; simp
        fin_cases k <;> simp [htd0, htd1]
      · rw [image_eq_zero_of_notMem_tsupport hyt, zero_mul, zero_mul]
    have hG_eq : ∫ y : R2, φ y • G y k ∂volume =
        ∫ y in (Ω : Set R2), θ y * G y k := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hmem : y ∈ (Ω : Set R2)
      · simp [θ, indicator_of_mem hmem, smul_eq_mul]
      · have hnot : y ∉ tsupport φ := fun hm ↦ hmem (hφs hm).1
        simp [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport hnot]
    rw [hG_eq]
    fin_cases k
    · change ∫ y in (Ω : Set R2), θ y * G y 0 = 0
      rw [← hG.1 θ]; simpa using h0_t
    · change ∫ y in (Ω : Set R2), θ y * G y 1 = 0
      rw [← hG.2 θ]; simpa using h0_t
  have hae : ∀ᵐ y ∂volume.restrict V, G y = 0 := by
    filter_upwards [hGi_zero 0, hGi_zero 1] with y h0 h1
    ext k; fin_cases k <;> assumption
  rw [ae_restrict_iff' hV.measurableSet] at hae
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hae] with y hy hyΩ hnot
  exact hy ⟨hyΩ, hnot⟩

lemma exists_inner_cylinder_of_compact {K : Set R2} (hK : IsCompact K)
    {Φ : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsub : K ⊆ Φ ⁻¹' TauCeti.normalCylinder a b) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
      K ⊆ Φ ⁻¹' TauCeti.normalCylinder a' b' := by
  by_cases hne : K.Nonempty
  · have hc1 : Continuous (fun x : R2 ↦ |(Φ x).fst|) :=
      continuous_abs.comp ((WithLp.continuous_fst _ _ _).comp Φ.continuous)
    have hc2 : Continuous (fun x : R2 ↦ |(Φ x).snd|) :=
      continuous_abs.comp ((WithLp.continuous_snd _ _ _).comp Φ.continuous)
    obtain ⟨x₁, hx₁, hm₁⟩ := hK.exists_isMaxOn hne hc1.continuousOn
    obtain ⟨x₂, hx₂, hm₂⟩ := hK.exists_isMaxOn hne hc2.continuousOn
    have ha1 : |(Φ x₁).fst| < a := by
      have := TauCeti.mem_normalCylinder.mp (hsub hx₁)
      exact abs_lt.mpr ⟨this.1, this.2.1⟩
    have hb1 : |(Φ x₂).snd| < b := by
      have := (TauCeti.mem_normalCylinder.mp (hsub hx₂)).2.2
      simpa only [Real.norm_eq_abs] using this
    refine ⟨(|(Φ x₁).fst| + a) / 2, (|(Φ x₂).snd| + b) / 2,
      by linarith [abs_nonneg (Φ x₁).fst], by linarith,
      by linarith [abs_nonneg (Φ x₂).snd], by linarith, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, TauCeti.mem_normalCylinder]
    have h1 : |(Φ x).fst| < (|(Φ x₁).fst| + a) / 2 :=
      lt_of_le_of_lt (hm₁ hx) (by linarith)
    have h2 : |(Φ x).snd| < (|(Φ x₂).snd| + b) / 2 :=
      lt_of_le_of_lt (hm₂ hx) (by linarith)
    exact ⟨(abs_lt.mp h1).1, (abs_lt.mp h1).2, by rwa [Real.norm_eq_abs]⟩
  · exact ⟨a / 2, b / 2, by linarith, by linarith, by linarith, by linarith,
      fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

lemma norm_stressNormal_le {Z : R2 → R2} {x ν : R2} {MZ : ℝ}
    (hZ : ‖Z x‖ ≤ MZ) (hν : ‖ν‖ ≤ 1) : ‖stressNormal Z x ν‖ ≤ 2 * max MZ 0 := by
  have hM0 : 0 ≤ max MZ 0 := le_max_right _ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [stressNormal, mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs]
  have hsqZ : Z x 0 ^ 2 + Z x 1 ^ 2 ≤ max MZ 0 ^ 2 := by
    have := EuclideanSpace.norm_sq_eq (Z x)
    rw [Fin.sum_univ_two] at this
    have hle : ‖Z x‖ ^ 2 ≤ max MZ 0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hZ.trans (le_max_left _ _)) 2
    simpa [Real.norm_eq_abs, sq_abs] using this.symm.trans_le hle
  have hsqν : ν 0 ^ 2 + ν 1 ^ 2 ≤ 1 := by
    have := EuclideanSpace.norm_sq_eq ν
    rw [Fin.sum_univ_two] at this
    have hle : ‖ν‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hν 2
    simpa [Real.norm_eq_abs, sq_abs] using this.symm.trans_le hle
  nlinarith [sq_nonneg (Z x 0 * ν 0 - Z x 1 * ν 1), sq_nonneg (Z x 1 * ν 0 + Z x 0 * ν 1),
    sq_nonneg (Z x 0 * ν 1 + Z x 1 * ν 0), sq_nonneg (Z x 0 * ν 0 + Z x 1 * ν 1)]

lemma exists_smooth_1d_cutoff {a r : ℝ} (hr : 0 ≤ r) (hra : r < a) :
    ∃ χ₁ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ₁ ∧ HasCompactSupport χ₁ ∧
      (∀ s : ℝ, |s| ≤ r → χ₁ s = 1) ∧ tsupport χ₁ ⊆ Ioo (-a) a := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨(r + a) / 2, (r + 3 * a) / 4, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun s hs ↦ b.one_of_mem_closedBall ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    dsimp only [b]; linarith
  · rw [b.tsupport_eq]
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    dsimp only [b] at hs
    exact abs_lt.mp (by linarith)

/-! ### 2. Oblique `L¹` Trace Estimate on a Lipschitz Chart Graph -/

/-- For any `v ∈ C²(ℝ²)` and any Lipschitz boundary chart `(L, Φ, φ, a, b)` of a bounded open
set `Ω` with `2 * L * b < a` and `0 < b'' < b`, the boundary trace `y ↦ D^⊥ v(γ y)` on
`Ioo (-b'') b''` is bounded in `L¹` by `C(L, ρ) (‖D^⊥ v‖_{L¹(Ω)} + ‖TD² v‖_{L¹(Ω)})`. -/
theorem oblique_trace_l1_le {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {L : ℝ≥0} {Φ : R2 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {φ : ℝ → ℝ} {a b b'' : ℝ}
    (hchart : (Ω : Set R2).IsLipschitzChartWith L Φ φ a b)
    (hab : 2 * (L : ℝ) * b < a) (hb''_pos : 0 < b'') (hb''_lt : b'' < b)
    {v : R2 → ℝ} (hv : ContDiff ℝ 2 v) :
    let ε₀ : ℝ := 1 / (2 * ((L : ℝ) + 1))
    let ρ : ℝ := min ((a - 2 * (L : ℝ) * b) / 4) ((b - b'') / (2 * ε₀))
    let γ : ℝ → R2 := fun y ↦ Φ.symm (TauCeti.normalGraphEmbedding φ y)
    ∫ y in Ioo (-b'') b'', ‖perpGradFn v (γ y)‖ ≤
      4 * (1 + 1 / ε₀) * ((1 / ρ) * (1 + ε₀) * (∫ x in (Ω : Set R2), ‖perpGradFn v x‖) +
        ((1 + ε₀ ^ 2) / 2) * (∫ x in (Ω : Set R2), ‖td2Classical v x‖)) := by
  intro ε₀ ρ γ
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hε₀_pos : 0 < ε₀ := by positivity
  have hρ_pos : 0 < ρ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hρ_a : ρ ≤ (a - 2 * (L : ℝ) * b) / 4 := min_le_left _ _
  have hρ_b : ε₀ * ρ ≤ (b - b'') / 2 := by
    have h1 := min_le_right ((a - 2 * (L : ℝ) * b) / 4) ((b - b'') / (2 * ε₀))
    calc ε₀ * ρ ≤ ε₀ * ((b - b'') / (2 * ε₀)) := mul_le_mul_of_nonneg_left h1 hε₀_pos.le
      _ = (b - b'') / 2 := by field_simp
  have hbd_c : IsCompact (closure (Ω : Set R2)) := hbd.isCompact_closure
  have hγ_cont : Continuous γ := by
    have heq : γ = fun y ↦ Φ.symm (WithLp.toLp 2 (φ y, y)) := by
      funext y
      dsimp only [γ]
      rw [TauCeti.normalGraphEmbedding_apply]
    rw [heq]
    exact Φ.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (hchart.toIsLipschitzChart.lipschitzWith.continuous.prodMk continuous_id))
  let I : Set ℝ := Ioo (-b'') b''
  have hstrip_map_Ω : ∀ {z : WithLp 2 (ℝ × ℝ)},
      φ z.snd < z.fst ∧ z.fst < φ z.snd + (3 / 2 : ℝ) * ρ ∧ |z.snd| < b'' + ε₀ * ρ →
      Φ.symm z ∈ (Ω : Set R2) := by
    intro z hz
    have hφz : |φ z.snd| ≤ (L : ℝ) * b := by
      have h := hchart.toIsLipschitzChart.lipschitzWith.dist_le_mul z.snd 0
      rw [hchart.apply_zero] at h
      simp only [Real.dist_eq, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2.2, hρ_b]) hL_nn)
    have hzC : z ∈ TauCeti.normalCylinder a b := by
      rw [TauCeti.mem_normalCylinder]
      have h1 := abs_le.mp hφz
      refine ⟨by linarith [hz.1], by linarith [hz.2.1, hρ_a], ?_⟩
      rw [Real.norm_eq_abs]; linarith [hz.2.2, hρ_b]
    exact (hchart.toIsLipschitzChart.mem_iff (by simpa using hzC)).mpr (by simpa using hz.1)
  have hmp_Φ : MeasurePreserving Φ.symm
      (Measure.map (WithLp.toLp 2) (volume.prod volume)) volume := by
    have hmp_toLp : Measure.map (WithLp.toLp 2) (volume.prod volume) =
        (volume : Measure (WithLp 2 (ℝ × ℝ))) :=
      (WithLp.volume_preserving_toLp ℝ ℝ).map_eq
    rw [hmp_toLp]
    have haff : (Φ.symm : WithLp 2 (ℝ × ℝ) → R2) =
        (fun x ↦ x + Φ.symm 0) ∘ Φ.symm.linearIsometryEquiv := by
      funext z
      simpa only [Function.comp_def, vadd_eq_add, add_zero] using Φ.symm.map_vadd 0 z
    rw [haff]
    exact (MeasureTheory.measurePreserving_add_right volume (Φ.symm 0)).comp
      Φ.symm.linearIsometryEquiv.measurePreserving
  let Ψ : R2 ≃ₗᵢ[ℝ] R2 := Φ.linearIsometryEquiv.trans euclid2ToProd.symm
  let C : ℝ := 1 + 1 / ε₀
  let D : ℝ := (1 / ρ) * (1 + ε₀)
  let K : ℝ := (1 + ε₀ ^ 2) / 2
  have hpt : ∀ y ∈ I, ‖perpGradFn v (γ y)‖ ≤
      C * (∑ s : Bool,
        let σ : ℝ := if s then 1 else -1
        let V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
        (1 / ρ) * (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
        (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) := by
    intro y _
    have h1 := norm_le_oblique_pair (Ψ (perpGradFn v (γ y))) hε₀_pos
    rw [Ψ.norm_map] at h1
    have hV_eq : ∀ σ : ℝ,
        Ψ.symm (mkR2 1 (σ * ε₀)) =
          Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀)) := fun σ ↦ by
      simp [Ψ, euclid2ToProd]
    have h0 : |⟪Ψ (perpGradFn v (γ y)), mkR2 1 ε₀⟫_ℝ| =
        |⟪perpGradFn v (γ y),
          Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, (1 : ℝ) * ε₀))⟫_ℝ| := by
      have hi := Ψ.inner_map_map (perpGradFn v (γ y)) (Ψ.symm (mkR2 1 ε₀))
      rw [LinearIsometryEquiv.apply_symm_apply] at hi
      exact congrArg abs (hi.trans (by
        have hv1 := hV_eq 1
        rw [one_mul] at hv1
        rw [hv1, one_mul]))
    have h2 : |⟪Ψ (perpGradFn v (γ y)), mkR2 1 (-ε₀)⟫_ℝ| =
        |⟪perpGradFn v (γ y),
          Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, (-1 : ℝ) * ε₀))⟫_ℝ| := by
      have hi := Ψ.inner_map_map (perpGradFn v (γ y)) (Ψ.symm (mkR2 1 (-ε₀)))
      rw [LinearIsometryEquiv.apply_symm_apply] at hi
      exact congrArg abs (hi.trans (by
        have hv2 := hV_eq (-1)
        rw [neg_one_mul] at hv2
        rw [hv2, neg_one_mul]))
    rw [h0, h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Fintype.sum_bool]
    exact add_le_add (abs_inner_perpGrad_le_avg_strip hv (γ y) _ hρ_pos)
      (abs_inner_perpGrad_le_avg_strip hv (γ y) _ hρ_pos)
  have hV_norm_sq : ∀ σ : ℝ, |σ| = 1 →
      ‖Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))‖ ^ 2 = 1 + ε₀ ^ 2 := fun σ hσ ↦ by
    rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hV_norm_le : ∀ σ : ℝ, |σ| = 1 →
      ‖Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))‖ ≤ 1 + ε₀ := fun σ hσ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hV_norm_sq σ hσ]
    nlinarith
  have hstrip_side : ∀ (s : Bool),
      let σ : ℝ := if s then 1 else -1
      let V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
      ∫ y in I, ((1 / ρ) * (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
        (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) ≤
      2 * (D * (∫ x in (Ω : Set R2), ‖perpGradFn v x‖) +
        K * (∫ x in (Ω : Set R2), ‖td2Classical v x‖)) := by
    intro s σ V
    have hσ : |σ| = 1 := by cases s <;> simp [σ]
    have hpt_add : ∀ (y τ : ℝ), γ y + τ • V =
        Φ.symm (WithLp.toLp 2 (φ y + τ, y + σ * ε₀ * τ)) := fun y τ ↦ by
      apply Φ.injective
      simp only [AffineIsometryEquiv.apply_symm_apply]
      have hmap : Φ (γ y + τ • V) = τ • Φ.linearIsometryEquiv V +ᵥ Φ (γ y) := by
        simpa only [vadd_eq_add, add_comm, map_smul] using Φ.map_vadd (γ y) (τ • V)
      rw [hmap]
      apply WithLp.ofLp_injective 2
      ext1 <;> simp [γ, V] <;> ring
    have hlint : ∀ {f : R2 → R2}, Continuous f →
        ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ, ENNReal.ofReal ‖f (γ y + τ • V)‖ ≤
        2 * ∫⁻ x in (Ω : Set R2), ENNReal.ofReal ‖f x‖ := fun {f} hf ↦ by
      have hF_meas : Measurable (fun z : WithLp 2 (ℝ × ℝ) ↦ ENNReal.ofReal ‖f (Φ.symm z)‖) :=
        ENNReal.continuous_ofReal.measurable.comp
          (continuous_norm.measurable.comp (hf.measurable.comp Φ.symm.continuous.measurable))
      have hst := lintegral_oblique_strip_le hchart.toIsLipschitzChart.lipschitzWith hσ
        hb''_pos hρ_pos hF_meas
      have heq_l : ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ, ENNReal.ofReal ‖f (γ y + τ • V)‖ =
          ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ,
            ENNReal.ofReal ‖f (Φ.symm (WithLp.toLp 2 (φ y + τ, y + σ * ε₀ * τ)))‖ := by
        congr 1; funext y; congr 1; funext τ; rw [hpt_add y τ]
      rw [heq_l]
      refine hst.trans (mul_le_mul_right ?_ 2)
      calc ∫⁻ z in {z : WithLp 2 (ℝ × ℝ) |
              φ z.snd < z.fst ∧ z.fst < φ z.snd + (3 / 2 : ℝ) * ρ ∧ |z.snd| < b'' + ε₀ * ρ},
            ENNReal.ofReal ‖f (Φ.symm z)‖ ∂(Measure.map (WithLp.toLp 2) (volume.prod volume))
          ≤ ∫⁻ z in Φ.symm ⁻¹' (Ω : Set R2),
            ENNReal.ofReal ‖f (Φ.symm z)‖ ∂(Measure.map (WithLp.toLp 2) (volume.prod volume)) :=
            lintegral_mono_set (fun z hz ↦ hstrip_map_Ω hz)
        _ = ∫⁻ x in (Ω : Set R2), ENNReal.ofReal ‖f x‖ := by
            rw [← hmp_Φ.setLIntegral_comp_preimage_emb Φ.symm.toHomeomorph.measurableEmbedding]
    have hcont_int : ∀ {g : ℝ → ℝ → ℝ}, Continuous (Function.uncurry g) →
        IntegrableOn (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..ρ, g y τ) I volume := fun {g} hg ↦ by
      have hprod : Integrable (Function.uncurry g)
          ((volume.restrict (Icc (-b'') b'')).prod (volume.restrict (Icc (0 : ℝ) ρ))) := by
        rw [Measure.prod_restrict]
        exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hint : IntegrableOn (fun y : ℝ ↦ ∫ τ in Icc (0 : ℝ) ρ, g y τ) (Icc (-b'') b'') volume :=
        hprod.integral_prod_left
      refine (hint.mono_set Ioo_subset_Icc_self).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hρ_pos.le, integral_Icc_eq_integral_Ioc]
    have h1_int : ∫ y in I, (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) ≤
        2 * (1 + ε₀) * ∫ x in (Ω : Set R2), ‖perpGradFn v x‖ := by
      have hpg_i : IntegrableOn (fun x ↦ ‖perpGradFn v x‖) (Ω : Set R2) volume :=
        ((continuous_perpGradFn_of_two hv).continuousOn.integrableOn_compact hbd_c).mono_set
          subset_closure |>.norm
      have hle_nn : ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ,
          ENNReal.ofReal |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ| ≤
          ENNReal.ofReal (2 * (1 + ε₀) * ∫ x in (Ω : Set R2), ‖perpGradFn v x‖) := by
        calc _ ≤ ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ,
              ENNReal.ofReal (1 + ε₀) * ENNReal.ofReal ‖perpGradFn v (γ y + τ • V)‖ := by
              refine lintegral_mono fun y ↦ lintegral_mono fun τ ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
                ((mul_le_mul_of_nonneg_left (hV_norm_le σ hσ) (norm_nonneg _)).trans_eq
                  (mul_comm _ _)))
          _ = ENNReal.ofReal (1 + ε₀) *
              ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ, ENNReal.ofReal ‖perpGradFn v (γ y + τ • V)‖ := by
              have hτm : ∀ y : ℝ, Measurable fun τ : ℝ ↦
                  ENNReal.ofReal ‖perpGradFn v (γ y + τ • V)‖ := fun y ↦
                ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp
                  ((continuous_perpGradFn_of_two hv).measurable.comp
                    (continuous_const.add (continuous_id.smul continuous_const)).measurable))
              simp_rw [lintegral_const_mul _ (hτm _)]
              rw [lintegral_const_mul']
              exact ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (1 + ε₀) *
              (2 * ∫⁻ x in (Ω : Set R2), ENNReal.ofReal ‖perpGradFn v x‖) :=
              mul_le_mul_right (hlint (continuous_perpGradFn_of_two hv)) _
          _ = ENNReal.ofReal (2 * (1 + ε₀) * ∫ x in (Ω : Set R2), ‖perpGradFn v x‖) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hpg_i (ae_of_all _ fun _ ↦ norm_nonneg _),
                show 2 * (1 + ε₀) * ∫ x in (Ω : Set R2), ‖perpGradFn v x‖ =
                  (1 + ε₀) * (2 * ∫ x in (Ω : Set R2), ‖perpGradFn v x‖) by ring,
                ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_ofNat]
      have hi1 : IntegrableOn (fun y : ℝ ↦
          ∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) I volume :=
        hcont_int (g := fun y τ ↦ |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|)
          (continuous_abs.comp (((continuous_perpGradFn_of_two hv).comp
            ((hγ_cont.comp continuous_fst).add
              (continuous_snd.smul continuous_const))).inner continuous_const))
      have hLHS_eq : ENNReal.ofReal
          (∫ y in I, ∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) ≤
          ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ,
            ENNReal.ofReal |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ| := by
        rw [ofReal_integral_eq_lintegral_ofReal hi1
          (ae_of_all _ fun y ↦ intervalIntegral.integral_nonneg hρ_pos.le fun _ _ ↦ abs_nonneg _)]
        refine lintegral_mono fun y ↦ ?_
        have hiy : IntegrableOn (fun τ : ℝ ↦ |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|)
            (Ioo 0 ρ) volume :=
          ((continuous_abs.comp (((continuous_perpGradFn_of_two hv).comp
            (continuous_const.add (continuous_id.smul continuous_const))).inner
            continuous_const)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioo_subset_Icc_self
        rw [intervalIntegral.integral_of_le hρ_pos.le, integral_Ioc_eq_integral_Ioo]
        exact (ofReal_integral_eq_lintegral_ofReal hiy (ae_of_all _ fun _ ↦ abs_nonneg _)).le
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))).mp
        (hle_nn.trans' hLHS_eq)
    have h2_int : ∫ y in I, (∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) ≤
        2 * ∫ x in (Ω : Set R2), ‖td2Classical v x‖ := by
      have htd_i : IntegrableOn (fun x ↦ ‖td2Classical v x‖) (Ω : Set R2) volume :=
        ((continuous_td2Classical_of_two hv).continuousOn.integrableOn_compact hbd_c).mono_set
          subset_closure |>.norm
      have hle_nn : ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ,
          ENNReal.ofReal ‖td2Classical v (γ y + τ • V)‖ ≤
          ENNReal.ofReal (2 * ∫ x in (Ω : Set R2), ‖td2Classical v x‖) := by
        calc _ ≤ 2 * ∫⁻ x in (Ω : Set R2), ENNReal.ofReal ‖td2Classical v x‖ :=
              hlint (continuous_td2Classical_of_two hv)
          _ = ENNReal.ofReal (2 * ∫ x in (Ω : Set R2), ‖td2Classical v x‖) := by
              rw [← ofReal_integral_eq_lintegral_ofReal htd_i (ae_of_all _ fun _ ↦ norm_nonneg _),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
      have hi2 : IntegrableOn (fun y : ℝ ↦
          ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) I volume :=
        hcont_int (g := fun y τ ↦ ‖td2Classical v (γ y + τ • V)‖)
          (continuous_norm.comp ((continuous_td2Classical_of_two hv).comp
            ((hγ_cont.comp continuous_fst).add (continuous_snd.smul continuous_const))))
      have hLHS_eq : ENNReal.ofReal
          (∫ y in I, ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) ≤
          ∫⁻ y in I, ∫⁻ τ in Ioo (0 : ℝ) ρ,
            ENNReal.ofReal ‖td2Classical v (γ y + τ • V)‖ := by
        rw [ofReal_integral_eq_lintegral_ofReal hi2
          (ae_of_all _ fun y ↦ intervalIntegral.integral_nonneg hρ_pos.le fun _ _ ↦ norm_nonneg _)]
        refine lintegral_mono fun y ↦ ?_
        have hiy : IntegrableOn (fun τ : ℝ ↦ ‖td2Classical v (γ y + τ • V)‖) (Ioo 0 ρ) volume :=
          (((continuous_td2Classical_of_two hv).comp
            (continuous_const.add (continuous_id.smul continuous_const))).norm.continuousOn
            |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        rw [intervalIntegral.integral_of_le hρ_pos.le, integral_Ioc_eq_integral_Ioo]
        exact (ofReal_integral_eq_lintegral_ofReal hiy (ae_of_all _ fun _ ↦ norm_nonneg _)).le
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))).mp
        (hle_nn.trans' hLHS_eq)
    have hterm1_i : IntegrableOn (fun y ↦ (1 / ρ) *
        ∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) I volume :=
      (hcont_int (g := fun y τ ↦ |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|)
        (continuous_abs.comp (((continuous_perpGradFn_of_two hv).comp
          ((hγ_cont.comp continuous_fst).add
            (continuous_snd.smul continuous_const))).inner continuous_const))).const_mul (1 / ρ)
    have hterm2_i : IntegrableOn (fun y ↦ (‖V‖ ^ 2 / 2) *
        ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) I volume :=
      (hcont_int (g := fun y τ ↦ ‖td2Classical v (γ y + τ • V)‖)
        (continuous_norm.comp ((continuous_td2Classical_of_two hv).comp
          ((hγ_cont.comp continuous_fst).add
            (continuous_snd.smul continuous_const))))).const_mul (‖V‖ ^ 2 / 2)
    rw [integral_add hterm1_i hterm2_i, integral_const_mul, integral_const_mul, hV_norm_sq σ hσ]
    calc (1 / ρ) * (∫ y in I, ∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
          (1 + ε₀ ^ 2) / 2 * (∫ y in I, ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖)
        ≤ (1 / ρ) * (2 * (1 + ε₀) * ∫ x in (Ω : Set R2), ‖perpGradFn v x‖) +
          (1 + ε₀ ^ 2) / 2 * (2 * ∫ x in (Ω : Set R2), ‖td2Classical v x‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_int (by positivity))
            (mul_le_mul_of_nonneg_left h2_int (by positivity))
      _ = 2 * (D * (∫ x in (Ω : Set R2), ‖perpGradFn v x‖) +
          K * (∫ x in (Ω : Set R2), ‖td2Classical v x‖)) := by
          simp only [D, K]; ring
  have hterm_s_i : ∀ s : Bool, IntegrableOn (fun y ↦
      let σ : ℝ := if s then 1 else -1
      let V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
      (1 / ρ) * (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
      (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) I volume := by
    intro s
    set σ : ℝ := if s then 1 else -1
    set V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
    have hcont_int : ∀ {g : ℝ → ℝ → ℝ}, Continuous (Function.uncurry g) →
        IntegrableOn (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..ρ, g y τ) I volume := fun {g} hg ↦ by
      have hprod : Integrable (Function.uncurry g)
          ((volume.restrict (Icc (-b'') b'')).prod (volume.restrict (Icc (0 : ℝ) ρ))) := by
        rw [Measure.prod_restrict]
        exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hint : IntegrableOn (fun y : ℝ ↦ ∫ τ in Icc (0 : ℝ) ρ, g y τ) (Icc (-b'') b'') volume :=
        hprod.integral_prod_left
      refine (hint.mono_set Ioo_subset_Icc_self).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hρ_pos.le, integral_Icc_eq_integral_Ioc]
    exact ((hcont_int (g := fun y τ ↦ |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|)
        (continuous_abs.comp (((continuous_perpGradFn_of_two hv).comp
          ((hγ_cont.comp continuous_fst).add
            (continuous_snd.smul continuous_const))).inner
          continuous_const))).const_mul (1 / ρ)).add
      ((hcont_int (g := fun y τ ↦ ‖td2Classical v (γ y + τ • V)‖)
        (continuous_norm.comp ((continuous_td2Classical_of_two hv).comp
          ((hγ_cont.comp continuous_fst).add
            (continuous_snd.smul continuous_const))))).const_mul (‖V‖ ^ 2 / 2))
  have hsum_i : IntegrableOn (fun y ↦ ∑ s : Bool,
      let σ : ℝ := if s then 1 else -1
      let V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
      (1 / ρ) * (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
      (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) I volume := by
    simp only [Fintype.sum_bool]
    exact (hterm_s_i true).add (hterm_s_i false)
  have hLHS_i : IntegrableOn (fun y ↦ ‖perpGradFn v (γ y)‖) I volume :=
    (((continuous_perpGradFn_of_two hv).comp hγ_cont).norm.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc ∫ y in I, ‖perpGradFn v (γ y)‖
      ≤ ∫ y in I, C * ∑ s : Bool,
          let σ : ℝ := if s then 1 else -1
          let V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
          (1 / ρ) * (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
          (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖ :=
        setIntegral_mono_on hLHS_i (hsum_i.const_mul C) measurableSet_Ioo hpt
    _ = C * ∑ s : Bool,
          let σ : ℝ := if s then 1 else -1
          let V : R2 := Φ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, σ * ε₀))
          ∫ y in I, ((1 / ρ) * (∫ τ in (0 : ℝ)..ρ, |⟪perpGradFn v (γ y + τ • V), V⟫_ℝ|) +
            (‖V‖ ^ 2 / 2) * ∫ τ in (0 : ℝ)..ρ, ‖td2Classical v (γ y + τ • V)‖) := by
        rw [integral_const_mul]
        congr 1
        simp only [Fintype.sum_bool]
        exact integral_add (hterm_s_i true) (hterm_s_i false)
    _ ≤ C * ∑ _s : Bool, 2 * (D * (∫ x in (Ω : Set R2), ‖perpGradFn v x‖) +
          K * (∫ x in (Ω : Set R2), ‖td2Classical v x‖)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hstrip_side s) (by positivity)
    _ = 4 * (1 + 1 / ε₀) * ((1 / ρ) * (1 + ε₀) * (∫ x in (Ω : Set R2), ‖perpGradFn v x‖) +
          ((1 + ε₀ ^ 2) / 2) * (∫ x in (Ω : Set R2), ‖td2Classical v x‖)) := by
        simp only [Fintype.sum_bool, C, D, K]; ring

end Papers.arxiv_2611_07837
