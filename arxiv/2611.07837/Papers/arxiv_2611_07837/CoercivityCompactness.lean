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

public import Papers.arxiv_2611_07837.BDCompactnessCover
public import Papers.arxiv_2611_07837.KernelBoundary

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Section 4.5: Normalization, Compactness at Fixed Trace, and Coercivity

Formalizes Section 4.5 of `arXiv:2611.07837v2`:

* `example_4_3_disk_coercivity_failure` (Example 4.3, `ex:dense_disk_kernel`): on a disk,
  `ψ_n = ψ_b + n q₀` lies in `𝒜`, preserves the energy `J[ψ_n] = J[ψ_b]`, and has
  `‖ψ_n‖_{L¹(Ω)} → +∞`.
* `claim_1_fixed_trace_compactness` (Claim 1, `cl:fixed_trace_compactness`): on a bounded Lipschitz
  domain, a sequence in `𝒳_T(Ω)` sharing a fixed trace with uniformly bounded
  `‖Du_n‖_{L¹(Ω)} + |TD²u_n|(Ω)` admits a subsequence converging strongly in `W^{1,1}(Ω)`.
* `kernelProj` (`P₀`), `normalizeStream` (`ψ̂ = ψ - P₀ ψ`), invariance `(4.16)`, and
  `remark_4_5_disk_normalization` (Remark 4.5).
* `proposition_4_4_coercivity` (Proposition 4.4, `prop:dense_coercivity`): both the zero-trace
  estimate `‖u - P₀ u‖_{W^{1,1}} ≤ C₀ |TD²u|(Ω)` and the prescribed-trace estimate
  `‖ψ - P₀ ψ‖_{W^{1,1}} ≤ C (1 + |TD²ψ|(Ω))`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Elementary `W^{1,1}(Ω)` Norm & Measure Helpers -/

theorem w1p_norm_value_le {Ω : Opens R2} (u : W1p volume Ω 1) :
    ‖W1p.value u‖ ≤ ‖u‖ := by
  have hv_m : AEStronglyMeasurable (W1p.value u) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  have hu_m : AEStronglyMeasurable (u : Sobolev1JetLp volume Ω 1) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  rw [show ‖u‖ = ‖(u : Sobolev1JetLp volume Ω 1)‖ from rfl, Lp.norm_def, Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm hv_m, eLpNorm_one_eq_lintegral_eNorm hu_m,
    ← integral_norm_eq_lintegral_eNorm hv_m, ← integral_norm_eq_lintegral_eNorm hu_m]
  refine integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
    (memLp_one_iff_integrable.mp (Lp.memLp _)).norm ?_
  filter_upwards [W1p.value_apply_ae u] with x hx
  rw [hx]
  have hsq : ‖((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 =
      ‖WithLp.fst ((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 +
      ‖WithLp.snd ((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg ((u : Sobolev1JetLp volume Ω 1) x),
    norm_nonneg (WithLp.fst ((u : Sobolev1JetLp volume Ω 1) x)),
    norm_nonneg (WithLp.snd ((u : Sobolev1JetLp volume Ω 1) x))]

theorem w1p_norm_gradient_le {Ω : Opens R2} (u : W1p volume Ω 1) :
    ‖W1p.gradient u‖ ≤ ‖u‖ := by
  have hg_m : AEStronglyMeasurable (W1p.gradient u) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  have hu_m : AEStronglyMeasurable (u : Sobolev1JetLp volume Ω 1) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  rw [show ‖u‖ = ‖(u : Sobolev1JetLp volume Ω 1)‖ from rfl, Lp.norm_def, Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm hg_m, eLpNorm_one_eq_lintegral_eNorm hu_m,
    ← integral_norm_eq_lintegral_eNorm hg_m, ← integral_norm_eq_lintegral_eNorm hu_m]
  refine integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
    (memLp_one_iff_integrable.mp (Lp.memLp _)).norm ?_
  filter_upwards [W1p.gradient_apply_ae u] with x hx
  rw [hx]
  have hsq : ‖((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 =
      ‖WithLp.fst ((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 +
      ‖WithLp.snd ((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg ((u : Sobolev1JetLp volume Ω 1) x),
    norm_nonneg (WithLp.fst ((u : Sobolev1JetLp volume Ω 1) x)),
    norm_nonneg (WithLp.snd ((u : Sobolev1JetLp volume Ω 1) x))]

theorem w1p_norm_le_add {Ω : Opens R2} (u : W1p volume Ω 1) :
    ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ := by
  rw [show ‖u‖ = ‖(u : Sobolev1JetLp volume Ω 1)‖ from rfl,
    Lp.norm_def, Lp.norm_def, Lp.norm_def]
  have hv_m : AEStronglyMeasurable (W1p.value u) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  have hg_m : AEStronglyMeasurable (W1p.gradient u) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  have hu_m : AEStronglyMeasurable (u : Sobolev1JetLp volume Ω 1) (volume.restrict (Ω : Set R2)) :=
    Lp.aestronglyMeasurable _
  rw [eLpNorm_one_eq_lintegral_eNorm hu_m, eLpNorm_one_eq_lintegral_eNorm hv_m,
    eLpNorm_one_eq_lintegral_eNorm hg_m, ← integral_norm_eq_lintegral_eNorm hu_m,
    ← integral_norm_eq_lintegral_eNorm hv_m, ← integral_norm_eq_lintegral_eNorm hg_m,
    ← integral_add (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
      (memLp_one_iff_integrable.mp (Lp.memLp _)).norm]
  refine integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
    ((memLp_one_iff_integrable.mp (Lp.memLp _)).norm.add
      (memLp_one_iff_integrable.mp (Lp.memLp _)).norm) ?_
  filter_upwards [W1p.value_apply_ae u, W1p.gradient_apply_ae u] with x hv hg
  rw [hv, hg]
  have hsq : ‖((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 =
      ‖WithLp.fst ((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 +
      ‖WithLp.snd ((u : Sobolev1JetLp volume Ω 1) x)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg ((u : Sobolev1JetLp volume Ω 1) x),
    norm_nonneg (WithLp.fst ((u : Sobolev1JetLp volume Ω 1) x)),
    norm_nonneg (WithLp.snd ((u : Sobolev1JetLp volume Ω 1) x))]

theorem w1p_norm_value_eq_integral {Ω : Opens R2} (u : W1p volume Ω 1) :
    ‖W1p.value u‖ = ∫ x in (Ω : Set R2), ‖W1p.value u x‖ := by
  have hm := Lp.aestronglyMeasurable (W1p.value u)
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]

theorem w1p_norm_gradient_eq_integral {Ω : Opens R2} (u : W1p volume Ω 1) :
    ‖W1p.gradient u‖ = ∫ x in (Ω : Set R2), ‖W1p.gradient u x‖ := by
  have hm := Lp.aestronglyMeasurable (W1p.gradient u)
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]

/-- `td2Test0 Ω φ` is continuous with compact support. -/
theorem td2Test0_cont_cpt (Ω : Opens R2) (φ : 𝓓(Ω, ℝ)) :
    Continuous (td2Test0 Ω φ) ∧ HasCompactSupport (td2Test0 Ω φ) := by
  have hc1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) :=
    (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : td2Test0 Ω φ = fun x ↦
      2 * fderiv ℝ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 0 1) := by
    funext x; dsimp only [td2Test0]
    have h1 : (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) =
        fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1) :=
      funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
    rw [h1, (hc1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [heq]
  refine ⟨continuous_const.mul ((hc1.continuous_fderiv (by simp)).clm_apply continuous_const),
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ ?_⟩
  by_contra hnot
  have hts : tsupport (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) ⊆
      tsupport (φ : R2 → ℝ) :=
    closure_minimal (fun y hy ↦ tsupport_fderiv_subset ℝ (subset_tsupport _ (by
      intro h0; exact hy (by simp [h0])))) isClosed_closure
  have hts2 : x ∉ tsupport (fderiv ℝ
      (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))) :=
    fun h ↦ hnot (hts (tsupport_fderiv_subset ℝ h))
  exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hts2]; simp)

/-- `td2Test1 Ω φ` is continuous with compact support. -/
theorem td2Test1_cont_cpt (Ω : Opens R2) (φ : 𝓓(Ω, ℝ)) :
    Continuous (td2Test1 Ω φ) ∧ HasCompactSupport (td2Test1 Ω φ) := by
  have hp : ∀ j : Fin 2, Continuous (fun x ↦
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single j 1)) ∧
      HasCompactSupport (fun x ↦
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1)) := fun j ↦ by
    have hc1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1)) :=
      (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have heq : (fun x ↦
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1)) = fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1) := by
      funext x
      have h1 : (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1)) =
          fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1) :=
        funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [h1, (hc1.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [heq]
    refine ⟨(hc1.continuous_fderiv (by simp)).clm_apply continuous_const,
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ ?_⟩
    by_contra hnot
    have hts : tsupport (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1)) ⊆
        tsupport (φ : R2 → ℝ) :=
      closure_minimal (fun y hy ↦ tsupport_fderiv_subset ℝ (subset_tsupport _ (by
        intro h0; exact hy (by simp [h0])))) isClosed_closure
    have hts2 : x ∉ tsupport (fderiv ℝ
        (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))) :=
      fun h ↦ hnot (hts (tsupport_fderiv_subset ℝ h))
    exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hts2]; simp)
  exact ⟨(hp 0).1.sub (hp 1).1, (hp 0).2.sub (hp 1).2⟩

private lemma integrableOn_value_mul_of_cont_cpt {Ω : Opens R2} (u : W1p volume Ω 1)
    {g : R2 → ℝ} (hg : Continuous g ∧ HasCompactSupport g) :
    IntegrableOn (fun x ↦ W1p.value u x * g x) (Ω : Set R2) volume := by
  obtain ⟨B, hB⟩ := hg.2.exists_bound_of_continuous hg.1
  refine ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u))).norm.const_mul
    (max B 0)).mono'
    ((Lp.aestronglyMeasurable (W1p.value u)).mul hg.1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _)

/-- Adding an element of `zeroTraceKernel Ω` preserves `HasDistTD2Measure`. -/
theorem hasDistTD2Measure_add_kernel {Ω : Opens R2} {ψ q : W1p volume Ω 1}
    {μ : VectorMeasure Ω R2} (hψ : HasDistTD2Measure Ω ψ μ) (hq : q ∈ zeroTraceKernel Ω) :
    HasDistTD2Measure Ω (ψ + q) μ := by
  have hq0 := (mem_zeroTraceKernel_iff.mp hq).2
  refine ⟨hψ.1, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hadd : ∫ x in (Ω : Set R2), W1p.value (ψ + q) x * td2Test0 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x) +
        (∫ x in (Ω : Set R2), W1p.value q x * td2Test0 Ω φ x) := by
      refine (integral_congr_ae ?_).trans
        (integral_add (integrableOn_value_mul_of_cont_cpt ψ (td2Test0_cont_cpt Ω φ))
          (integrableOn_value_mul_of_cont_cpt q (td2Test0_cont_cpt Ω φ)))
      filter_upwards [W1p.value_add_ae ψ q] with x hx
      rw [hx]; dsimp only [Pi.add_apply]; ring
    have h0 : ∫ x in (Ω : Set R2), W1p.value q x * td2Test0 Ω φ x = 0 := by
      have := hq0.2.1 φ
      have hz : coordSignedMeasure (0 : VectorMeasure Ω R2) 0 = 0 := by
        ext s _; simp [coordSignedMeasure_apply]
      rw [hz] at this; exact this.trans (by simp)
    rw [hadd, h0, add_zero, hψ.2.1 φ]
  · have hadd : ∫ x in (Ω : Set R2), W1p.value (ψ + q) x * td2Test1 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x) +
        (∫ x in (Ω : Set R2), W1p.value q x * td2Test1 Ω φ x) := by
      refine (integral_congr_ae ?_).trans
        (integral_add (integrableOn_value_mul_of_cont_cpt ψ (td2Test1_cont_cpt Ω φ))
          (integrableOn_value_mul_of_cont_cpt q (td2Test1_cont_cpt Ω φ)))
      filter_upwards [W1p.value_add_ae ψ q] with x hx
      rw [hx]; dsimp only [Pi.add_apply]; ring
    have h0 : ∫ x in (Ω : Set R2), W1p.value q x * td2Test1 Ω φ x = 0 := by
      have := hq0.2.2 φ
      have hz : coordSignedMeasure (0 : VectorMeasure Ω R2) 1 = 0 := by
        ext s _; simp [coordSignedMeasure_apply]
      rw [hz] at this; exact this.trans (by simp)
    rw [hadd, h0, add_zero, hψ.2.2 φ]

private lemma variation_smul_le {X : Type*} [MeasurableSpace X]
    (c : ℝ) (μ : VectorMeasure X R2) :
    (c • μ).variation ≤ ENNReal.ofReal |c| • μ.variation :=
  Measure.le_iff.mpr fun E hE ↦
    VectorMeasure.variation_apply_le_of_forall_eNorm_le hE fun A _ _ ↦ by
      have h1 : ‖(c • μ) A‖ₑ = ENNReal.ofReal |c| * ‖μ A‖ₑ := by
        rw [smul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs]
      exact h1.le.trans (mul_le_mul_right (VectorMeasure.eNorm_measure_le_variation μ A) _)

private lemma hasDistTD2Measure_smul {Ω : Opens R2} (c : ℝ) {ψ : W1p volume Ω 1}
    {μ : VectorMeasure Ω R2} (hψ : HasDistTD2Measure Ω ψ μ) :
    HasDistTD2Measure Ω (c • ψ) (c • μ) := by
  have hfin : IsFiniteMeasure μ.variation := ⟨VectorMeasure.hasBoundedVariation_iff.mp hψ.1⟩
  have hbnd : VectorMeasure.HasBoundedVariation (c • μ) :=
    VectorMeasure.hasBoundedVariation_iff.mpr <|
      (variation_smul_le c μ Set.univ).trans_lt (by
        change ENNReal.ofReal |c| * μ.variation Set.univ < ⊤
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have hcoord : ∀ i : Fin 2, coordSignedMeasure (c • μ) i = c • coordSignedMeasure μ i := fun i ↦ by
    ext s _; simp [coordSignedMeasure_apply]
  refine ⟨hbnd, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hL : ∫ x in (Ω : Set R2), W1p.value (c • ψ) x * td2Test0 Ω φ x =
        c * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_smul_ae c ψ] with x hx
      rw [hx]; dsimp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hL, hψ.2.1 φ, hcoord 0, VectorMeasure.integral_smul_vectorMeasure_mul]
  · have hL : ∫ x in (Ω : Set R2), W1p.value (c • ψ) x * td2Test1 Ω φ x =
        c * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_smul_ae c ψ] with x hx
      rw [hx]; dsimp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hL, hψ.2.2 φ, hcoord 1, VectorMeasure.integral_smul_vectorMeasure_mul]

private lemma variation_sub_le' {X : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : VectorMeasure X R2) :
    (μ₁ - μ₂).variation ≤ μ₁.variation + μ₂.variation := by
  have hneg : (-μ₂).variation ≤ μ₂.variation := by
    have h1 := variation_smul_le (-1 : ℝ) μ₂
    rwa [show (-1 : ℝ) • μ₂ = -μ₂ from neg_one_smul ℝ μ₂,
      abs_neg, abs_one, ENNReal.ofReal_one, one_smul] at h1
  rw [sub_eq_add_neg]
  exact (VectorMeasure.variation_add_le (μ := μ₁) (ν := -μ₂)).trans (add_le_add_right hneg _)

theorem hasDistTD2Measure_sub {Ω : Opens R2} {ψ₁ ψ₂ : W1p volume Ω 1}
    {μ₁ μ₂ : VectorMeasure Ω R2}
    (h₁ : HasDistTD2Measure Ω ψ₁ μ₁) (h₂ : HasDistTD2Measure Ω ψ₂ μ₂) :
    HasDistTD2Measure Ω (ψ₁ - ψ₂) (μ₁ - μ₂) := by
  have hfin₁ : IsFiniteMeasure μ₁.variation := ⟨VectorMeasure.hasBoundedVariation_iff.mp h₁.1⟩
  have hfin₂ : IsFiniteMeasure μ₂.variation := ⟨VectorMeasure.hasBoundedVariation_iff.mp h₂.1⟩
  have hbnd : VectorMeasure.HasBoundedVariation (μ₁ - μ₂) :=
    VectorMeasure.hasBoundedVariation_iff.mpr
      ((isFiniteMeasure_of_le _ (variation_sub_le' μ₁ μ₂)).measure_univ_lt_top)
  have hcoord : ∀ i : Fin 2, coordSignedMeasure (μ₁ - μ₂) i =
      coordSignedMeasure μ₁ i - coordSignedMeasure μ₂ i := fun i ↦ by
    ext s _; simp [coordSignedMeasure_apply]
  have hint_φ : ∀ (σ : SignedMeasure Ω) (φ : 𝓓(Ω, ℝ)),
      IsFiniteMeasure σ.variation → σ.Integrable (fun x : Ω ↦ φ x) := fun σ φ _ ↦ by
    obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    exact (integrable_const (max B 0)).mono'
      (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hB x.1).trans (le_max_left B 0))
  have hσ_le : ∀ (μ : VectorMeasure Ω R2) (i : Fin 2),
      (coordSignedMeasure μ i).variation ≤ μ.variation := fun μ i ↦
    Measure.le_iff.mpr fun E hE ↦
      VectorMeasure.variation_apply_le_of_forall_eNorm_le hE fun A _ _ ↦ by
        have h1 : ‖μ A i‖ ≤ ‖μ A‖ := PiLp.norm_apply_le _ i
        calc ‖coordSignedMeasure μ i A‖ₑ = ‖μ A i‖ₑ := by rw [coordSignedMeasure_apply]
          _ ≤ ‖μ A‖ₑ := by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal h1
          _ ≤ μ.variation A := VectorMeasure.eNorm_measure_le_variation _ A
  refine ⟨hbnd, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hsub : ∫ x in (Ω : Set R2), W1p.value (ψ₁ - ψ₂) x * td2Test0 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ₁ x * td2Test0 Ω φ x) -
        (∫ x in (Ω : Set R2), W1p.value ψ₂ x * td2Test0 Ω φ x) := by
      refine (integral_congr_ae ?_).trans
        (integral_sub (integrableOn_value_mul_of_cont_cpt ψ₁ (td2Test0_cont_cpt Ω φ))
          (integrableOn_value_mul_of_cont_cpt ψ₂ (td2Test0_cont_cpt Ω φ)))
      filter_upwards [W1p.value_sub_ae ψ₁ ψ₂] with x hx
      rw [hx]; dsimp only [Pi.sub_apply]; ring
    rw [hsub, h₁.2.1 φ, h₂.2.1 φ, hcoord 0,
      VectorMeasure.integral_sub_vectorMeasure (hint_φ _ φ (isFiniteMeasure_of_le _ (hσ_le μ₁ 0)))
        (hint_φ _ φ (isFiniteMeasure_of_le _ (hσ_le μ₂ 0)))]
  · have hsub : ∫ x in (Ω : Set R2), W1p.value (ψ₁ - ψ₂) x * td2Test1 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ₁ x * td2Test1 Ω φ x) -
        (∫ x in (Ω : Set R2), W1p.value ψ₂ x * td2Test1 Ω φ x) := by
      refine (integral_congr_ae ?_).trans
        (integral_sub (integrableOn_value_mul_of_cont_cpt ψ₁ (td2Test1_cont_cpt Ω φ))
          (integrableOn_value_mul_of_cont_cpt ψ₂ (td2Test1_cont_cpt Ω φ)))
      filter_upwards [W1p.value_sub_ae ψ₁ ψ₂] with x hx
      rw [hx]; dsimp only [Pi.sub_apply]; ring
    rw [hsub, h₁.2.2 φ, h₂.2.2 φ, hcoord 1,
      VectorMeasure.integral_sub_vectorMeasure (hint_φ _ φ (isFiniteMeasure_of_le _ (hσ_le μ₁ 1)))
        (hint_φ _ φ (isFiniteMeasure_of_le _ (hσ_le μ₂ 1)))]

theorem td2Measure_add_kernel {Ω : Opens R2} {ψ q : W1p volume Ω 1}
    (hψ : ψ ∈ XT Ω) (hq : q ∈ zeroTraceKernel Ω) :
    td2Measure Ω (ψ + q) = td2Measure Ω ψ :=
  td2Measure_eq (hasDistTD2Measure_add_kernel (hasDistTD2Measure_td2Measure hψ) hq)

theorem mem_XT_add_kernel {Ω : Opens R2} {ψ q : W1p volume Ω 1}
    (hψ : ψ ∈ XT Ω) (hq : q ∈ zeroTraceKernel Ω) :
    ψ + q ∈ XT Ω :=
  mem_XT_iff.mpr ⟨td2Measure Ω ψ, hasDistTD2Measure_add_kernel (hasDistTD2Measure_td2Measure hψ) hq⟩

theorem relaxedEnergy_add_kernel {Ω : Opens R2} {ψ q : W1p volume Ω 1}
    (hψ : ψ ∈ XT Ω) (hq : q ∈ zeroTraceKernel Ω) :
    relaxedEnergy Ω (ψ + q) = relaxedEnergy Ω ψ := by
  simp only [relaxedEnergy_def, td2Measure_add_kernel hψ hq]

theorem hasDistTD2L1_add_kernel {Ω : Opens R2} {ψ q : W1p volume Ω 1}
    {g : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hψ : HasDistTD2L1 Ω ψ g) (hq : q ∈ zeroTraceKernel Ω) :
    HasDistTD2L1 Ω (ψ + q) g := by
  have hm := hasDistTD2Measure_add_kernel (hasDistTD2Measure_of_hasDistTD2L1 hψ) hq
  have h1 := hasDistTD2Measure_of_hasDistTD2L1 hψ
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [hm.2.1 φ, ← h1.2.1 φ, hψ.1 φ]
  · rw [hm.2.2 φ, ← h1.2.2 φ, hψ.2 φ]

/-! ### 2. Example 4.3: Failure of Coercivity on a Disk -/

/-- **Example 4.3 (`ex:dense_disk_kernel`)**: on an open disk `Ω = ball x₀ R` (`R > 0`), adding
multiples `n • q₀` of the disk kernel generator `q₀(x) = (‖x - x₀‖² - R²) / 2` to any fixed
lifting `ψ_b` yields an admissible sequence `ψ_n ∈ 𝒜` with `𝒥[ψ_n] = 𝒥[ψ_b]` and
`‖ψ_n‖_{L¹(Ω)} → +∞`. -/
theorem example_4_3_disk_coercivity_failure {Ω : Opens R2} {x₀ : R2} {R : ℝ} (hR : 0 < R)
    (hΩ_eq : (Ω : Set R2) = Metric.ball x₀ R)
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb) :
    ∃ q₀ : W1p volume Ω 1,
      q₀ ∈ zeroTraceKernel Ω ∧
      W1p.value q₀ =ᵐ[volume.restrict (Ω : Set R2)] diskKernelGen x₀ R ∧
      (∀ n : ℕ, ψb + (n : ℝ) • q₀ ∈ AdmissibleA Ω ψb) ∧
      (∀ n : ℕ, relaxedEnergy Ω (ψb + (n : ℝ) • q₀) = relaxedEnergy Ω ψb) ∧
      Tendsto (fun n : ℕ ↦ ‖W1p.value (ψb + (n : ℝ) • q₀)‖) atTop atTop := by
  have hne : (Ω : Set R2).Nonempty := ⟨x₀, hΩ_eq ▸ Metric.mem_ball_self hR⟩
  have hconn : IsConnected (Ω : Set R2) := by
    rw [hΩ_eq]; exact (convex_ball x₀ R).isConnected ⟨x₀, Metric.mem_ball_self hR⟩
  have hLip : IsBoundedLipschitzDomain (Ω : Set R2) := by
    rw [hΩ_eq]; exact isBoundedLipschitzDomain_ball (by norm_num : 0 < 2) x₀ hR
  obtain ⟨_, hdisk⟩ := proposition_4_2_kernel_geometry hne hLip hconn
  obtain ⟨q₀, hq₀_ae, hspan⟩ := hdisk x₀ R hR hΩ_eq
  have hq₀_mem : q₀ ∈ zeroTraceKernel Ω := by
    rw [hspan]; exact Submodule.subset_span (Set.mem_singleton q₀)
  have hq₀_pos : 0 < ‖W1p.value q₀‖ := by
    by_contra hle
    have h0 : W1p.value q₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have hball_ae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), diskKernelGen x₀ R x = 0 := by
      rw [← hΩ_eq]
      filter_upwards [hq₀_ae, show W1p.value q₀ =ᵐ[volume.restrict (Ω : Set R2)] 0
        from by rw [h0]; exact Lp.coeFn_zero _ _ _] with x hx1 hx2
      exact hx1.symm.trans hx2
    have hsub : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith)
    have hpos : 0 < volume (Metric.ball x₀ (R / 2)) :=
      Metric.measure_ball_pos volume x₀ (by linarith)
    have hneg : ∀ x ∈ Metric.ball x₀ (R / 2), diskKernelGen x₀ R x ≠ 0 := fun x hx ↦ by
      have hd : ‖x - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < R ^ 2 := by
        have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
        nlinarith [norm_nonneg (x - x₀)]
      dsimp only [diskKernelGen]; linarith
    have hsub_ae : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (R / 2)), diskKernelGen x₀ R x = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub hball_ae
    have hzero_m : volume (Metric.ball x₀ (R / 2)) = 0 := by
      have h := ae_iff.mp hsub_ae
      rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h
      refine measure_mono_null (fun x hx ↦ show diskKernelGen x₀ R x ≠ 0 ∧
        x ∈ Metric.ball x₀ (R / 2) from ⟨hneg x hx, hx⟩) h
    exact hpos.ne' hzero_m
  refine ⟨q₀, hq₀_mem, hq₀_ae, ?_, ?_, ?_⟩
  · intro n
    have hnq : (n : ℝ) • q₀ ∈ zeroTraceKernel Ω := (zeroTraceKernel Ω).smul_mem (n : ℝ) hq₀_mem
    obtain ⟨g, hg⟩ := finiteEnergyLifting_iff.mp hψb
    refine mem_admissibleA_iff.mpr ⟨⟨g, hasDistTD2L1_add_kernel hg hnq⟩, ?_⟩
    simpa [add_sub_cancel_left] using (mem_zeroTraceKernel_iff.mp hnq).1
  · intro n
    exact relaxedEnergy_add_kernel (mem_admissibleB_iff.mp hψb.mem_admissibleB).1
      ((zeroTraceKernel Ω).smul_mem (n : ℝ) hq₀_mem)
  · have hlow : ∀ n : ℕ, (n : ℝ) * ‖W1p.value q₀‖ - ‖W1p.value ψb‖ ≤
        ‖W1p.value (ψb + (n : ℝ) • q₀)‖ := fun n ↦ by
      rw [W1p.value_add, W1p.value_smul]
      have h1 := norm_sub_norm_le ((n : ℝ) • W1p.value q₀) (-W1p.value ψb)
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
        add_comm] at h1
      exact h1
    refine tendsto_atTop_mono hlow ?_
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hq₀_pos).atTop_add tendsto_const_nhds

/-! ### 3. Claim 1: Compactness at Fixed Trace -/

/-- **Claim 1 (`cl:fixed_trace_compactness`)**: on a bounded Lipschitz domain `Ω ⊂ ℝ²`, if
`u : ℕ → W^{1,1}(Ω)` satisfy `u n ∈ 𝒳_T(Ω)`, share a fixed trace (`u n - ψ_b ∈ W^{1,1}_0(Ω)`),
and satisfy `‖Du_n‖_{L¹(Ω)} + |TD²u_n|(Ω) ≤ M`, then a subsequence converges strongly in
`W^{1,1}(Ω)` to some `u₀` with `u₀ - ψ_b ∈ W^{1,1}_0(Ω)`. -/
theorem claim_1_fixed_trace_compactness {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {ψb : W1p volume Ω 1} {M : ℝ} (hM : 0 ≤ M)
    (u : ℕ → W1p volume Ω 1)
    (hu_XT : ∀ n, u n ∈ XT Ω)
    (hu_tr : ∀ n, u n - ψb ∈ w1p0Submodule volume Ω 1)
    (hu_bd : ∀ n, ‖W1p.gradient (u n)‖ + ((td2Measure Ω (u n)).variation Set.univ).toReal ≤ M) :
    ∃ (u₀ : W1p volume Ω 1) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 u₀) ∧
      u₀ - ψb ∈ w1p0Submodule volume Ω 1 := by
  have hb : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨R, hR_sub⟩ := hb.subset_ball (0 : R2)
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hball : (Ω : Set R2) ⊆ Metric.ball (0 : R2) (max R 1) :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  -- Apply `bd_compact_embedding_L1` to `w n := perpGrad Ω (u n)`.
  let w : ℕ → R2 → R2 := fun n ↦ perpGrad Ω (u n)
  have hw_bd_mem : ∀ n, MemBD Ω (w n) := fun n ↦ memBD_perpGrad_of_mem_XT (hu_XT n)
  have hw_bd_norm : ∀ n, bdNorm Ω (w n) ≤ M := fun n ↦ by
    rw [bdNorm_perpGrad_eq (hu_XT n), ← w1p_norm_gradient_eq_integral (u n)]
    have hsqrt : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr this
    have h1 := mul_le_mul_of_nonneg_right hsqrt
      (ENNReal.toReal_nonneg (a := (td2Measure Ω (u n)).variation Set.univ))
    linarith [hu_bd n]
  obtain ⟨v, φ, hφ_mono, hφ_tend⟩ := bd_compact_embedding_L1 hΩ hM w hw_bd_mem hw_bd_norm
  -- Since `‖∇(u_m - u_n)‖_{L¹} = ‖perpGrad u_m - perpGrad u_n‖_{L¹}`, `(∇u_{φ k})` is Cauchy.
  have hgrad_diff : ∀ m n : ℕ,
      ‖W1p.gradient (u m) - W1p.gradient (u n)‖ =
        ∫ x in (Ω : Set R2), ‖w m x - w n x‖ := fun m n ↦ by
    rw [← W1p.gradient_sub, w1p_norm_gradient_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient (u m)) (W1p.gradient (u n))] with x hx
    have h1 : W1p.gradient (u m - u n) x = W1p.gradient (u m) x - W1p.gradient (u n) x := by
      rw [W1p.gradient_sub]; exact hx
    rw [h1]
    have h2 : w m x - w n x = perpVec (W1p.gradient (u m) x - W1p.gradient (u n) x) := by
      dsimp only [w]; rw [perpGrad_def, perpGrad_def]
      ext i; fin_cases i
      · simp [perpVec_apply_zero]
      · simp [perpVec_apply_one]; ring
    rw [h2, norm_perpVec]
  have hgrad_cauchy : CauchySeq (fun k ↦ W1p.gradient (u (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : ∫ x in (Ω : Set R2), ‖w (φ m) x - v x‖ < ε / 2 := by
      have := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at this
    have h2 : ∫ x in (Ω : Set R2), ‖w (φ n) x - v x‖ < ε / 2 := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at this
    rw [dist_eq_norm, hgrad_diff]
    have hi1 : IntegrableOn (fun x ↦ ‖w (φ m) x - v x‖) (Ω : Set R2) volume :=
      ((hw_bd_mem (φ m)).integrableOn.sub (memLp_one_iff_integrable.mp (Lp.memLp v))).norm
    have hi2 : IntegrableOn (fun x ↦ ‖w (φ n) x - v x‖) (Ω : Set R2) volume :=
      ((hw_bd_mem (φ n)).integrableOn.sub (memLp_one_iff_integrable.mp (Lp.memLp v))).norm
    have hi12 : IntegrableOn (fun x ↦ ‖w (φ m) x - w (φ n) x‖) (Ω : Set R2) volume :=
      ((hw_bd_mem (φ m)).integrableOn.sub (hw_bd_mem (φ n)).integrableOn).norm
    calc ∫ x in (Ω : Set R2), ‖w (φ m) x - w (φ n) x‖
        ≤ ∫ x in (Ω : Set R2), (‖w (φ m) x - v x‖ + ‖w (φ n) x - v x‖) :=
          integral_mono hi12 (hi1.add hi2) fun x ↦ by
            have := norm_sub_le (w (φ m) x - v x) (w (φ n) x - v x)
            simpa [sub_sub_sub_cancel_right] using this
      _ = (∫ x in (Ω : Set R2), ‖w (φ m) x - v x‖) +
          (∫ x in (Ω : Set R2), ‖w (φ n) x - v x‖) := integral_add hi1 hi2
      _ < ε := by linarith
  -- By Poincaré on `u_{φ m} - u_{φ n} ∈ W^{1,1}_0(Ω)`, `(u_{φ k})` is Cauchy in `W^{1,1}(Ω)`.
  have hu_cauchy : CauchySeq (u ∘ φ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K : ℝ := 2 * max R 1 + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hgrad_cauchy) (ε / K) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_mem : u (φ m) - u (φ n) ∈ w1p0Submodule volume Ω 1 := by
      have : u (φ m) - u (φ n) = (u (φ m) - ψb) - (u (φ n) - ψb) := by abel
      rw [this]; exact (w1p0Submodule volume Ω 1).sub_mem (hu_tr (φ m)) (hu_tr (φ n))
    have hpoinc : ‖W1p.value (u (φ m) - u (φ n))‖ ≤
        2 * max R 1 * ‖W1p.gradient (u (φ m) - u (φ n))‖ :=
      W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hdiff_mem
    have hg_lt : ‖W1p.gradient (u (φ m) - u (φ n))‖ < ε / K := by
      simpa [dist_eq_norm, W1p.gradient_sub] using hN m hm n hn
    rw [dist_eq_norm]
    calc ‖u (φ m) - u (φ n)‖
        ≤ ‖W1p.value (u (φ m) - u (φ n))‖ + ‖W1p.gradient (u (φ m) - u (φ n))‖ :=
          w1p_norm_le_add _
      _ ≤ K * ‖W1p.gradient (u (φ m) - u (φ n))‖ := by dsimp only [K]; linarith
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hg_lt hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  obtain ⟨u₀, hu₀_tend⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hu₀_tr : u₀ - ψb ∈ w1p0Submodule volume Ω 1 := by
    have hclosed : IsClosed (w1p0Submodule volume Ω 1 : Set (W1p volume Ω 1)) :=
      (w1p0Submodule volume Ω 1).isClosed
    exact hclosed.mem_of_tendsto (hu₀_tend.sub tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ hu_tr (φ k))
  exact ⟨u₀, φ, hφ_mono, hu₀_tend, hu₀_tr⟩

/-! ### 4. Kernel Projection `P₀`, Normalization, and Proposition 4.4 (Coercivity) -/

/-- The `L²`-normalized projection `P₀ : W^{1,1}(Ω) → 𝒦₀` from `(4.14)`:
`P₀ u = ((∫_Ω u q₀) / (∫_Ω q₀²)) q₀` when `Ω` is an open disk `ball x₀ R`, and `0` otherwise. -/
def kernelProj (Ω : Opens R2) : W1p volume Ω 1 →L[ℝ] W1p volume Ω 1 := by
  classical
  exact if h : ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R then
    let x₀ : R2 := Classical.choose h
    let hR_ex := Classical.choose_spec h
    let R : ℝ := Classical.choose hR_ex
    let hR_spec := Classical.choose_spec hR_ex
    let q0_fn : R2 → ℝ := diskKernelGen x₀ R
    let denom : ℝ := ∫ x in (Ω : Set R2), q0_fn x ^ 2
    let f_lin : W1p volume Ω 1 →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ (∫ x in (Ω : Set R2), W1p.value u x * q0_fn x) / denom
        map_add' := fun u v ↦ by
          have hint : ∀ w : W1p volume Ω 1,
              IntegrableOn (fun x ↦ W1p.value w x * q0_fn x) (Ω : Set R2) volume := fun w ↦ by
            have hb : ∀ x ∈ (Ω : Set R2), |q0_fn x| ≤ R ^ 2 / 2 := fun x hx ↦ by
              rw [hR_spec.2, Metric.mem_ball, dist_eq_norm] at hx
              dsimp only [q0_fn, diskKernelGen]; rw [abs_le]
              have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < R ^ 2 := by
                have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
                simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
                nlinarith [norm_nonneg (x - x₀)]
              constructor <;> nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1)]
            refine ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value w))).norm.const_mul
              (R ^ 2 / 2)).mono'
              ((Lp.aestronglyMeasurable (W1p.value w)).mul
                (contDiff_diskKernelGen x₀ R).continuous.aestronglyMeasurable)
              (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ by
                rw [norm_mul, Real.norm_eq_abs, mul_comm]
                exact mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _))
          rw [show (∫ x in (Ω : Set R2), W1p.value (u + v) x * q0_fn x) =
              (∫ x in (Ω : Set R2), W1p.value u x * q0_fn x) +
              (∫ x in (Ω : Set R2), W1p.value v x * q0_fn x) from by
            rw [← integral_add (hint u) (hint v)]
            refine integral_congr_ae ?_
            filter_upwards [W1p.value_add_ae u v] with x hx
            rw [hx]; dsimp only [Pi.add_apply]; ring, add_div]
        map_smul' := fun c u ↦ by
          have : (∫ x in (Ω : Set R2), W1p.value (c • u) x * q0_fn x) =
              c * ∫ x in (Ω : Set R2), W1p.value u x * q0_fn x := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [W1p.value_smul_ae c u] with x hx
            rw [hx]; dsimp only [Pi.smul_apply, smul_eq_mul]; ring
          simp only [RingHom.id_apply, smul_eq_mul, this]; ring }
    let f_cont : W1p volume Ω 1 →L[ℝ] ℝ :=
      LinearMap.mkContinuous f_lin ((R ^ 2 / 2) / denom) fun u ↦ by
        have hdenom_pos : 0 < denom := by
          dsimp only [denom]
          have hsub : Metric.ball x₀ (R / 2) ⊆ (Ω : Set R2) :=
            hR_spec.2 ▸ Metric.ball_subset_ball (by linarith [hR_spec.1])
          have hq_int : IntegrableOn (fun x ↦ q0_fn x ^ 2) (Ω : Set R2) volume :=
            (((contDiff_diskKernelGen x₀ R).continuous.pow 2).continuousOn.integrableOn_compact
              (K := Metric.closedBall x₀ R) (isCompact_closedBall x₀ R)).mono_set
                (by rw [hR_spec.2]; exact Metric.ball_subset_closedBall)
          have hlow : ∀ x ∈ Metric.ball x₀ (R / 2), (3 * R ^ 2 / 8) ^ 2 ≤ q0_fn x ^ 2 :=
            fun x hx ↦ by
              have hd : ‖x - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
              have hval : q0_fn x ≤ -(3 * R ^ 2 / 8) := by
                dsimp only [q0_fn, diskKernelGen]
                have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < (R / 2) ^ 2 := by
                  have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
                  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
                  nlinarith [norm_nonneg (x - x₀)]
                nlinarith [hR_spec.1]
              nlinarith [hR_spec.1]
          calc 0 < (3 * R ^ 2 / 8) ^ 2 * (volume (Metric.ball x₀ (R / 2))).toReal :=
                mul_pos (by positivity [hR_spec.1]) (ENNReal.toReal_pos
                  (Metric.measure_ball_pos volume x₀ (by linarith [hR_spec.1])).ne'
                  (Metric.isBounded_ball.measure_lt_top.ne))
            _ = ∫ _ in Metric.ball x₀ (R / 2), (3 * R ^ 2 / 8) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
            _ ≤ ∫ x in Metric.ball x₀ (R / 2), q0_fn x ^ 2 :=
                setIntegral_mono_on (integrableOn_const
                  (Metric.isBounded_ball.measure_lt_top.ne))
                  (hq_int.mono_set hsub) Metric.isOpen_ball.measurableSet hlow
            _ ≤ ∫ x in (Ω : Set R2), q0_fn x ^ 2 :=
                setIntegral_mono_set hq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
                  (ae_of_all _ hsub)
        have hq_bd : ∀ x ∈ (Ω : Set R2), |q0_fn x| ≤ R ^ 2 / 2 := fun x hx ↦ by
          rw [hR_spec.2, Metric.mem_ball, dist_eq_norm] at hx
          dsimp only [q0_fn, diskKernelGen]; rw [abs_le]
          have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < R ^ 2 := by
            have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
            simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
            nlinarith [norm_nonneg (x - x₀)]
          constructor <;> nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1)]
        change |(∫ x in (Ω : Set R2), W1p.value u x * q0_fn x) / denom| ≤ _
        rw [abs_div, abs_of_pos hdenom_pos, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
        calc |∫ x in (Ω : Set R2), W1p.value u x * q0_fn x|
            ≤ ∫ x in (Ω : Set R2), ‖W1p.value u x * q0_fn x‖ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in (Ω : Set R2), (R ^ 2 / 2) * ‖W1p.value u x‖ := by
              refine integral_mono_ae ?_
                ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u))).norm.const_mul _)
                (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ by
                  dsimp only
                  rw [norm_mul, Real.norm_eq_abs, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hq_bd x hx) (abs_nonneg _))
              refine ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u))).norm.const_mul
                (R ^ 2 / 2)).mono'
                (((Lp.aestronglyMeasurable (W1p.value u)).mul
                  (contDiff_diskKernelGen x₀ R).continuous.aestronglyMeasurable).norm)
                (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ by
                  rw [norm_norm, norm_mul, Real.norm_eq_abs, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hq_bd x hx) (abs_nonneg _))
          _ = (R ^ 2 / 2) * ‖W1p.value u‖ := by
              rw [integral_const_mul, w1p_norm_value_eq_integral]
          _ ≤ (R ^ 2 / 2) * ‖u‖ :=
              mul_le_mul_of_nonneg_left (w1p_norm_value_le u) (by positivity)
    let hne : (Ω : Set R2).Nonempty := ⟨x₀, hR_spec.2 ▸ Metric.mem_ball_self hR_spec.1⟩
    let hconn : IsConnected (Ω : Set R2) :=
      hR_spec.2 ▸ (convex_ball x₀ R).isConnected ⟨x₀, Metric.mem_ball_self hR_spec.1⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set R2) :=
      hR_spec.2 ▸ isBoundedLipschitzDomain_ball (by norm_num : 0 < 2) x₀ hR_spec.1
    let q0_w1p : W1p volume Ω 1 :=
      Classical.choose ((proposition_4_2_kernel_geometry hne hLip hconn).2 x₀ R hR_spec.1 hR_spec.2)
    f_cont.smulRight q0_w1p
  else 0

/-- The normalized stream function `ψ̂ := ψ - P₀ ψ`. -/
def normalizeStream (Ω : Opens R2) (ψ : W1p volume Ω 1) : W1p volume Ω 1 :=
  ψ - kernelProj Ω ψ

theorem normalizeStream_def (Ω : Opens R2) (ψ : W1p volume Ω 1) :
    normalizeStream Ω ψ = ψ - kernelProj Ω ψ := by rfl

theorem kernelProj_eq_zero_of_not_disk {Ω : Opens R2}
    (h : ¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R) :
    kernelProj Ω = 0 := by
  classical
  simp [kernelProj, h]

theorem normalizeStream_eq_self_of_not_disk {Ω : Opens R2}
    (h : ¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R)
    (ψ : W1p volume Ω 1) :
    normalizeStream Ω ψ = ψ := by
  simp [normalizeStream, kernelProj_eq_zero_of_not_disk h]

theorem kernelProj_mem_zeroTraceKernel {Ω : Opens R2} (u : W1p volume Ω 1) :
    kernelProj Ω u ∈ zeroTraceKernel Ω := by
  classical
  dsimp only [kernelProj]
  split_ifs with h
  · let x₀ := Classical.choose h
    let hR_ex := Classical.choose_spec h
    let R := Classical.choose hR_ex
    let hR_spec := Classical.choose_spec hR_ex
    let hne : (Ω : Set R2).Nonempty := ⟨x₀, hR_spec.2 ▸ Metric.mem_ball_self hR_spec.1⟩
    let hconn : IsConnected (Ω : Set R2) :=
      hR_spec.2 ▸ (convex_ball x₀ R).isConnected ⟨x₀, Metric.mem_ball_self hR_spec.1⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set R2) :=
      hR_spec.2 ▸ isBoundedLipschitzDomain_ball (by norm_num : 0 < 2) x₀ hR_spec.1
    have hsp := (Classical.choose_spec
      ((proposition_4_2_kernel_geometry hne hLip hconn).2 x₀ R hR_spec.1 hR_spec.2)).2
    refine (zeroTraceKernel Ω).smul_mem _ ?_
    exact (SetLike.ext_iff.mp hsp _).mpr (Submodule.subset_span (Set.mem_singleton _))
  · exact (zeroTraceKernel Ω).zero_mem

private lemma disk_q0_integral_sq_pos {Ω : Opens R2} {x₀ : R2} {R : ℝ} (hR : 0 < R)
    (hΩ_eq : (Ω : Set R2) = Metric.ball x₀ R) :
    0 < ∫ x in (Ω : Set R2), diskKernelGen x₀ R x ^ 2 := by
  have hsub : Metric.ball x₀ (R / 2) ⊆ (Ω : Set R2) :=
    hΩ_eq ▸ Metric.ball_subset_ball (by linarith)
  have hq_int : IntegrableOn (fun x ↦ diskKernelGen x₀ R x ^ 2) (Ω : Set R2) volume :=
    (((contDiff_diskKernelGen x₀ R).continuous.pow 2).continuousOn.integrableOn_compact
      (K := Metric.closedBall x₀ R) (isCompact_closedBall x₀ R)).mono_set
        (by rw [hΩ_eq]; exact Metric.ball_subset_closedBall)
  have hlow : ∀ x ∈ Metric.ball x₀ (R / 2), (3 * R ^ 2 / 8) ^ 2 ≤ diskKernelGen x₀ R x ^ 2 :=
    fun x hx ↦ by
      have hd : ‖x - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hval : diskKernelGen x₀ R x ≤ -(3 * R ^ 2 / 8) := by
        dsimp only [diskKernelGen]
        have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < (R / 2) ^ 2 := by
          have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
          nlinarith [norm_nonneg (x - x₀)]
        nlinarith
      nlinarith
  calc 0 < (3 * R ^ 2 / 8) ^ 2 * (volume (Metric.ball x₀ (R / 2))).toReal :=
        mul_pos (by positivity) (ENNReal.toReal_pos
          (Metric.measure_ball_pos volume x₀ (by linarith)).ne'
          Metric.isBounded_ball.measure_lt_top.ne)
    _ = ∫ _ in Metric.ball x₀ (R / 2), (3 * R ^ 2 / 8) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    _ ≤ ∫ x in Metric.ball x₀ (R / 2), diskKernelGen x₀ R x ^ 2 :=
        setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
          (hq_int.mono_set hsub) Metric.isOpen_ball.measurableSet hlow
    _ ≤ ∫ x in (Ω : Set R2), diskKernelGen x₀ R x ^ 2 :=
        setIntegral_mono_set hq_int (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hsub)

private lemma disk_ball_unique {x₀ x₁ : R2} {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (heq : Metric.ball x₀ R₀ = Metric.ball x₁ R₁) : x₀ = x₁ ∧ R₀ = R₁ := by
  have hcl : Metric.closedBall x₀ R₀ = Metric.closedBall x₁ R₁ := by
    rw [← closure_ball x₀ hR₀.ne', ← closure_ball x₁ hR₁.ne', heq]
  have hx : x₀ = x₁ := by
    by_contra hne
    have hd : 0 < ‖x₀ - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let e : R2 := (‖x₀ - x₁‖⁻¹) • (x₀ - x₁)
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ hd.ne']
    have h1 : x₀ + R₀ • e ∈ Metric.closedBall x₁ R₁ := by
      rw [← hcl, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₀.le, he, mul_one]
    have h2 : x₁ - R₁ • e ∈ Metric.closedBall x₀ R₀ := by
      rw [hcl, Metric.mem_closedBall, dist_eq_norm]
      have : x₁ - R₁ • e - x₁ = -(R₁ • e) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR₁.le, he, mul_one]
    rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
    have h1_eq : x₀ + R₀ • e - x₁ = (‖x₀ - x₁‖ + R₀) • e := by
      have : x₀ - x₁ = ‖x₀ - x₁‖ • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      rw [add_smul, ← this]; abel
    have h2_eq : x₁ - R₁ • e - x₀ = -(‖x₀ - x₁‖ + R₁) • e := by
      have : x₀ - x₁ = ‖x₀ - x₁‖ • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      rw [neg_smul, add_smul, ← this]; abel
    rw [h1_eq, norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one] at h1
    rw [h2_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), he, mul_one] at h2
    linarith
  subst hx
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · by_contra hgt; push Not at hgt
    let y : R2 := x₀ + R₁ • EuclideanSpace.single 0 1
    have hy0 : y ∈ Metric.ball x₀ R₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₁.le]
      simpa using hgt
    rw [heq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR₁.le] at hy0
    simp at hy0
  · by_contra hgt; push Not at hgt
    let y : R2 := x₀ + R₀ • EuclideanSpace.single 0 1
    have hy1 : y ∈ Metric.ball x₀ R₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₀.le]
      simpa using hgt
    rw [← heq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR₀.le] at hy1
    simp at hy1

theorem kernelProj_apply_disk {Ω : Opens R2} {x₀ : R2} {R : ℝ} (hR : 0 < R)
    (hΩ_eq : (Ω : Set R2) = Metric.ball x₀ R) (u : W1p volume Ω 1) :
    W1p.value (kernelProj Ω u) =ᵐ[volume.restrict (Ω : Set R2)]
      fun x ↦ ((∫ y in (Ω : Set R2), W1p.value u y * diskKernelGen x₀ R y) /
        (∫ y in (Ω : Set R2), diskKernelGen x₀ R y ^ 2)) * diskKernelGen x₀ R x := by
  have hex : ∃ (x₁ : R2) (R₁ : ℝ), 0 < R₁ ∧ (Ω : Set R2) = Metric.ball x₁ R₁ := ⟨x₀, R, hR, hΩ_eq⟩
  classical
  simp only [kernelProj, hex, ↓reduceDIte]
  let x₁ := Classical.choose hex
  let hR_ex := Classical.choose_spec hex
  let R₁ := Classical.choose hR_ex
  let hR_spec := Classical.choose_spec hR_ex
  obtain ⟨hx_eq, hR_eq⟩ := disk_ball_unique hR_spec.1 hR (hR_spec.2.symm.trans hΩ_eq)
  have hne : (Ω : Set R2).Nonempty := ⟨x₁, hR_spec.2 ▸ Metric.mem_ball_self hR_spec.1⟩
  have hconn : IsConnected (Ω : Set R2) :=
    hR_spec.2 ▸ (convex_ball x₁ R₁).isConnected ⟨x₁, Metric.mem_ball_self hR_spec.1⟩
  have hLip : IsBoundedLipschitzDomain (Ω : Set R2) :=
    hR_spec.2 ▸ isBoundedLipschitzDomain_ball (by norm_num : 0 < 2) x₁ hR_spec.1
  have hq_ae := (Classical.choose_spec
    ((proposition_4_2_kernel_geometry hne hLip hconn).2 x₁ R₁ hR_spec.1 hR_spec.2)).1
  have hsmul := W1p.value_smul_ae
    ((∫ y in (Ω : Set R2), W1p.value u y * diskKernelGen x₁ R₁ y) /
      (∫ y in (Ω : Set R2), diskKernelGen x₁ R₁ y ^ 2))
    (Classical.choose
      ((proposition_4_2_kernel_geometry hne hLip hconn).2 x₁ R₁ hR_spec.1 hR_spec.2))
  filter_upwards [hsmul, hq_ae] with x h1 h2
  dsimp only [ContinuousLinearMap.smulRight_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hdk_eq : ∀ {a b : R2} {r s : ℝ}, a = b → r = s → diskKernelGen a r = diskKernelGen b s :=
    by rintro _ _ _ _ rfl rfl; rfl
  rw [hdk_eq hx_eq hR_eq]

theorem kernelProj_idempotent {Ω : Opens R2} (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    (hconn : IsConnected (Ω : Set R2)) (hne : (Ω : Set R2).Nonempty)
    {q : W1p volume Ω 1} (hq : q ∈ zeroTraceKernel Ω) :
    kernelProj Ω q = q := by
  by_cases hdisk : ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R
  · obtain ⟨x₀, R, hR, hΩ_eq⟩ := hdisk
    obtain ⟨q₀, hq₀_ae, hspan⟩ := (proposition_4_2_kernel_geometry hne hΩ hconn).2 x₀ R hR hΩ_eq
    rw [hspan, Submodule.mem_span_singleton] at hq
    obtain ⟨c, rfl⟩ := hq
    have hdenom_pos := disk_q0_integral_sq_pos hR hΩ_eq
    have hval_ae : W1p.value (kernelProj Ω (c • q₀)) =ᵐ[volume.restrict (Ω : Set R2)]
        W1p.value (c • q₀) := by
      have hp := kernelProj_apply_disk hR hΩ_eq (c • q₀)
      have hnum : ∫ y in (Ω : Set R2), W1p.value (c • q₀) y * diskKernelGen x₀ R y =
          c * ∫ y in (Ω : Set R2), diskKernelGen x₀ R y ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_smul_ae c q₀, hq₀_ae] with y h1 h2
        rw [h1]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [h2]; ring
      filter_upwards [hp, W1p.value_smul_ae c q₀, hq₀_ae] with x h1 h2 h3
      rw [h1, hnum, mul_div_cancel_right₀ c hdenom_pos.ne', h2]
      dsimp only [Pi.smul_apply, smul_eq_mul]; rw [h3]
    have hdiff_val : W1p.value (kernelProj Ω (c • q₀) - c • q₀) = 0 := by
      rw [W1p.value_sub]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (W1p.value (kernelProj Ω (c • q₀))) (W1p.value (c • q₀)),
        hval_ae, Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set R2))] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, sub_self, h3]; rfl
    have hgrad_zero : W1p.gradient (kernelProj Ω (c • q₀) - c • q₀) = 0 := by
      apply Lp.ext
      have h0_ae : W1p.value (kernelProj Ω (c • q₀) - c • q₀) =ᵐ[volume.restrict (Ω : Set R2)]
          (0 : R2 → ℝ) := by
        rw [hdiff_val]; exact Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set R2))
      exact Filter.EventuallyEq.trans (W1p.gradient_ae_eq_zero_of_value_ae_eq_zero le_rfl h0_ae)
        (Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))).symm
    exact sub_eq_zero.mp (W1p.ext (hdiff_val.trans W1p.value_zero.symm)
      (hgrad_zero.trans W1p.gradient_zero.symm))
  · have hbot := (proposition_4_2_kernel_geometry hne hΩ hconn).1 hdisk
    rw [hbot, Submodule.mem_bot] at hq
    subst hq; simp

theorem kernelProj_idem_apply {Ω : Opens R2} (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    (hconn : IsConnected (Ω : Set R2)) (hne : (Ω : Set R2).Nonempty) (u : W1p volume Ω 1) :
    kernelProj Ω (kernelProj Ω u) = kernelProj Ω u :=
  kernelProj_idempotent hΩ hconn hne (kernelProj_mem_zeroTraceKernel u)

/-- Invariance properties `(4.16)` of `normalizeStream Ω ψ = ψ - P₀ ψ`. -/
theorem normalizeStream_invariance {Ω : Opens R2} (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    (hconn : IsConnected (Ω : Set R2)) (hne : (Ω : Set R2).Nonempty)
    {ψb ψ : W1p volume Ω 1} (hψ : ψ ∈ XT Ω) (htr : ψ - ψb ∈ w1p0Submodule volume Ω 1) :
    normalizeStream Ω ψ - ψb ∈ w1p0Submodule volume Ω 1 ∧
    td2Measure Ω (normalizeStream Ω ψ) = td2Measure Ω ψ ∧
    relaxedEnergy Ω (normalizeStream Ω ψ) = relaxedEnergy Ω ψ ∧
    kernelProj Ω (normalizeStream Ω ψ) = 0 := by
  have hq : -kernelProj Ω ψ ∈ zeroTraceKernel Ω :=
    (zeroTraceKernel Ω).neg_mem (kernelProj_mem_zeroTraceKernel ψ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : normalizeStream Ω ψ - ψb = (ψ - ψb) - kernelProj Ω ψ := by
      simp [normalizeStream]; abel
    rw [heq]
    exact (w1p0Submodule volume Ω 1).sub_mem htr (mem_zeroTraceKernel_iff.mp
      (kernelProj_mem_zeroTraceKernel ψ)).1
  · rw [normalizeStream, sub_eq_add_neg]
    exact td2Measure_add_kernel hψ hq
  · rw [normalizeStream, sub_eq_add_neg]
    exact relaxedEnergy_add_kernel hψ hq
  · simp [normalizeStream, map_sub, kernelProj_idem_apply hΩ hconn hne ψ]

/-- **Remark 4.5 (`rem:dense_normalization_interpretation`)**: on a disk `ball x₀ R`, `ψ̂` is the
unique element of `ψ + 𝒦₀` orthogonal to `q₀` in `L²(Ω)`, and `D^⊥ q₀(x) = (x₂ - x₀₂, -(x₁ - x₀₁))`
is a rigid rotation tangent to the circular boundary. -/
theorem remark_4_5_disk_normalization {Ω : Opens R2} {x₀ : R2} {R : ℝ} (hR : 0 < R)
    (hΩ_eq : (Ω : Set R2) = Metric.ball x₀ R) (ψ : W1p volume Ω 1) :
    (∫ x in (Ω : Set R2), W1p.value (normalizeStream Ω ψ) x * diskKernelGen x₀ R x = 0) ∧
    (∀ q ∈ zeroTraceKernel Ω,
      ∫ x in (Ω : Set R2), W1p.value (ψ + q) x * diskKernelGen x₀ R x = 0 →
      ψ + q = normalizeStream Ω ψ) ∧
    (∀ x : R2, perpGradFn (diskKernelGen x₀ R) x = mkR2 (x 1 - x₀ 1) (-(x 0 - x₀ 0))) := by
  have hne : (Ω : Set R2).Nonempty := ⟨x₀, hΩ_eq ▸ Metric.mem_ball_self hR⟩
  have hconn : IsConnected (Ω : Set R2) :=
    hΩ_eq ▸ (convex_ball x₀ R).isConnected ⟨x₀, Metric.mem_ball_self hR⟩
  have hLip : IsBoundedLipschitzDomain (Ω : Set R2) :=
    hΩ_eq ▸ isBoundedLipschitzDomain_ball (by norm_num : 0 < 2) x₀ hR
  have hdenom_pos := disk_q0_integral_sq_pos hR hΩ_eq
  have hint_u : ∀ u : W1p volume Ω 1,
      IntegrableOn (fun x ↦ W1p.value u x * diskKernelGen x₀ R x) (Ω : Set R2) volume := fun u ↦ by
    have hbd : ∀ x ∈ (Ω : Set R2), |diskKernelGen x₀ R x| ≤ R ^ 2 / 2 := fun x hx ↦ by
      rw [hΩ_eq, Metric.mem_ball, dist_eq_norm] at hx
      dsimp only [diskKernelGen]; rw [abs_le]
      have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < R ^ 2 := by
        have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
        nlinarith [norm_nonneg (x - x₀)]
      constructor <;> nlinarith [sq_nonneg (x 0 - x₀ 0), sq_nonneg (x 1 - x₀ 1)]
    refine ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u))).norm.const_mul
      (R ^ 2 / 2)).mono'
      ((Lp.aestronglyMeasurable (W1p.value u)).mul
        (contDiff_diskKernelGen x₀ R).continuous.aestronglyMeasurable)
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ by
        rw [norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd x hx) (abs_nonneg _))
  have horth : ∫ x in (Ω : Set R2), W1p.value (normalizeStream Ω ψ) x * diskKernelGen x₀ R x =
      0 := by
    have hq_int : IntegrableOn (fun x ↦ diskKernelGen x₀ R x ^ 2) (Ω : Set R2) volume :=
      (((contDiff_diskKernelGen x₀ R).continuous.pow 2).continuousOn.integrableOn_compact
        (K := Metric.closedBall x₀ R) (isCompact_closedBall x₀ R)).mono_set
          (by rw [hΩ_eq]; exact Metric.ball_subset_closedBall)
    have hsub : ∫ x in (Ω : Set R2), W1p.value (normalizeStream Ω ψ) x * diskKernelGen x₀ R x =
        (∫ x in (Ω : Set R2), W1p.value ψ x * diskKernelGen x₀ R x) -
        (∫ x in (Ω : Set R2), W1p.value (kernelProj Ω ψ) x * diskKernelGen x₀ R x) := by
      rw [normalizeStream, ← integral_sub (hint_u ψ) (hint_u (kernelProj Ω ψ))]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_sub_ae ψ (kernelProj Ω ψ)] with x hx
      rw [hx]; dsimp only [Pi.sub_apply]; ring
    have hproj : ∫ x in (Ω : Set R2), W1p.value (kernelProj Ω ψ) x * diskKernelGen x₀ R x =
        ∫ x in (Ω : Set R2), W1p.value ψ x * diskKernelGen x₀ R x := by
      have hp := kernelProj_apply_disk hR hΩ_eq ψ
      have heq : ∫ x in (Ω : Set R2), W1p.value (kernelProj Ω ψ) x * diskKernelGen x₀ R x =
          ((∫ y in (Ω : Set R2), W1p.value ψ y * diskKernelGen x₀ R y) /
            (∫ y in (Ω : Set R2), diskKernelGen x₀ R y ^ 2)) *
          (∫ x in (Ω : Set R2), diskKernelGen x₀ R x ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hp] with x hx
        rw [hx]; ring
      rw [heq, div_mul_cancel₀ _ hdenom_pos.ne']
    linarith
  refine ⟨horth, ?_, ?_⟩
  · intro q hq h0
    obtain ⟨q₀, hq₀_ae, hspan⟩ := (proposition_4_2_kernel_geometry hne hLip hconn).2 x₀ R hR hΩ_eq
    have hdiff_k : (ψ + q) - normalizeStream Ω ψ ∈ zeroTraceKernel Ω := by
      have : (ψ + q) - normalizeStream Ω ψ = q + kernelProj Ω ψ := by
        dsimp only [normalizeStream]; abel
      rw [this]; exact (zeroTraceKernel Ω).add_mem hq (kernelProj_mem_zeroTraceKernel ψ)
    rw [hspan, Submodule.mem_span_singleton] at hdiff_k
    obtain ⟨c, hc⟩ := hdiff_k
    have hdiff_orth :
        ∫ x in (Ω : Set R2), W1p.value ((ψ + q) - normalizeStream Ω ψ) x * diskKernelGen x₀ R x =
          0 := by
      have : ∫ x in (Ω : Set R2),
            W1p.value ((ψ + q) - normalizeStream Ω ψ) x * diskKernelGen x₀ R x =
          (∫ x in (Ω : Set R2), W1p.value (ψ + q) x * diskKernelGen x₀ R x) -
          (∫ x in (Ω : Set R2), W1p.value (normalizeStream Ω ψ) x * diskKernelGen x₀ R x) := by
        rw [← integral_sub (hint_u (ψ + q)) (hint_u (normalizeStream Ω ψ))]
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_sub_ae (ψ + q) (normalizeStream Ω ψ)] with x hx
        rw [hx]; dsimp only [Pi.sub_apply]; ring
      linarith
    rw [← hc] at hdiff_orth
    have hc_eq : c * ∫ x in (Ω : Set R2), diskKernelGen x₀ R x ^ 2 = 0 := by
      rw [← hdiff_orth, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_smul_ae c q₀, hq₀_ae] with x h1 h2
      rw [h1]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [h2]; ring
    have hc0 : c = 0 := (mul_eq_zero.mp hc_eq).resolve_right hdenom_pos.ne'
    exact sub_eq_zero.mp (by rw [← hc, hc0, zero_smul])
  · intro x
    have hq_eq : diskKernelGen x₀ R =
        quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1)) ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) := by
      funext y; dsimp only [diskKernelGen, quadKernelPoly]; ring
    rw [perpGradFn_def, hq_eq, partialDeriv_quadKernelPoly, partialDeriv_quadKernelPoly]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, mkR2_apply_zero, Fin.isValue]
      norm_num; ring
    · simp only [Fin.mk_one, mkR2_apply_one, Fin.isValue]
      norm_num; ring

private lemma limit_td2_zero_of_tendsto {Ω : Opens R2} {z : ℕ → W1p volume Ω 1}
    {z₀ : W1p volume Ω 1} {φ : ℕ → ℕ} (hz_XT : ∀ n, z n ∈ XT Ω)
    (hz₀_tend : Tendsto (z ∘ φ) atTop (𝓝 z₀))
    (htd_zero : Tendsto (fun k ↦ ((td2Measure Ω (z (φ k))).variation Set.univ).toReal)
      atTop (𝓝 0)) :
    HasDistTD2Measure Ω z₀ 0 := by
  have hlim_pair : ∀ (T : 𝓓(Ω, ℝ) → R2 → ℝ) (i : Fin 2),
      (∀ ψ : 𝓓(Ω, ℝ), Continuous (T ψ) ∧ HasCompactSupport (T ψ)) →
      (∀ n (ψ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set R2), W1p.value (z n) x * T ψ x =
        ∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (z n)) i]) →
      ∀ ψ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), W1p.value z₀ x * T ψ x = 0 := by
    intro T i hT heq ψ
    obtain ⟨hcd, hcpt⟩ := hT ψ
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuous hcd
    obtain ⟨Bψ, hBψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hL : Tendsto (fun k ↦ ∫ x in (Ω : Set R2), W1p.value (z (φ k)) x * T ψ x) atTop
        (𝓝 (∫ x in (Ω : Set R2), W1p.value z₀ x * T ψ x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hval_tend := W1p.valueL.continuous.continuousAt.tendsto.comp hz₀_tend
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hval_tend (ε / (max B 0 + 1)) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hi : ∀ u : W1p volume Ω 1,
          IntegrableOn (fun x ↦ W1p.value u x * T ψ x) (Ω : Set R2) volume := fun u ↦
        ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u))).norm.const_mul (max B 0)).mono'
          ((Lp.aestronglyMeasurable (W1p.value u)).mul hcd.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))
      have hdiff : (∫ x in (Ω : Set R2), W1p.value (z (φ k)) x * T ψ x) -
          (∫ x in (Ω : Set R2), W1p.value z₀ x * T ψ x) =
          ∫ x in (Ω : Set R2), (W1p.value (z (φ k)) x - W1p.value z₀ x) * T ψ x :=
        (integral_sub (hi (z (φ k))) (hi z₀)).symm.trans
          (integral_congr_ae (ae_of_all _ fun x ↦ (sub_mul _ _ _).symm))
      rw [hdiff]
      have hv_int : IntegrableOn (fun x ↦ W1p.value (z (φ k)) x - W1p.value z₀ x)
          (Ω : Set R2) volume :=
        (memLp_one_iff_integrable.mp (Lp.memLp _)).sub (memLp_one_iff_integrable.mp (Lp.memLp _))
      calc |∫ x in (Ω : Set R2), (W1p.value (z (φ k)) x - W1p.value z₀ x) * T ψ x|
          ≤ ∫ x in (Ω : Set R2), ‖(W1p.value (z (φ k)) x - W1p.value z₀ x) * T ψ x‖ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in (Ω : Set R2), max B 0 * ‖W1p.value (z (φ k)) x - W1p.value z₀ x‖ := by
            refine integral_mono_ae ?_ (hv_int.norm.const_mul _) (ae_of_all _ fun x ↦ by
              dsimp only; rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))
            exact (hv_int.norm.const_mul (max B 0)).mono'
              ((hv_int.aestronglyMeasurable.mul hcd.aestronglyMeasurable).norm)
              (ae_of_all _ fun x ↦ by
                rw [norm_norm, norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))
        _ = max B 0 * ‖W1p.value (z (φ k)) - W1p.value z₀‖ := by
            rw [integral_const_mul, ← W1p.value_sub, w1p_norm_value_eq_integral (z (φ k) - z₀)]
            congr 1; refine integral_congr_ae ?_
            filter_upwards [W1p.value_sub_ae (z (φ k)) z₀] with x hx
            rw [hx]; rfl
        _ < (max B 0 + 1) * (ε / (max B 0 + 1)) := by
            have hdk : ‖W1p.value (z (φ k)) - W1p.value z₀‖ < ε / (max B 0 + 1) := by
              simpa [dist_eq_norm, W1p.valueL_apply] using hN k hk
            calc max B 0 * ‖W1p.value (z (φ k)) - W1p.value z₀‖
                ≤ max B 0 * (ε / (max B 0 + 1)) :=
                  mul_le_mul_of_nonneg_left hdk.le (le_max_right B 0)
              _ < (max B 0 + 1) * (ε / (max B 0 + 1)) :=
                  mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hR : Tendsto (fun k ↦ ∫ x in (Ω : Set R2), W1p.value (z (φ k)) x * T ψ x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using htd_zero.const_mul (max Bψ 0))
      rw [heq (φ k) ψ, Real.norm_eq_abs]
      let σ := coordSignedMeasure (td2Measure Ω (z (φ k))) i
      have hσ_le : σ.variation ≤ (td2Measure Ω (z (φ k))).variation :=
        Measure.le_iff.mpr fun E hE ↦
          VectorMeasure.variation_apply_le_of_forall_eNorm_le hE fun A _ _ ↦ by
            have h1 : ‖td2Measure Ω (z (φ k)) A i‖ ≤ ‖td2Measure Ω (z (φ k)) A‖ :=
              PiLp.norm_apply_le _ i
            calc ‖σ A‖ₑ = ‖td2Measure Ω (z (φ k)) A i‖ₑ := by rw [coordSignedMeasure_apply]
              _ ≤ ‖td2Measure Ω (z (φ k)) A‖ₑ := by
                simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal h1
              _ ≤ (td2Measure Ω (z (φ k))).variation A :=
                VectorMeasure.eNorm_measure_le_variation _ A
      have hfin : IsFiniteMeasure (td2Measure Ω (z (φ k))).variation :=
        ⟨VectorMeasure.hasBoundedVariation_iff.mp (hasDistTD2Measure_td2Measure (hz_XT (φ k))).1⟩
      have hfinσ : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le _ hσ_le
      have hψ_int : σ.Integrable (fun x : Ω ↦ ψ x) :=
        (integrable_const (max Bψ 0)).mono'
          (ψ.continuous.comp continuous_subtype_val).aestronglyMeasurable
          (ae_of_all _ fun x ↦ (hBψ x.1).trans (le_max_left Bψ 0))
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hψ_int]
      have hpos_le : σ.toJordanDecomposition.posPart ≤ σ.variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_right le_rfl
      have hneg_le : σ.toJordanDecomposition.negPart ≤ σ.variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_left le_rfl
      calc |∫ x : Ω, ψ x ∂σ.toJordanDecomposition.posPart -
              ∫ x : Ω, ψ x ∂σ.toJordanDecomposition.negPart|
          ≤ |∫ x : Ω, ψ x ∂σ.toJordanDecomposition.posPart| +
            |∫ x : Ω, ψ x ∂σ.toJordanDecomposition.negPart| := abs_sub _ _
        _ ≤ (∫ x : Ω, ‖ψ x‖ ∂σ.toJordanDecomposition.posPart) +
            (∫ x : Ω, ‖ψ x‖ ∂σ.toJordanDecomposition.negPart) :=
            add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
        _ ≤ (∫ _ : Ω, max Bψ 0 ∂σ.toJordanDecomposition.posPart) +
            (∫ _ : Ω, max Bψ 0 ∂σ.toJordanDecomposition.negPart) :=
            add_le_add
              (integral_mono (hψ_int.norm.mono_measure hpos_le)
                (integrable_const _) fun x ↦ (hBψ x.1).trans (le_max_left Bψ 0))
              (integral_mono (hψ_int.norm.mono_measure hneg_le)
                (integrable_const _) fun x ↦ (hBψ x.1).trans (le_max_left Bψ 0))
        _ = max Bψ 0 * (σ.variation Set.univ).toReal := by
            simp only [integral_const, smul_eq_mul, Measure.real]
            rw [← add_mul, ← ENNReal.toReal_add (measure_lt_top _ _).ne (measure_lt_top _ _).ne,
              mul_comm, ← SignedMeasure.totalVariation_eq_variation]; rfl
        _ ≤ max Bψ 0 * ((td2Measure Ω (z (φ k))).variation Set.univ).toReal :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_lt_top _ _).ne (hσ_le Set.univ))
              (le_max_right Bψ 0)
    exact tendsto_nhds_unique hL hR
  refine ⟨VectorMeasure.hasBoundedVariation_iff.mpr (by simp), fun ψ ↦ ?_, fun ψ ↦ ?_⟩
  · have hz0 : coordSignedMeasure (0 : VectorMeasure Ω R2) 0 = 0 := by
      ext s _; simp [coordSignedMeasure_apply]
    rw [hz0]; simpa using hlim_pair (td2Test0 Ω) 0 (td2Test0_cont_cpt Ω)
      (fun n φ ↦ (hasDistTD2Measure_td2Measure (hz_XT n)).2.1 φ) ψ
  · have hz1 : coordSignedMeasure (0 : VectorMeasure Ω R2) 1 = 0 := by
      ext s _; simp [coordSignedMeasure_apply]
    rw [hz1]; simpa using hlim_pair (td2Test1 Ω) 1 (td2Test1_cont_cpt Ω)
      (fun n φ ↦ (hasDistTD2Measure_td2Measure (hz_XT n)).2.2 φ) ψ

private lemma zero_trace_coercivity {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ u : W1p volume Ω 1, u ∈ w1p0Submodule volume Ω 1 → u ∈ XT Ω →
        ‖u - kernelProj Ω u‖ ≤ C₀ * ((td2Measure Ω u).variation Set.univ).toReal := by
  by_contra hfail
  push Not at hfail
  have hex : ∀ n : ℕ, ∃ u : W1p volume Ω 1, u ∈ w1p0Submodule volume Ω 1 ∧ u ∈ XT Ω ∧
      ((n : ℝ) + 1) * ((td2Measure Ω u).variation Set.univ).toReal < ‖u - kernelProj Ω u‖ :=
    fun n ↦ hfail ((n : ℝ) + 1) (by positivity)
  choose u hu_w0 hu_XT hu_lt using hex
  let z : ℕ → W1p volume Ω 1 := fun n ↦ ‖u n - kernelProj Ω (u n)‖⁻¹ • (u n - kernelProj Ω (u n))
  have hpos : ∀ n, 0 < ‖u n - kernelProj Ω (u n)‖ := fun n ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (hu_lt n)
  have hz_norm : ∀ n, ‖z n‖ = 1 := fun n ↦ by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n)),
      inv_mul_cancel₀ (hpos n).ne']
  have hz_w0 : ∀ n, z n ∈ w1p0Submodule volume Ω 1 := fun n ↦
    (w1p0Submodule volume Ω 1).smul_mem _
      ((w1p0Submodule volume Ω 1).sub_mem (hu_w0 n)
        (mem_zeroTraceKernel_iff.mp (kernelProj_mem_zeroTraceKernel (u n))).1)
  have hz_P0 : ∀ n, kernelProj Ω (z n) = 0 := fun n ↦ by
    simp [z, map_smul, map_sub, kernelProj_idem_apply hΩ hconn hne]
  have hsmul_td2 : ∀ n,
      HasDistTD2Measure Ω (z n) (‖u n - kernelProj Ω (u n)‖⁻¹ • td2Measure Ω (u n)) := fun n ↦
    hasDistTD2Measure_smul _ (by
      have := hasDistTD2Measure_add_kernel (hasDistTD2Measure_td2Measure (hu_XT n))
        ((zeroTraceKernel Ω).neg_mem (kernelProj_mem_zeroTraceKernel (u n)))
      simpa [sub_eq_add_neg] using this)
  have hz_XT : ∀ n, z n ∈ XT Ω := fun n ↦ mem_XT_iff.mpr ⟨_, hsmul_td2 n⟩
  have hz_td2_lt : ∀ n, ((td2Measure Ω (z n)).variation Set.univ).toReal < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      rw [td2Measure_eq (hsmul_td2 n)]
      have h1 := variation_smul_le ‖u n - kernelProj Ω (u n)‖⁻¹ (td2Measure Ω (u n)) Set.univ
      change _ ≤ ENNReal.ofReal |‖u n - kernelProj Ω (u n)‖⁻¹| *
        (td2Measure Ω (u n)).variation Set.univ at h1
      rw [abs_of_pos (inv_pos.mpr (hpos n))] at h1
      have : IsFiniteMeasure (td2Measure Ω (u n)).variation :=
        ⟨VectorMeasure.hasBoundedVariation_iff.mp (hasDistTD2Measure_td2Measure (hu_XT n)).1⟩
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos n).le)] at h2
      calc ((‖u n - kernelProj Ω (u n)‖⁻¹ • td2Measure Ω (u n)).variation Set.univ).toReal
          ≤ ‖u n - kernelProj Ω (u n)‖⁻¹ *
            ((td2Measure Ω (u n)).variation Set.univ).toReal := h2
        _ < 1 / ((n : ℝ) + 1) := by
            rw [inv_mul_lt_iff₀ (hpos n), mul_one_div, lt_div_iff₀ (by positivity)]
            linarith [hu_lt n]
  have hz_bd : ∀ n, ‖W1p.gradient (z n)‖ + ((td2Measure Ω (z n)).variation Set.univ).toReal ≤ 2 :=
    fun n ↦ by
      have hg : ‖W1p.gradient (z n)‖ ≤ 1 := (w1p_norm_gradient_le (z n)).trans (hz_norm n).le
      have htd : ((td2Measure Ω (z n)).variation Set.univ).toReal ≤ 1 :=
        (hz_td2_lt n).le.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity))
      linarith
  obtain ⟨z₀, φ, hφ_mono, hz₀_tend, hz₀_w0⟩ :=
    claim_1_fixed_trace_compactness hΩ (ψb := 0) (by norm_num : (0 : ℝ) ≤ 2) z hz_XT
      (fun n ↦ by simpa using hz_w0 n) hz_bd
  have hz₀_norm : ‖z₀‖ = 1 :=
    tendsto_nhds_unique (hz₀_tend.norm) (tendsto_const_nhds.congr fun k ↦ (hz_norm (φ k)).symm)
  have hz₀_P0 : kernelProj Ω z₀ = 0 :=
    tendsto_nhds_unique ((kernelProj Ω).continuous.continuousAt.tendsto.comp hz₀_tend)
      (tendsto_const_nhds.congr fun k ↦ (hz_P0 (φ k)).symm)
  have htd_zero : Tendsto (fun k ↦ ((td2Measure Ω (z (φ k))).variation Set.univ).toReal)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ (hz_td2_lt (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hz₀_td2 : HasDistTD2Measure Ω z₀ 0 := limit_td2_zero_of_tendsto hz_XT hz₀_tend htd_zero
  have hz₀_k : z₀ ∈ zeroTraceKernel Ω :=
    mem_zeroTraceKernel_iff.mpr ⟨by simpa using hz₀_w0, hz₀_td2⟩
  have hz₀_eq0 : z₀ = 0 := by
    rw [← kernelProj_idempotent hΩ hconn hne hz₀_k, hz₀_P0]
  rw [hz₀_eq0, norm_zero] at hz₀_norm
  norm_num at hz₀_norm

/-- **Proposition 4.4 (`prop:dense_coercivity`)**: on a bounded connected Lipschitz domain
`Ω ⊂ ℝ²`:
1. (Zero-trace coercivity) There exists `C₀ > 0` such that
   `‖u - P₀ u‖_{W^{1,1}(Ω)} ≤ C₀ |TD²u|(Ω)` for every `u ∈ W^{1,1}_0(Ω) ∩ 𝒳_T(Ω)`.
2. (Prescribed-trace coercivity) For any fixed `ψ_b ∈ W^{1,1}(Ω)` with `TD²ψ_b ∈ L¹(Ω; ℝ²)`,
   there exists `C > 0` such that `‖ψ - P₀ ψ‖_{W^{1,1}(Ω)} ≤ C (1 + |TD²ψ|(Ω))` for every
   `ψ ∈ ℬ(ψ_b)`. -/
theorem proposition_4_4_coercivity {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2)) :
    (∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ u : W1p volume Ω 1, u ∈ w1p0Submodule volume Ω 1 → u ∈ XT Ω →
        ‖u - kernelProj Ω u‖ ≤ C₀ * ((td2Measure Ω u).variation Set.univ).toReal) ∧
    (∀ ψb : W1p volume Ω 1, FiniteEnergyLifting Ω ψb →
      ∃ C : ℝ, 0 < C ∧
        ∀ ψ : W1p volume Ω 1, ψ ∈ AdmissibleB Ω ψb →
          ‖ψ - kernelProj Ω ψ‖ ≤ C * (1 + ((td2Measure Ω ψ).variation Set.univ).toReal)) := by
  have hzero := zero_trace_coercivity hne hΩ hconn
  refine ⟨hzero, fun ψb hψb ↦ ?_⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hzero
  obtain ⟨gb, hgb⟩ := finiteEnergyLifting_iff.mp hψb
  let C : ℝ := ‖ψb - kernelProj Ω ψb‖ + C₀ * (1 + ((td2Measure Ω ψb).variation Set.univ).toReal)
  refine ⟨C, add_pos_of_nonneg_of_pos (norm_nonneg _)
    (mul_pos hC₀_pos (by
      have hnn : 0 ≤ ((td2Measure Ω ψb).variation Set.univ).toReal := ENNReal.toReal_nonneg
      linarith only [hnn])), fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ_XT, htr⟩ := mem_admissibleB_iff.mp hψ
  have hψb_XT : ψb ∈ XT Ω := (mem_admissibleB_iff.mp hψb.mem_admissibleB).1
  have hdiff_td2 : HasDistTD2Measure Ω (ψ - ψb) (td2Measure Ω ψ - td2Measure Ω ψb) :=
    hasDistTD2Measure_sub (hasDistTD2Measure_td2Measure hψ_XT) (hasDistTD2Measure_td2Measure hψb_XT)
  have hXT_diff : ψ - ψb ∈ XT Ω := mem_XT_iff.mpr ⟨_, hdiff_td2⟩
  have hvar_sub : ((td2Measure Ω (ψ - ψb)).variation Set.univ).toReal ≤
      ((td2Measure Ω ψ).variation Set.univ).toReal +
      ((td2Measure Ω ψb).variation Set.univ).toReal := by
    have hfin1 : IsFiniteMeasure (td2Measure Ω ψ).variation :=
      ⟨VectorMeasure.hasBoundedVariation_iff.mp (hasDistTD2Measure_td2Measure hψ_XT).1⟩
    have hfin2 : IsFiniteMeasure (td2Measure Ω ψb).variation :=
      ⟨VectorMeasure.hasBoundedVariation_iff.mp (hasDistTD2Measure_td2Measure hψb_XT).1⟩
    rw [td2Measure_eq hdiff_td2]
    have hle := variation_sub_le' (td2Measure Ω ψ) (td2Measure Ω ψb) Set.univ
    calc ((td2Measure Ω ψ - td2Measure Ω ψb).variation Set.univ).toReal
        ≤ ((td2Measure Ω ψ).variation Set.univ + (td2Measure Ω ψb).variation Set.univ).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(measure_lt_top _ _).ne,
            (measure_lt_top _ _).ne⟩) hle
      _ = ((td2Measure Ω ψ).variation Set.univ).toReal +
          ((td2Measure Ω ψb).variation Set.univ).toReal :=
          ENNReal.toReal_add (measure_lt_top _ _).ne (measure_lt_top _ _).ne
  have hsplit : ψ - kernelProj Ω ψ =
      (ψb - kernelProj Ω ψb) + ((ψ - ψb) - kernelProj Ω (ψ - ψb)) := by
    simp [map_sub]; abel
  have h1 : ‖ψ - kernelProj Ω ψ‖ ≤
      ‖ψb - kernelProj Ω ψb‖ + ‖(ψ - ψb) - kernelProj Ω (ψ - ψb)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have h2 : ‖(ψ - ψb) - kernelProj Ω (ψ - ψb)‖ ≤
      C₀ * ((td2Measure Ω (ψ - ψb)).variation Set.univ).toReal :=
    hC₀ (ψ - ψb) htr hXT_diff
  have h3 : C₀ * ((td2Measure Ω (ψ - ψb)).variation Set.univ).toReal ≤
      C₀ * (((td2Measure Ω ψ).variation Set.univ).toReal +
        ((td2Measure Ω ψb).variation Set.univ).toReal) :=
    mul_le_mul_of_nonneg_left hvar_sub hC₀_pos.le
  have halg : ∀ (c C₀ a b : ℝ), 0 ≤ c → 0 < C₀ → 0 ≤ a → 0 ≤ b →
      c + C₀ * (a + b) ≤ (c + C₀ * (1 + b)) * (1 + a) := fun c C₀ a b hc hC₀ ha hb ↦ by
    have hd : (c + C₀ * (1 + b)) * (1 + a) - (c + C₀ * (a + b)) =
        c * a + C₀ + C₀ * a * b := by ring
    have hnn : 0 ≤ c * a + C₀ + C₀ * a * b :=
      add_nonneg (add_nonneg (mul_nonneg hc ha) hC₀.le) (mul_nonneg (mul_nonneg hC₀.le ha) hb)
    linarith only [hd, hnn]
  have h4 := halg ‖ψb - kernelProj Ω ψb‖ C₀
    ((td2Measure Ω ψ).variation Set.univ).toReal ((td2Measure Ω ψb).variation Set.univ).toReal
    (norm_nonneg _) hC₀_pos ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact h1.trans ((add_le_add le_rfl (h2.trans h3)).trans h4)

end Papers.arxiv_2611_07837
