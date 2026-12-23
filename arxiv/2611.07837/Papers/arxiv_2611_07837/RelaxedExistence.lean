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

public import Papers.arxiv_2611_07837.VectorMeasureWeakStar

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Sections 5.1–5.2: Closedness, Compactness, and Existence of Relaxed Minimizers

Formalizes Lemma 5.1, Proposition 5.2, Corollary 5.3, and Theorem 5.4 of
`arXiv:2611.07837v2`:

* `lemma_5_1_relaxed_dense_closedness` (Lemma 5.1, `lem:relaxed_dense_closedness`).
* `proposition_5_2_compactness` (Proposition 5.2, `prop:relaxed_dense_compactness`).
* `corollary_5_3_sublevels` (Corollary 5.3, `cor:relaxed_sublevels`).
* `theorem_5_4_existence` (Theorem 5.4, `thm:relaxed_dense_existence`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped CompactlySupported ContDiff Distributions ENNReal InnerProductSpace NNReal Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Private Helpers for `liminf`, Vector Measures, and Test-Function Approximation -/

private lemma integrableOn_value_mul_of_cont_cpt {Ω : Opens R2} (ψ : W1p volume Ω 1)
    {g : R2 → ℝ} (hg : Continuous g ∧ HasCompactSupport g) :
    IntegrableOn (fun x ↦ W1p.value ψ x * g x) (Ω : Set R2) volume := by
  obtain ⟨B, hB⟩ := hg.2.exists_bound_of_continuous hg.1
  exact ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value ψ))).norm.const_mul (max B 0)).mono'
    ((Lp.aestronglyMeasurable (W1p.value ψ)).mul hg.1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))

private lemma isBoundedUnder_ge_of_forall {g : ℕ → ℝ} {a : ℝ} (ha : ∀ n, a ≤ g n) :
    IsBoundedUnder (· ≥ ·) atTop g :=
  ⟨a, by rw [Filter.eventually_map]; exact Eventually.of_forall ha⟩

private lemma isCoboundedUnder_ge_of_forall {g : ℕ → ℝ} {b : ℝ} (hb : ∀ n, g n ≤ b) :
    IsCoboundedUnder (· ≥ ·) atTop g :=
  ⟨b, fun r hr ↦ by
    rw [Filter.eventually_map] at hr
    obtain ⟨n, hn⟩ := (hr.and (Eventually.of_forall hb)).exists
    exact hn.1.trans hn.2⟩

private lemma le_liminf_of_forall_le {g : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ n, a ≤ g n) (hb : ∀ n, g n ≤ b) : a ≤ liminf g atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_of_forall hb) (Eventually.of_forall ha)

private lemma liminf_le_of_forall_le {g : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ n, a ≤ g n) (hb : ∀ n, g n ≤ b) : liminf g atTop ≤ b :=
  liminf_le_of_le (isBoundedUnder_ge_of_forall ha) fun r hr ↦ by
    obtain ⟨n, hn⟩ := (hr.and (Eventually.of_forall hb)).exists
    exact hn.1.trans hn.2

private lemma tendsto_le_liminf_of_le {f g : ℕ → ℝ} {l M : ℝ}
    (hf : Tendsto f atTop (𝓝 l)) (hfg : ∀ n, f n ≤ g n) (hhi : ∀ n, g n ≤ M) :
    l ≤ liminf g atTop := by
  rw [← hf.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hfg) hf.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_forall hhi)

private lemma liminf_le_of_tendsto_ge {f g : ℕ → ℝ} {l : ℝ}
    (hf : Tendsto f atTop (𝓝 l)) (hgf : ∀ n, g n ≤ f n) (hlo : ∀ n, 0 ≤ g n) :
    liminf g atTop ≤ l := by
  rw [← hf.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hgf) (isBoundedUnder_ge_of_forall hlo)
    hf.isCoboundedUnder_ge

private lemma liminf_const_mul_eq {g : ℕ → ℝ} {c M : ℝ} (hc : 0 ≤ c)
    (hlo : ∀ n, 0 ≤ g n) (hhi : ∀ n, g n ≤ M) :
    liminf (fun n ↦ c * g n) atTop = c * liminf g atTop := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hbg := isBoundedUnder_ge_of_forall hlo
    have hcg := isCoboundedUnder_ge_of_forall hhi
    have hbc := isBoundedUnder_ge_of_forall fun n ↦ mul_nonneg hc (hlo n)
    have hcc := isCoboundedUnder_ge_of_forall fun n ↦ mul_le_mul_of_nonneg_left (hhi n) hc
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      have hev := eventually_lt_of_lt_liminf hr hbc
      have hdiv : r / c ≤ liminf g atTop :=
        le_liminf_of_le hcg (hev.mono fun n hn ↦ (div_lt_iff₀ hcp).mpr (by linarith) |>.le)
      have := mul_le_mul_of_nonneg_left hdiv hc
      rwa [mul_div_cancel₀ r hcp.ne'] at this
    · have hle : ∀ r, r < liminf g atTop → c * r ≤ liminf (fun n ↦ c * g n) atTop := fun r hr ↦
        le_liminf_of_le hcc
          ((eventually_lt_of_lt_liminf hr hbg).mono fun n hn ↦
            mul_le_mul_of_nonneg_left hn.le hc)
      refine le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_
      have hdiv : s / c < liminf g atTop := (div_lt_iff₀ hcp).mpr (by linarith)
      have := hle (s / c) hdiv
      rwa [mul_div_cancel₀ s hcp.ne'] at this

private lemma integral_coord_sub {Ω : Opens R2} (μ : VectorMeasure Ω R2)
    [hfin : IsFiniteMeasure μ.variation] (i : Fin 2) {f g : Ω → ℝ}
    (hf : (coordSignedMeasure μ i).Integrable f) (hg : (coordSignedMeasure μ i).Integrable g) :
    (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i]) -
      (∫ᵛ x : Ω, g x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i]) =
      ∫ᵛ x : Ω, (f x - g x) ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] := by
  let σ := coordSignedMeasure μ i
  have hle := variation_coordSignedMeasure_le μ i
  have : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le _ hle
  have hpos_le : σ.toJordanDecomposition.posPart ≤ σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_right le_rfl
  have hneg_le : σ.toJordanDecomposition.negPart ≤ σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; exact Measure.le_add_left le_rfl
  change (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]) -
      (∫ᵛ x : Ω, g x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]) =
      ∫ᵛ x : Ω, (f - g) x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hf,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hg,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ (hf.sub hg),
    show ∫ x : Ω, (f - g) x ∂σ.toJordanDecomposition.posPart =
        (∫ x : Ω, f x ∂σ.toJordanDecomposition.posPart) -
        (∫ x : Ω, g x ∂σ.toJordanDecomposition.posPart) from
      integral_sub (hf.mono_measure hpos_le) (hg.mono_measure hpos_le),
    show ∫ x : Ω, (f - g) x ∂σ.toJordanDecomposition.negPart =
        (∫ x : Ω, f x ∂σ.toJordanDecomposition.negPart) -
        (∫ x : Ω, g x ∂σ.toJordanDecomposition.negPart) from
      integral_sub (hf.mono_measure hneg_le) (hg.mono_measure hneg_le)]
  ring

private lemma variation_sub_le_rel {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ₁ μ₂ : VectorMeasure X E) :
    (μ₁ - μ₂).variation ≤ μ₁.variation + μ₂.variation := by
  have hneg : (-μ₂).variation ≤ μ₂.variation :=
    Measure.le_iff.mpr fun E hE ↦
      VectorMeasure.variation_apply_le_of_forall_eNorm_le hE fun A _ _ ↦ by
        change ‖-μ₂ A‖ₑ ≤ μ₂.variation A
        rw [eNorm_neg]
        exact VectorMeasure.eNorm_measure_le_variation μ₂ A
  rw [sub_eq_add_neg]
  exact (VectorMeasure.variation_add_le (μ := μ₁) (ν := -μ₂)).trans (add_le_add_right hneg _)

private lemma exists_testFunction_dist_le_of_cc {Ω : Opens R2} (f : C_c(Ω, ℝ)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ φ : 𝓓(Ω, ℝ), ∀ x : Ω, |φ x - f x| ≤ δ := by
  classical
  let K : Set R2 := (Subtype.val : Ω → R2) '' tsupport (f : Ω → ℝ)
  have hK_cpt : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hK_sub : K ⊆ (Ω : Set R2) := by rintro _ ⟨x, _, rfl⟩; exact x.2
  obtain ⟨r, hr_pos, hthick⟩ : ∃ r : ℝ, 0 < r ∧ cthickening r K ⊆ (Ω : Set R2) := by
    by_cases hne : K.Nonempty
    · obtain ⟨r, hr, hsub⟩ := hK_cpt.exists_thickening_subset_open Ω.isOpen hK_sub
      exact ⟨r / 2, by linarith, (cthickening_subset_thickening' hr (by linarith) K).trans hsub⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, by rw [hne]; simp⟩
  let fe : R2 → ℝ := fun x ↦ if h : x ∈ (Ω : Set R2) then f ⟨x, h⟩ else 0
  have hfe_ts : tsupport fe ⊆ K :=
    closure_minimal (fun x hx ↦ by
      by_cases hm : x ∈ (Ω : Set R2)
      · exact ⟨⟨x, hm⟩, subset_tsupport _ fun h0 ↦ hx (by
          dsimp only [fe]; rw [dite_eq_left hm]; exact h0), rfl⟩
      · exact absurd (by dsimp only [fe]; rw [dite_eq_right hm]) hx) hK_cpt.isClosed
  have hfe_cont : Continuous fe := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hm : x ∈ (Ω : Set R2)
    · let g : R2 → Ω := fun y ↦ if hy : y ∈ (Ω : Set R2) then ⟨y, hy⟩ else ⟨x, hm⟩
      have hg_cont : ContinuousAt g x := by
        have : ContinuousOn g (Ω : Set R2) :=
          continuousOn_iff_continuous_domRestrict.mpr (by
            have heq : (Ω : Set R2).domRestrict g = id := funext fun y ↦ by
              ext; dsimp only [Set.domRestrict, g, id]; rw [dite_eq_left y.2]
            rw [heq]; exact continuous_id)
        exact this.continuousAt (Ω.isOpen.mem_nhds hm)
      refine (f.continuous.continuousAt.comp hg_cont).congr_of_eventuallyEq ?_
      filter_upwards [Ω.isOpen.mem_nhds hm] with y hy
      dsimp only [fe, g, Function.comp_apply]; rw [dite_eq_left hy, dite_eq_left hy]; rfl
    · have hev : fe =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds (fun h ↦ hm (hK_sub h))] with y hy
        by_contra hne; exact hy (hfe_ts (subset_tsupport _ hne))
      exact continuousAt_const.congr_of_eventuallyEq hev
  obtain ⟨φ, _, hdist⟩ := hfe_cont.exists_testFunction_dist_le hK_cpt hfe_ts hr_pos hthick hδ
  exact ⟨φ, fun x ↦ by simpa [Real.dist_eq, fe, x.2] using hdist x.1⟩

private lemma tendsto_pairing_of_tendsto_w1p {Ω : Opens R2} {ψn : ℕ → W1p volume Ω 1}
    {ψ : W1p volume Ω 1} (htend : Tendsto ψn atTop (𝓝 ψ))
    (T : 𝓓(Ω, ℝ) → R2 → ℝ)
    (hT : ∀ φ : 𝓓(Ω, ℝ), Continuous (T φ) ∧ HasCompactSupport (T φ)) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set R2), W1p.value (ψn n) x * T φ x) atTop
      (𝓝 (∫ x in (Ω : Set R2), W1p.value ψ x * T φ x)) := by
  obtain ⟨hcd, hcpt⟩ := hT φ
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuous hcd
  rw [Metric.tendsto_atTop]; intro ε hε
  have hvt := W1p.valueL.continuous.continuousAt.tendsto.comp htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvt (ε / (max B 0 + 1)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff : (∫ x in (Ω : Set R2), W1p.value (ψn n) x * T φ x) -
      (∫ x in (Ω : Set R2), W1p.value ψ x * T φ x) =
      ∫ x in (Ω : Set R2), (W1p.value (ψn n) x - W1p.value ψ x) * T φ x := by
    rw [← integral_sub (integrableOn_value_mul_of_cont_cpt (ψn n) ⟨hcd, hcpt⟩)
      (integrableOn_value_mul_of_cont_cpt ψ ⟨hcd, hcpt⟩)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (sub_mul _ _ _).symm)
  rw [hdiff]
  have hv_int : IntegrableOn (fun x ↦ W1p.value (ψn n) x - W1p.value ψ x) (Ω : Set R2) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp _)).sub (memLp_one_iff_integrable.mp (Lp.memLp _))
  calc |∫ x in (Ω : Set R2), (W1p.value (ψn n) x - W1p.value ψ x) * T φ x|
      ≤ ∫ x in (Ω : Set R2), ‖(W1p.value (ψn n) x - W1p.value ψ x) * T φ x‖ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in (Ω : Set R2), max B 0 * ‖W1p.value (ψn n) x - W1p.value ψ x‖ :=
        integral_mono_ae ((hv_int.norm.const_mul (max B 0)).mono'
          (hv_int.aestronglyMeasurable.mul hcd.aestronglyMeasurable).norm
          (ae_of_all _ fun x ↦ by
            rw [norm_norm, norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _)))
          (hv_int.norm.const_mul _) (ae_of_all _ fun x ↦ by
            dsimp only; rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))
    _ = max B 0 * ‖W1p.value (ψn n) - W1p.value ψ‖ := by
        rw [integral_const_mul, ← W1p.value_sub, w1p_norm_value_eq_integral (ψn n - ψ)]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [W1p.value_sub_ae (ψn n) ψ] with x hx
        rw [hx]; rfl
    _ < (max B 0 + 1) * (ε / (max B 0 + 1)) := by
        have hdn : ‖W1p.value (ψn n) - W1p.value ψ‖ < ε / (max B 0 + 1) := by
          simpa [dist_eq_norm, W1p.valueL_apply] using hN n hn
        calc max B 0 * ‖W1p.value (ψn n) - W1p.value ψ‖
            ≤ max B 0 * (ε / (max B 0 + 1)) :=
              mul_le_mul_of_nonneg_left hdn.le (le_max_right B 0)
          _ < (max B 0 + 1) * (ε / (max B 0 + 1)) :=
              mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma td2Test0_lin (Ω : Opens R2) (a b : ℝ) (φ₁ φ₂ : 𝓓(Ω, ℝ)) (x : R2) :
    td2Test0 Ω (a • φ₁ + b • φ₂) x = a * td2Test0 Ω φ₁ x + b * td2Test0 Ω φ₂ x := by
  have hfd : ∀ φ : 𝓓(Ω, ℝ), td2Test0 Ω φ x =
      2 * fderiv ℝ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 0 1) := fun φ ↦ by
    dsimp only [td2Test0]
    have h1 : (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) =
        fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1) :=
      funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
    have hc1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1)) :=
      (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    rw [h1, (hc1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [hfd, hfd, hfd]
  have hinner : (fun y ↦ fderiv ℝ ((a • φ₁ + b • φ₂ : 𝓓(Ω, ℝ)) : R2 → ℝ) y
      (EuclideanSpace.single 1 1)) = fun y ↦
      a * fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single 1 1) +
      b * fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single 1 1) := funext fun y ↦ by
    have hd1 := φ₁.contDiff.differentiable (by simp) y
    have hd2 := φ₂.contDiff.differentiable (by simp) y
    have hf := (hd1.hasFDerivAt.const_smul a).add (hd2.hasFDerivAt.const_smul b)
    have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1)) hf.fderiv
    simpa using this
  rw [hinner]
  have hc1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single 1 1)) :=
    (φ₁.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hc2 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single 1 1)) :=
    (φ₂.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hf := ((hc1.differentiable (by simp) x).hasFDerivAt.const_mul a).add
    ((hc2.differentiable (by simp) x).hasFDerivAt.const_mul b)
  have hval := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) hf.fderiv
  have hval' : fderiv ℝ (fun y ↦
      a * fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single 1 1) +
      b * fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 0 1) =
      a * fderiv ℝ (fun y ↦ fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 0 1) +
      b * fderiv ℝ (fun y ↦ fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 0 1) := by
    have heq := hf.fderiv
    change fderiv ℝ ((fun y ↦ a * fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single 1 1)) +
      (fun y ↦ b * fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single 1 1)))
      x (EuclideanSpace.single 0 1) = _
    rw [heq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hval']; ring

private lemma td2Test1_lin (Ω : Opens R2) (a b : ℝ) (φ₁ φ₂ : 𝓓(Ω, ℝ)) (x : R2) :
    td2Test1 Ω (a • φ₁ + b • φ₂) x = a * td2Test1 Ω φ₁ x + b * td2Test1 Ω φ₂ x := by
  have hfd : ∀ φ : 𝓓(Ω, ℝ), td2Test1 Ω φ x =
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 0 1))
        x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single 1 1))
        x (EuclideanSpace.single 1 1) := fun φ ↦ by
    dsimp only [td2Test1]
    have hp : ∀ j : Fin 2, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1) := fun j ↦ by
      have h1 : (fun y ↦ lineDeriv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1)) =
          fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1) :=
        funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
      have hc1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : R2 → ℝ) y (EuclideanSpace.single j 1)) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
      rw [h1, (hc1.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [hp 0, hp 1]
  rw [hfd, hfd, hfd]
  have hstep : ∀ j : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ ((a • φ₁ + b • φ₂ : 𝓓(Ω, ℝ)) : R2 → ℝ) y
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) =
      a * fderiv ℝ (fun y ↦ fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single j 1) +
      b * fderiv ℝ (fun y ↦ fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single j 1) := fun j ↦ by
    have hinner : (fun y ↦ fderiv ℝ ((a • φ₁ + b • φ₂ : 𝓓(Ω, ℝ)) : R2 → ℝ) y
        (EuclideanSpace.single j 1)) = fun y ↦
        a * fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single j 1) +
        b * fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single j 1) := funext fun y ↦ by
      have hd1 := φ₁.contDiff.differentiable (by simp) y
      have hd2 := φ₂.contDiff.differentiable (by simp) y
      have hf := (hd1.hasFDerivAt.const_smul a).add (hd2.hasFDerivAt.const_smul b)
      have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hf.fderiv
      simpa using this
    rw [hinner]
    have hc1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single j 1)) :=
      (φ₁.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hc2 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single j 1)) :=
      (φ₂.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hf := ((hc1.differentiable (by simp) x).hasFDerivAt.const_mul a).add
      ((hc2.differentiable (by simp) x).hasFDerivAt.const_mul b)
    change fderiv ℝ ((fun y ↦ a * fderiv ℝ (φ₁ : R2 → ℝ) y (EuclideanSpace.single j 1)) +
      (fun y ↦ b * fderiv ℝ (φ₂ : R2 → ℝ) y (EuclideanSpace.single j 1)))
      x (EuclideanSpace.single j 1) = _
    rw [hf.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hstep 0, hstep 1]; ring

/-! ### 2. Modular Proof of Lemma 5.1 (`lem:relaxed_dense_closedness`) -/

private lemma closedness_limit_measure {Ω : Opens R2} {ψb ψ : W1p volume Ω 1} {M : ℝ}
    (ψn : ℕ → W1p volume Ω 1)
    (hB : ∀ n, ψn n ∈ AdmissibleB Ω ψb)
    (htend : Tendsto ψn atTop (𝓝 ψ))
    (hvar_bd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ π * M) :
    ∃ μ : VectorMeasure Ω R2,
      HasDistTD2Measure Ω ψ μ ∧
      ψ ∈ AdmissibleB Ω ψb ∧
      (μ.variation Set.univ).toReal ≤ 4 * (π * M) := by
  let L : ℝ := liminf (fun n ↦ ((td2Measure Ω (ψn n)).variation Set.univ).toReal) atTop
  have hL_nn : 0 ≤ L := le_liminf_of_forall_le (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd
  have hL_le : L ≤ π * M := liminf_le_of_forall_le (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd
  have hbd_lim : ∀ (T : 𝓓(Ω, ℝ) → R2 → ℝ) (i : Fin 2),
      (∀ φ : 𝓓(Ω, ℝ), Continuous (T φ) ∧ HasCompactSupport (T φ)) →
      (∀ n (φ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set R2), W1p.value (ψn n) x * T φ x =
        ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (ψn n)) i]) →
      ∀ φ : 𝓓(Ω, ℝ), ∀ Bv : ℝ, 0 ≤ Bv → (∀ x, |φ x| ≤ Bv) →
        |∫ x in (Ω : Set R2), W1p.value ψ x * T φ x| ≤ L * Bv := by
    intro T i hT heq φ Bv hBv hφB
    have hL_t := (tendsto_pairing_of_tendsto_w1p htend T hT φ).abs
    have hle_n : ∀ n, |∫ x in (Ω : Set R2), W1p.value (ψn n) x * T φ x| ≤
        Bv * ((td2Measure Ω (ψn n)).variation Set.univ).toReal := fun n ↦ by
      rw [heq n φ]
      have : IsFiniteMeasure (td2Measure Ω (ψn n)).variation :=
        ⟨VectorMeasure.hasBoundedVariation_iff.mp
          (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).1⟩
      exact abs_integral_coord_le_mul_variation _ i
        (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable hBv (fun x ↦ hφB x.1)
    have hlim_le := tendsto_le_liminf_of_le hL_t hle_n
      (fun n ↦ mul_le_mul_of_nonneg_left (hvar_bd n) hBv)
    rw [liminf_const_mul_eq hBv (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd] at hlim_le
    linarith
  obtain ⟨μ0p, μ0n, _, _, h0p_m, h0n_m, h0_rep⟩ :=
    td2_functional_cont_ext hL_nn (td2Test0 Ω) (td2Test0_lin Ω) (td2Test0_cont_cpt Ω)
      (hbd_lim (td2Test0 Ω) 0 (td2Test0_cont_cpt Ω)
        (fun n φ ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).2.1 φ))
  obtain ⟨μ1p, μ1n, _, _, h1p_m, h1n_m, h1_rep⟩ :=
    td2_functional_cont_ext hL_nn (td2Test1 Ω) (td2Test1_lin Ω) (td2Test1_cont_cpt Ω)
      (hbd_lim (td2Test1 Ω) 1 (td2Test1_cont_cpt Ω)
        (fun n φ ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).2.2 φ))
  have : IsFiniteMeasure μ0p := ⟨h0p_m.trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ0n := ⟨h0n_m.trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ1p := ⟨h1p_m.trans_lt ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ1n := ⟨h1n_m.trans_lt ENNReal.ofReal_lt_top⟩
  let eCLM : Fin 2 → ℝ →L[ℝ] R2 :=
    fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  let σ0 : SignedMeasure Ω := μ0p.toSignedMeasure - μ0n.toSignedMeasure
  let σ1 : SignedMeasure Ω := μ1p.toSignedMeasure - μ1n.toSignedMeasure
  let μ : VectorMeasure Ω R2 :=
    VectorMeasure.mapRangeL (eCLM 0) σ0 + VectorMeasure.mapRangeL (eCLM 1) σ1
  have hcoord : coordSignedMeasure μ 0 = σ0 ∧ coordSignedMeasure μ 1 = σ1 := by
    constructor <;> (ext s _; simp [μ, eCLM, coordSignedMeasure_apply])
  have hts_var : ∀ (ν : Measure Ω) [IsFiniteMeasure ν],
      ν.toSignedMeasure.variation Set.univ ≤ ν Set.univ := fun ν _ ↦
    VectorMeasure.variation_apply_le_of_forall_eNorm_le MeasurableSet.univ fun A hA _ ↦ by
      rw [Measure.toSignedMeasure_apply_measurable hA, Real.eNorm_eq_ofReal_abs, Measure.real,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_lt_top ν A).ne]
  have hnorm_single : ∀ i : Fin 2, ‖eCLM i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
      simp only [eCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        norm_smul, one_mul]
      have : ‖(EuclideanSpace.single i (1 : ℝ) : R2)‖ = 1 := by fin_cases i <;> simp
      rw [this, mul_one]
  have hmap_le : ∀ (i : Fin 2) (νp νn : Measure Ω) [IsFiniteMeasure νp] [IsFiniteMeasure νn],
      νp Set.univ ≤ ENNReal.ofReal L → νn Set.univ ≤ ENNReal.ofReal L →
      (VectorMeasure.mapRangeL (eCLM i)
        (νp.toSignedMeasure - νn.toSignedMeasure)).variation Set.univ ≤
        ENNReal.ofReal L + ENNReal.ofReal L := fun i νp νn _ _ hp hn ↦ by
    have hv1 := VectorMeasure.variation_mapRangeL_le
      (eCLM i) (νp.toSignedMeasure - νn.toSignedMeasure) Set.univ
    have h1 : ((‖eCLM i‖₊ : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
      simpa [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe] using hnorm_single i
    have hv2 : (νp.toSignedMeasure - νn.toSignedMeasure).variation Set.univ ≤
        νp.toSignedMeasure.variation Set.univ + νn.toSignedMeasure.variation Set.univ :=
      variation_sub_le_rel νp.toSignedMeasure νn.toSignedMeasure Set.univ
    have hv3 : (VectorMeasure.mapRangeL (eCLM i)
        (νp.toSignedMeasure - νn.toSignedMeasure)).variation Set.univ ≤
        νp.toSignedMeasure.variation Set.univ + νn.toSignedMeasure.variation Set.univ :=
      hv1.trans ((mul_le_mul' h1 hv2).trans_eq (one_mul _))
    exact hv3.trans ((add_le_add (hts_var νp) (hts_var νn)).trans (add_le_add hp hn))
  have htot : μ.variation Set.univ ≤ ENNReal.ofReal (4 * L) := by
    have hadd := VectorMeasure.variation_add_le
      (μ := VectorMeasure.mapRangeL (eCLM 0) σ0)
      (ν := VectorMeasure.mapRangeL (eCLM 1) σ1) Set.univ
    have hsum := add_le_add (hmap_le 0 μ0p μ0n h0p_m h0n_m) (hmap_le 1 μ1p μ1n h1p_m h1n_m)
    have h4 : (ENNReal.ofReal L + ENNReal.ofReal L) + (ENNReal.ofReal L + ENNReal.ofReal L) =
        ENNReal.ofReal (4 * L) := by
      rw [← ENNReal.ofReal_add hL_nn hL_nn, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    exact hadd.trans (hsum.trans_eq h4)
  have hμ_bv : VectorMeasure.HasBoundedVariation μ :=
    VectorMeasure.hasBoundedVariation_iff.mpr (htot.trans_lt ENNReal.ofReal_lt_top)
  have hμ_td2 : HasDistTD2Measure Ω ψ μ := by
    have hint_φ : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (φ : 𝓓(Ω, ℝ)),
        Integrable (fun x : Ω ↦ φ x) ν := fun ν _ φ ↦ by
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      exact (integrable_const (max B 0)).mono'
        (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ (hB x.1).trans (le_max_left B 0))
    refine ⟨hμ_bv, fun φ ↦ ?_, fun φ ↦ ?_⟩
    · rw [hcoord.1, VectorMeasure.integral_mul_toSignedMeasure_sub (hint_φ μ0p φ) (hint_φ μ0n φ)]
      exact h0_rep φ
    · rw [hcoord.2, VectorMeasure.integral_mul_toSignedMeasure_sub (hint_φ μ1p φ) (hint_φ μ1n φ)]
      exact h1_rep φ
  have hψ_tr : ψ - ψb ∈ w1p0Submodule volume Ω 1 :=
    (w1p0Submodule volume Ω 1).isClosed.mem_of_tendsto (htend.sub tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (mem_admissibleB_iff.mp (hB n)).2)
  have hvar_4M : (μ.variation Set.univ).toReal ≤ 4 * (π * M) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  exact ⟨μ, hμ_td2, mem_admissibleB_iff.mpr ⟨mem_XT_iff.mpr ⟨μ, hμ_td2⟩, hψ_tr⟩, hvar_4M⟩

private lemma closedness_sharp_variation {Ω : Opens R2} {ψb ψ : W1p volume Ω 1} {M : ℝ}
    (ψn : ℕ → W1p volume Ω 1)
    (hB : ∀ n, ψn n ∈ AdmissibleB Ω ψb)
    (htend : Tendsto ψn atTop (𝓝 ψ))
    (hvar_bd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ π * M)
    {μ : VectorMeasure Ω R2} (hμ_td2 : HasDistTD2Measure Ω ψ μ)
    (hvar_4M : (μ.variation Set.univ).toReal ≤ 4 * (π * M)) :
    (μ.variation Set.univ).toReal ≤
      liminf (fun n ↦ ((td2Measure Ω (ψn n)).variation Set.univ).toReal) atTop := by
  set L : ℝ := liminf (fun n ↦ ((td2Measure Ω (ψn n)).variation Set.univ).toReal) atTop
  have hL_nn : 0 ≤ L := le_liminf_of_forall_le (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd
  have hL_le : L ≤ π * M := liminf_le_of_forall_le (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd
  have hM_nn : 0 ≤ π * M := le_trans ENNReal.toReal_nonneg (hvar_bd 0)
  have : IsFiniteMeasure μ.variation := ⟨VectorMeasure.hasBoundedVariation_iff.mp hμ_td2.1⟩
  refine variation_univ_toReal_le_of_forall_cc_le μ hL_nn fun Φ hΦ_c hΦ_cpt hΦ_le ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (16 * (π * M + 1))
  have hδ_pos : 0 < δ := by positivity
  have hcoord_cc : ∀ i : Fin 2, ∃ φ : 𝓓(Ω, ℝ), ∀ x : Ω, |φ x - Φ x i| ≤ δ := fun i ↦ by
    let fi : C_c(Ω, ℝ) :=
      ⟨⟨fun x : Ω ↦ Φ x i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hΦ_c⟩,
        HasCompactSupport.of_support_subset_isCompact hΦ_cpt fun x hx ↦
          subset_tsupport _ (fun h0 ↦ hx (by simp [h0]))⟩
    exact exists_testFunction_dist_le_of_cc fi hδ_pos
  obtain ⟨φ₀, hφ₀⟩ := hcoord_cc 0
  obtain ⟨φ₁, hφ₁⟩ := hcoord_cc 1
  have htend_c : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)),
      Tendsto (fun n ↦
        ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (ψn n)) i])
        atTop (𝓝 (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])) := by
    intro i φ
    match i with
    | 0 =>
      simpa only [← hμ_td2.2.1 φ,
        fun n ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).2.1 φ]
        using tendsto_pairing_of_tendsto_w1p htend (td2Test0 Ω) (td2Test0_cont_cpt Ω) φ
    | 1 =>
      simpa only [← hμ_td2.2.2 φ,
        fun n ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).2.2 φ]
        using tendsto_pairing_of_tendsto_w1p htend (td2Test1 Ω) (td2Test1_cont_cpt Ω) φ
  have hpair_φ_le : |(∫ᵛ x : Ω, φ₀ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
      (∫ᵛ x : Ω, φ₁ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])| ≤
      (1 + 2 * δ) * L := by
    have hlim := ((htend_c 0 φ₀).add (htend_c 1 φ₁)).abs
    have hle_n : ∀ n,
        |(∫ᵛ x : Ω, φ₀ x ∂[ContinuousLinearMap.mul ℝ ℝ;
            coordSignedMeasure (td2Measure Ω (ψn n)) 0]) +
          (∫ᵛ x : Ω, φ₁ x ∂[ContinuousLinearMap.mul ℝ ℝ;
            coordSignedMeasure (td2Measure Ω (ψn n)) 1])| ≤
        (1 + 2 * δ) * ((td2Measure Ω (ψn n)).variation Set.univ).toReal := fun n ↦ by
      have : IsFiniteMeasure (td2Measure Ω (ψn n)).variation :=
        ⟨VectorMeasure.hasBoundedVariation_iff.mp
          (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).1⟩
      have hc : Continuous fun x : Ω ↦ mkR2 (φ₀ x) (φ₁ x) := by
        have heq : (fun x : Ω ↦ mkR2 (φ₀ x) (φ₁ x)) =
            fun x : Ω ↦ φ₀ x • EuclideanSpace.single 0 (1 : ℝ) +
              φ₁ x • EuclideanSpace.single 1 (1 : ℝ) := by
          funext x; ext j; fin_cases j <;> simp
        rw [heq]
        exact ((φ₀.continuous.comp continuous_subtype_val).smul continuous_const).add
          ((φ₁.continuous.comp continuous_subtype_val).smul continuous_const)
      have hbd_x : ∀ x : Ω, ‖mkR2 (φ₀ x) (φ₁ x)‖ ≤ 1 + 2 * δ := fun x ↦ by
        have hn : ‖mkR2 (φ₀ x) (φ₁ x) - Φ x‖ ≤ 2 * δ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, mkR2_apply_zero, mkR2_apply_one,
            Real.norm_eq_abs, sq_abs]
          nlinarith [abs_le.mp (hφ₀ x), abs_le.mp (hφ₁ x)]
        have htri := norm_add_le (mkR2 (φ₀ x) (φ₁ x) - Φ x) (Φ x)
        rw [sub_add_cancel] at htri
        linarith [hΦ_le x]
      have hp := abs_integral_pair_le_mul_variation (td2Measure Ω (ψn n))
        (Φ := fun x ↦ mkR2 (φ₀ x) (φ₁ x)) (B := 1 + 2 * δ) hc.aestronglyMeasurable
        (by linarith [hδ_pos]) hbd_x
      simpa only [mkR2_apply_zero, mkR2_apply_one] using hp
    have h1 := tendsto_le_liminf_of_le hlim hle_n
      (fun n ↦ mul_le_mul_of_nonneg_left (hvar_bd n) (by positivity))
    rwa [liminf_const_mul_eq (by positivity) (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd] at h1
  have hdiff_μ : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)), (∀ x : Ω, |φ x - Φ x i| ≤ δ) →
      |(∫ᵛ x : Ω, Φ x i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i]) -
        (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])| ≤
        δ * (μ.variation Set.univ).toReal := fun i φ hφ ↦ by
    have hσ_le := variation_coordSignedMeasure_le μ i
    have : IsFiniteMeasure (coordSignedMeasure μ i).variation := isFiniteMeasure_of_le _ hσ_le
    have h1 : (coordSignedMeasure μ i).Integrable (fun x : Ω ↦ Φ x i) :=
      (integrable_const (1 : ℝ)).mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hΦ_c).aestronglyMeasurable.mono_measure
          hσ_le)
        (ae_of_all _ fun x ↦ (PiLp.norm_apply_le _ i).trans (hΦ_le x))
    have h2 : (coordSignedMeasure μ i).Integrable (fun x : Ω ↦ φ x) := by
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      exact (integrable_const (max B 0)).mono'
        (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ (hB x.1).trans (le_max_left B 0))
    rw [integral_coord_sub μ i h1 h2]
    exact abs_integral_coord_le_mul_variation μ i
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hΦ_c).sub
        (φ.continuous.comp continuous_subtype_val)).aestronglyMeasurable
      hδ_pos.le (fun x ↦ by
        change |Φ x i - φ x| ≤ δ
        rw [abs_sub_comm]; exact hφ x)
  have hd0 := hdiff_μ 0 φ₀ hφ₀
  have hd1 := hdiff_μ 1 φ₁ hφ₁
  have hL_frac : (π * M) / (π * M + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have h2δL : 2 * δ * L ≤ ε / 8 := by
    calc 2 * δ * L ≤ 2 * δ * (π * M) := mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ = (ε / 8) * ((π * M) / (π * M + 1)) := by dsimp only [δ]; field_simp; ring
      _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left hL_frac (by linarith)
      _ = ε / 8 := mul_one _
  have h2δμ : 2 * δ * (μ.variation Set.univ).toReal ≤ ε / 2 := by
    calc 2 * δ * (μ.variation Set.univ).toReal
        ≤ 2 * δ * (4 * (π * M)) := mul_le_mul_of_nonneg_left hvar_4M (by positivity)
      _ = (ε / 2) * ((π * M) / (π * M + 1)) := by dsimp only [δ]; field_simp; ring
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hL_frac (by linarith)
      _ = ε / 2 := mul_one _
  have htri := abs_add_le
    ((∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) -
     (∫ᵛ x : Ω, φ₀ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]))
    ((∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]) -
     (∫ᵛ x : Ω, φ₁ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]))
  have h1 := abs_sub_le
    ((∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
     (∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]))
    ((∫ᵛ x : Ω, φ₀ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
     (∫ᵛ x : Ω, φ₁ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])) 0
  simp only [sub_zero] at h1
  have hsum_eq :
      ((∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
        (∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])) -
      ((∫ᵛ x : Ω, φ₀ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
        (∫ᵛ x : Ω, φ₁ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])) =
      ((∫ᵛ x : Ω, Φ x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) -
        (∫ᵛ x : Ω, φ₀ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0])) +
      ((∫ᵛ x : Ω, Φ x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]) -
        (∫ᵛ x : Ω, φ₁ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])) := by ring
  rw [hsum_eq] at h1
  linarith

private lemma closedness_weakStar {Ω : Opens R2} {ψb ψ : W1p volume Ω 1} {M : ℝ}
    (ψn : ℕ → W1p volume Ω 1)
    (hB : ∀ n, ψn n ∈ AdmissibleB Ω ψb)
    (htend : Tendsto ψn atTop (𝓝 ψ))
    (hvar_bd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ π * M)
    {μ : VectorMeasure Ω R2} (hμ_td2 : HasDistTD2Measure Ω ψ μ)
    (hμ_le : (μ.variation Set.univ).toReal ≤ π * M) :
    WeakStarConverges Ω (fun n ↦ td2Measure Ω (ψn n)) (td2Measure Ω ψ) := by
  have hM_nn : 0 ≤ π * M := le_trans ENNReal.toReal_nonneg (hvar_bd 0)
  rw [td2Measure_eq hμ_td2, weakStarConverges_iff]
  refine ⟨fun n ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).1,
    hμ_td2.1, fun f hf i ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (8 * (π * M + 1))
  have hδ_pos : 0 < δ := by positivity
  have hK_cpt : IsCompact {x : Ω | δ ≤ |f x|} := by
    have hmem : {x : Ω | |f x| < δ} ∈ cocompact Ω := by
      refine Filter.mem_of_superset (hf (Metric.ball_mem_nhds 0 hδ_pos)) fun x hx ↦ ?_
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
    rw [mem_cocompact] at hmem
    obtain ⟨K, hK, hsub⟩ := hmem
    exact hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.abs) fun x hx ↦ by
      by_contra hnot
      have hlt : |f x| < δ := hsub hnot
      exact not_lt.mpr hx hlt
  obtain ⟨χ, hχ_eq, hχ_mem⟩ := exists_cc_one_of_isCompact hK_cpt
  let g : C_c(Ω, ℝ) :=
    ⟨χ.toContinuousMap * f,
      HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  have hfg : ∀ x : Ω, |f x - g x| ≤ δ := fun x ↦ by
    by_cases hx : x ∈ {y : Ω | δ ≤ |f y|}
    · change |f x - χ x * f x| ≤ δ
      rw [hχ_eq x hx, one_mul, sub_self, abs_zero]
      exact hδ_pos.le
    · have hxlt : |f x| < δ := not_le.mp hx
      have h1 : |f x - χ x * f x| = |1 - χ x| * |f x| := by rw [← abs_mul]; congr 1; ring
      have h2 : |1 - χ x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [(hχ_mem x).2])]; linarith [(hχ_mem x).1]
      change |f x - χ x * f x| ≤ δ
      rw [h1]; nlinarith [abs_nonneg (f x)]
  obtain ⟨φ, hφ_a⟩ := exists_testFunction_dist_le_of_cc g hδ_pos
  have hfφ : ∀ x : Ω, |f x - φ x| ≤ 2 * δ := fun x ↦ by
    calc |f x - φ x| = |(f x - g x) + (g x - φ x)| := by ring_nf
      _ ≤ |f x - g x| + |g x - φ x| := abs_add_le _ _
      _ ≤ δ + δ := add_le_add (hfg x) (by rw [abs_sub_comm]; exact hφ_a x)
      _ = 2 * δ := by ring
  have hφ_lim : Tendsto (fun n ↦
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (ψn n)) i])
      atTop (𝓝 (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])) := by
    match i with
    | 0 =>
      simpa only [← hμ_td2.2.1 φ,
        fun n ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).2.1 φ]
        using tendsto_pairing_of_tendsto_w1p htend (td2Test0 Ω) (td2Test0_cont_cpt Ω) φ
    | 1 =>
      simpa only [← hμ_td2.2.2 φ,
        fun n ↦ (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).2.2 φ]
        using tendsto_pairing_of_tendsto_w1p htend (td2Test1 Ω) (td2Test1_cont_cpt Ω) φ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have herr : ∀ (ν : VectorMeasure Ω R2) [IsFiniteMeasure ν.variation],
      (ν.variation Set.univ).toReal ≤ π * M →
      |(∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure ν i]) -
        (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure ν i])| ≤
        2 * δ * (π * M) := fun ν _ hν ↦ by
    have hσ := variation_coordSignedMeasure_le ν i
    have : IsFiniteMeasure (coordSignedMeasure ν i).variation := isFiniteMeasure_of_le _ hσ
    have hf_i : (coordSignedMeasure ν i).Integrable (fun x : Ω ↦ f x) := by
      obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (hf (Metric.ball_mem_nhds 0 zero_lt_one))
      obtain ⟨Bk, hBk⟩ := hK.exists_bound_of_continuousOn f.continuous.continuousOn
      refine (integrable_const (max Bk 1)).mono'
        (f.continuous.aestronglyMeasurable.mono_measure hσ) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ K
      · exact (hBk x hx).trans (le_max_left _ _)
      · exact (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hsub hx :
          |f x| < 1).le.trans (le_max_right _ _)
    have hφ_i : (coordSignedMeasure ν i).Integrable (fun x : Ω ↦ φ x) := by
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      exact (integrable_const (max B 0)).mono'
        (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ (hB x.1).trans (le_max_left B 0))
    rw [integral_coord_sub ν i hf_i hφ_i]
    exact (abs_integral_coord_le_mul_variation ν i
      (f.continuous.sub (φ.continuous.comp continuous_subtype_val)).aestronglyMeasurable
      (by positivity) hfφ).trans (mul_le_mul_of_nonneg_left hν (by positivity))
  have : IsFiniteMeasure (td2Measure Ω (ψn n)).variation :=
    ⟨VectorMeasure.hasBoundedVariation_iff.mp
      (hasDistTD2Measure_td2Measure (mem_admissibleB_iff.mp (hB n)).1).1⟩
  have : IsFiniteMeasure μ.variation := ⟨VectorMeasure.hasBoundedVariation_iff.mp hμ_td2.1⟩
  have he1 := herr (td2Measure Ω (ψn n)) (hvar_bd n)
  have he2 := herr μ hμ_le
  have he3 :
      |(∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
          coordSignedMeasure (td2Measure Ω (ψn n)) i]) -
        (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have htri := abs_sub_le
    (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (ψn n)) i])
    (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (ψn n)) i])
    (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])
  have htri2 := abs_sub_le
    (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (td2Measure Ω (ψn n)) i])
    (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])
    (∫ᵛ x : Ω, f x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])
  rw [abs_sub_comm
    (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])] at htri2
  have hδ_lt : 2 * δ * (π * M) + 2 * δ * (π * M) + ε / 2 ≤ ε := by
    have hle : (π * M) / (π * M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc 2 * δ * (π * M) + 2 * δ * (π * M) + ε / 2
        = (ε / 2) * ((π * M) / (π * M + 1)) + ε / 2 := by dsimp only [δ]; field_simp; ring
      _ ≤ (ε / 2) * 1 + ε / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ε / 2)) le_rfl
      _ = ε := by ring
  linarith

/-- **Lemma 5.1 (`lem:relaxed_dense_closedness`)**: if `ψ_n ∈ ℬ(ψ_b)` converge strongly to `ψ` in
`W^{1,1}(Ω)` with uniformly bounded energy `𝒥[ψ_n] ≤ M`, then `ψ ∈ ℬ(ψ_b)`, `TD²ψ_n ⇀* TD²ψ` in
`𝓜(Ω; ℝ²)` for the entire sequence, and `𝒥[ψ] ≤ liminf_n 𝒥[ψ_n]`. -/
theorem lemma_5_1_relaxed_dense_closedness {Ω : Opens R2} {ψb ψ : W1p volume Ω 1}
    {M : ℝ} (ψn : ℕ → W1p volume Ω 1)
    (hB : ∀ n, ψn n ∈ AdmissibleB Ω ψb)
    (htend : Tendsto ψn atTop (𝓝 ψ))
    (hbd : ∀ n, relaxedEnergy Ω (ψn n) ≤ M) :
    ψ ∈ AdmissibleB Ω ψb ∧
    WeakStarConverges Ω (fun n ↦ td2Measure Ω (ψn n)) (td2Measure Ω ψ) ∧
    relaxedEnergy Ω ψ ≤ liminf (fun n ↦ relaxedEnergy Ω (ψn n)) atTop := by
  have hvar_bd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ π * M := fun n ↦ by
    have := hbd n; rw [relaxedEnergy_def] at this
    calc ((td2Measure Ω (ψn n)).variation Set.univ).toReal
        = π * ((1 / π) * ((td2Measure Ω (ψn n)).variation Set.univ).toReal) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ π * M := mul_le_mul_of_nonneg_left this Real.pi_pos.le
  obtain ⟨μ, hμ_td2, hψ_B, hvar_4M⟩ := closedness_limit_measure ψn hB htend hvar_bd
  have hμ_var_le := closedness_sharp_variation ψn hB htend hvar_bd hμ_td2 hvar_4M
  have hL_le : liminf (fun n ↦ ((td2Measure Ω (ψn n)).variation Set.univ).toReal) atTop ≤ π * M :=
    liminf_le_of_forall_le (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd
  have hwstar := closedness_weakStar ψn hB htend hvar_bd hμ_td2 (hμ_var_le.trans hL_le)
  refine ⟨hψ_B, hwstar, ?_⟩
  rw [relaxedEnergy_def, td2Measure_eq hμ_td2]
  have heq_lim : liminf (fun n ↦ relaxedEnergy Ω (ψn n)) atTop =
      (1 / π) * liminf (fun n ↦ ((td2Measure Ω (ψn n)).variation Set.univ).toReal) atTop := by
    simp only [relaxedEnergy_def]
    exact liminf_const_mul_eq (one_div_nonneg.mpr Real.pi_pos.le)
      (fun _ ↦ ENNReal.toReal_nonneg) hvar_bd
  rw [heq_lim]
  exact mul_le_mul_of_nonneg_left hμ_var_le (one_div_nonneg.mpr Real.pi_pos.le)

/-! ### 3. Proposition 5.2, Corollary 5.3, and Theorem 5.4 -/

private lemma kernelProj_normalizeStream_zero {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2))
    (u : W1p volume Ω 1) :
    kernelProj Ω (normalizeStream Ω u) = 0 := by
  rw [normalizeStream_def, (kernelProj Ω).map_sub,
    kernelProj_idem_apply hΩ hconn hne u, sub_self]

/-- **Proposition 5.2 (`prop:relaxed_dense_compactness`)**: compactness after normalization for
energy-bounded sequences in `ℬ(ψ_b)`. -/
theorem proposition_5_2_compactness {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2))
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb)
    {M : ℝ} (ψn : ℕ → W1p volume Ω 1)
    (hB : ∀ n, ψn n ∈ AdmissibleB Ω ψb)
    (hbd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ M) :
    (∀ n, normalizeStream Ω (ψn n) ∈ AdmissibleB Ω ψb ∧
      td2Measure Ω (normalizeStream Ω (ψn n)) = td2Measure Ω (ψn n) ∧
      relaxedEnergy Ω (normalizeStream Ω (ψn n)) = relaxedEnergy Ω (ψn n)) ∧
    (∃ (ψ : W1p volume Ω 1) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ψ ∈ AdmissibleB Ω ψb ∧
      kernelProj Ω ψ = 0 ∧
      Tendsto (fun k ↦ normalizeStream Ω (ψn (φ k))) atTop (𝓝 ψ) ∧
      WeakStarConverges Ω (fun k ↦ td2Measure Ω (ψn (φ k))) (td2Measure Ω ψ)) ∧
    ((¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R) →
      ∀ n, normalizeStream Ω (ψn n) = ψn n) := by
  have hinv : ∀ n, normalizeStream Ω (ψn n) ∈ AdmissibleB Ω ψb ∧
      td2Measure Ω (normalizeStream Ω (ψn n)) = td2Measure Ω (ψn n) ∧
      relaxedEnergy Ω (normalizeStream Ω (ψn n)) = relaxedEnergy Ω (ψn n) := fun n ↦ by
    obtain ⟨hXT, htr⟩ := mem_admissibleB_iff.mp (hB n)
    obtain ⟨htr', htd', hJ', _⟩ := normalizeStream_invariance hΩ hconn hne hXT htr
    refine ⟨mem_admissibleB_iff.mpr ⟨?_, htr'⟩, htd', hJ'⟩
    rw [normalizeStream_def, sub_eq_add_neg]
    exact mem_XT_add_kernel hXT
      ((zeroTraceKernel Ω).neg_mem (kernelProj_mem_zeroTraceKernel (ψn n)))
  obtain ⟨_, hcoerc⟩ := proposition_4_4_coercivity hne hΩ hconn
  obtain ⟨C, hC_pos, hC⟩ := hcoerc ψb hψb
  have hM_nn : 0 ≤ M := le_trans ENNReal.toReal_nonneg (hbd 0)
  have hK_nn : 0 ≤ C * (1 + M) + M :=
    add_nonneg (mul_nonneg hC_pos.le (by linarith only [hM_nn])) hM_nn
  have hbd_c : ∀ n, ‖W1p.gradient (normalizeStream Ω (ψn n))‖ +
      ((td2Measure Ω (normalizeStream Ω (ψn n))).variation Set.univ).toReal ≤
      C * (1 + M) + M := fun n ↦ by
    have hg : ‖W1p.gradient (normalizeStream Ω (ψn n))‖ ≤ C * (1 + M) := by
      have h1 := hC (ψn n) (hB n)
      rw [← normalizeStream_def] at h1
      exact (w1p_norm_gradient_le _).trans (h1.trans
        (mul_le_mul_of_nonneg_left (by linarith [hbd n]) hC_pos.le))
    have ht : ((td2Measure Ω (normalizeStream Ω (ψn n))).variation Set.univ).toReal ≤ M := by
      rw [(hinv n).2.1]; exact hbd n
    linarith only [hg, ht]
  obtain ⟨ψ, φ, hφ_mono, hφ_tend, _⟩ := claim_1_fixed_trace_compactness hΩ hK_nn
    (fun n ↦ normalizeStream Ω (ψn n))
    (fun n ↦ (mem_admissibleB_iff.mp (hinv n).1).1)
    (fun n ↦ (mem_admissibleB_iff.mp (hinv n).1).2) hbd_c
  obtain ⟨hψ_B, hwstar, _⟩ := lemma_5_1_relaxed_dense_closedness
    (M := (1 / π) * M) (fun k ↦ normalizeStream Ω (ψn (φ k)))
    (fun k ↦ (hinv (φ k)).1) hφ_tend
    (fun k ↦ by
      rw [(hinv (φ k)).2.2, relaxedEnergy_def]
      exact mul_le_mul_of_nonneg_left (hbd (φ k)) (one_div_nonneg.mpr Real.pi_pos.le))
  have hψ_P0 : kernelProj Ω ψ = 0 := by
    have ht1 : Tendsto (fun k ↦ kernelProj Ω (normalizeStream Ω (ψn (φ k)))) atTop
        (𝓝 (kernelProj Ω ψ)) :=
      (kernelProj Ω).continuous.continuousAt.tendsto.comp hφ_tend
    have ht2 : Tendsto (fun k ↦ kernelProj Ω (normalizeStream Ω (ψn (φ k)))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (kernelProj_normalizeStream_zero hne hΩ hconn _).symm
    exact tendsto_nhds_unique ht1 ht2
  have hfun_eq : (fun k ↦ td2Measure Ω (ψn (φ k))) =
      fun k ↦ td2Measure Ω (normalizeStream Ω (ψn (φ k))) :=
    funext fun k ↦ ((hinv (φ k)).2.1).symm
  have hwstar' : WeakStarConverges Ω (fun k ↦ td2Measure Ω (ψn (φ k))) (td2Measure Ω ψ) := by
    rw [hfun_eq]; exact hwstar
  exact ⟨hinv, ⟨ψ, φ, hφ_mono, hψ_B, hψ_P0, hφ_tend, hwstar'⟩,
    fun hnd n ↦ normalizeStream_eq_self_of_not_disk hnd (ψn n)⟩

/-- **Corollary 5.3 (`cor:relaxed_sublevels`)**: compactness of normalized relaxed sublevels
`ℬ̂_M`, equality `ℬ̂_M = ℬ_M` off disks, and unboundedness of nonempty `ℬ_M` on disks. -/
theorem corollary_5_3_sublevels {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2))
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb) {M : ℝ} (_hM : 0 ≤ M) :
    let BM : Set (W1p volume Ω 1) := {ψ | ψ ∈ AdmissibleB Ω ψb ∧ relaxedEnergy Ω ψ ≤ M}
    let BM_hat : Set (W1p volume Ω 1) := {ψ | ψ ∈ BM ∧ kernelProj Ω ψ = 0}
    IsCompact BM_hat ∧
    ((¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R) → BM_hat = BM) ∧
    ((∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R) →
      BM.Nonempty → ¬ Bornology.IsBounded (W1p.value '' BM)) := by
  intro BM BM_hat
  refine ⟨?_, ?_, ?_⟩
  · rw [isCompact_iff_isSeqCompact]
    intro ψn hψn
    have hB : ∀ n, ψn n ∈ AdmissibleB Ω ψb := fun n ↦ (hψn n).1.1
    have hbd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ π * M := fun n ↦ by
      have := (hψn n).1.2; rw [relaxedEnergy_def] at this
      calc ((td2Measure Ω (ψn n)).variation Set.univ).toReal
          = π * ((1 / π) * ((td2Measure Ω (ψn n)).variation Set.univ).toReal) := by
            field_simp [Real.pi_pos.ne']
        _ ≤ π * M := mul_le_mul_of_nonneg_left this Real.pi_pos.le
    obtain ⟨_, ⟨ψ, φ, hφ_mono, hψ_B, hψ_P0, hφ_tend, _⟩, _⟩ :=
      proposition_5_2_compactness hne hΩ hconn hψb ψn hB hbd
    have hnorm_eq : ∀ k, normalizeStream Ω (ψn (φ k)) = ψn (φ k) := fun k ↦ by
      rw [normalizeStream_def, (hψn (φ k)).2, sub_zero]
    have hφ_tend' : Tendsto (ψn ∘ φ) atTop (𝓝 ψ) := hφ_tend.congr fun k ↦ hnorm_eq k
    obtain ⟨_, _, hlsc⟩ := lemma_5_1_relaxed_dense_closedness (M := M) (ψn ∘ φ)
      (fun k ↦ hB (φ k)) hφ_tend' (fun k ↦ (hψn (φ k)).1.2)
    have hJ_le : relaxedEnergy Ω ψ ≤ M :=
      hlsc.trans (liminf_le_of_forall_le
        (fun k ↦ relaxedEnergy_nonneg Ω (ψn (φ k)))
        (fun k ↦ (hψn (φ k)).1.2))
    exact ⟨ψ, ⟨⟨hψ_B, hJ_le⟩, hψ_P0⟩, φ, hφ_mono, hφ_tend'⟩
  · intro hnd; ext ψ; simp [BM_hat, kernelProj_eq_zero_of_not_disk hnd]
  · rintro ⟨x₀, R, hR, hΩ_eq⟩ ⟨ψ, hψ_B, hψ_J⟩ hbdd
    obtain ⟨q₀, hq₀_ae, hspan⟩ := (proposition_4_2_kernel_geometry hne hΩ hconn).2 x₀ R hR hΩ_eq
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
      have hneg : ∀ x ∈ Metric.ball x₀ (R / 2), diskKernelGen x₀ R x ≠ 0 := fun x hx ↦ by
        have hd : ‖x - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hsq : (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 < R ^ 2 := by
          have := (EuclideanSpace.norm_sq_eq (x - x₀)).symm
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at this
          nlinarith [norm_nonneg (x - x₀)]
        dsimp only [diskKernelGen]; linarith
      have hzero_m : volume (Metric.ball x₀ (R / 2)) = 0 := by
        have h := ae_iff.mp (ae_restrict_of_ae_restrict_of_subset
          (Metric.ball_subset_ball (show R / 2 ≤ R by linarith)) hball_ae)
        have hmeas : MeasurableSet {x : R2 | ¬ diskKernelGen x₀ R x = 0} :=
          (isClosed_singleton.preimage (contDiff_diskKernelGen x₀ R).continuous).measurableSet.compl
        rw [Measure.restrict_apply hmeas] at h
        have hsub : Metric.ball x₀ (R / 2) ⊆
            {x : R2 | ¬ diskKernelGen x₀ R x = 0} ∩ Metric.ball x₀ (R / 2) :=
          fun x hx ↦ ⟨hneg x hx, hx⟩
        exact measure_mono_null hsub h
      exact (Metric.measure_ball_pos volume x₀ (by linarith)).ne' hzero_m
    obtain ⟨B, hB⟩ := hbdd.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_gt ((max B 0 + ‖W1p.value ψ‖) / ‖W1p.value q₀‖)
    have hmem : ψ + (n : ℝ) • q₀ ∈ BM := by
      have hnq := (zeroTraceKernel Ω).smul_mem (n : ℝ) hq₀_mem
      obtain ⟨hXT, htr⟩ := mem_admissibleB_iff.mp hψ_B
      refine ⟨mem_admissibleB_iff.mpr ⟨mem_XT_add_kernel hXT hnq, by
        have : ψ + (n : ℝ) • q₀ - ψb = (ψ - ψb) + (n : ℝ) • q₀ := by abel
        rw [this]; exact (w1p0Submodule volume Ω 1).add_mem htr (mem_zeroTraceKernel_iff.mp hnq).1⟩,
        by rwa [relaxedEnergy_add_kernel hXT hnq]⟩
    have hle : ‖W1p.value (ψ + (n : ℝ) • q₀)‖ ≤ B := by
      have hx_img : W1p.value (ψ + (n : ℝ) • q₀) ∈ W1p.value '' BM :=
        ⟨ψ + (n : ℝ) • q₀, hmem, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hB hx_img
    have hlow : (n : ℝ) * ‖W1p.value q₀‖ - ‖W1p.value ψ‖ ≤ ‖W1p.value (ψ + (n : ℝ) • q₀)‖ := by
      rw [W1p.value_add, W1p.value_smul]
      have h1 := norm_sub_norm_le ((n : ℝ) • W1p.value q₀) (-W1p.value ψ)
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
        add_comm] at h1
      exact h1
    have hgt : max B 0 + ‖W1p.value ψ‖ < (n : ℝ) * ‖W1p.value q₀‖ :=
      (div_lt_iff₀ hq₀_pos).mp hn
    linarith [le_max_left B 0]

/-- **Theorem 5.4 (`thm:relaxed_dense_existence`)**: under Assumptions 2 and 3, the relaxed
collision energy `𝒥` attains its minimum on `ℬ(ψ_b)`. -/
theorem theorem_5_4_existence {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2))
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb) :
    ∃ ψ_star ∈ AdmissibleB Ω ψb,
      ∀ ψ ∈ AdmissibleB Ω ψb, relaxedEnergy Ω ψ_star ≤ relaxedEnergy Ω ψ := by
  let S : Set ℝ := relaxedEnergy Ω '' AdmissibleB Ω ψb
  have hS_ne : S.Nonempty := ⟨relaxedEnergy Ω ψb, ψb, hψb.mem_admissibleB, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨ψ, _, rfl⟩; exact relaxedEnergy_nonneg Ω ψ⟩
  let m : ℝ := sInf S
  have hex : ∀ n : ℕ, ∃ ψ ∈ AdmissibleB Ω ψb, relaxedEnergy Ω ψ < m + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne
      (show m < m + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact ⟨ψ, hψ, hlt⟩
  choose ψn hψn_B hψn_lt using hex
  have hbd : ∀ n, ((td2Measure Ω (ψn n)).variation Set.univ).toReal ≤ π * (m + 1) := fun n ↦ by
    have h1 : relaxedEnergy Ω (ψn n) ≤ m + 1 :=
      (hψn_lt n).le.trans (by
        have : 1 / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        linarith)
    rw [relaxedEnergy_def] at h1
    calc ((td2Measure Ω (ψn n)).variation Set.univ).toReal
        = π * ((1 / π) * ((td2Measure Ω (ψn n)).variation Set.univ).toReal) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ π * (m + 1) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  obtain ⟨hinv, ⟨ψ_star, φ, hφ_mono, hψ_B, _, hφ_tend, _⟩, _⟩ :=
    proposition_5_2_compactness hne hΩ hconn hψb ψn hψn_B hbd
  obtain ⟨_, _, hlsc⟩ := lemma_5_1_relaxed_dense_closedness (M := m + 1)
    (fun k ↦ normalizeStream Ω (ψn (φ k))) (fun k ↦ (hinv (φ k)).1) hφ_tend
    (fun k ↦ by
      rw [(hinv (φ k)).2.2]
      exact (hψn_lt (φ k)).le.trans (by
        have : 1 / ((φ k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]) (by positivity)
        linarith))
  have hJ_le_m : relaxedEnergy Ω ψ_star ≤ m := by
    have hlim_u : Tendsto (fun k : ℕ ↦ m + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 m) := by
      simpa [add_zero] using (tendsto_const_nhds (x := m)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    exact hlsc.trans (liminf_le_of_tendsto_ge hlim_u
      (fun k ↦ by rw [(hinv (φ k)).2.2]; exact (hψn_lt (φ k)).le)
      (fun k ↦ relaxedEnergy_nonneg Ω _))
  exact ⟨ψ_star, hψ_B, fun ψ hψ ↦ hJ_le_m.trans (csInf_le hS_bdd ⟨ψ, hψ, rfl⟩)⟩

end Papers.arxiv_2611_07837
