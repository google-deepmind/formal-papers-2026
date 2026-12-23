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

public import Papers.arxiv_2611_07837.BDCompactnessMain

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Finite Star-Shaped Cover and `BD(Ω) ↪↪ L¹(Ω; ℝ²)` Compact Embedding

Covers any bounded Lipschitz domain `Ω ⊂ ℝ²` by finitely many strictly star-shaped open subsets
and combines `bd_totallyBounded_of_starShaped` with a disjoint measurable partition to prove the
Temam–Strang / Anzellotti–Giaquinta compact embedding `BD(Ω) ↪↪ L¹(Ω; ℝ²)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix
  Matrix.Norms.Frobenius NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 4. Restricting `HasSymmDeriv` to Open Subsets -/

private lemma measurableEmbedding_inclusion_opens {Uo Ω : Opens R2} (hU : Uo ≤ Ω) :
    MeasurableEmbedding (Set.inclusion hU) where
  injective := Set.inclusion_injective hU
  measurable := measurable_inclusion hU
  measurableSet_image' s hs := by
    have hs' : MeasurableSet ((Subtype.val : Uo → R2) '' s) :=
      (MeasurableEmbedding.subtype_coe Uo.isOpen.measurableSet).measurableSet_image.mpr hs
    exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurableSet_image.mp (by
      rwa [Set.image_image])

open scoped Classical in
private def comapInclusion {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Uo Ω : Opens R2} (hU : Uo ≤ Ω) (μ : VectorMeasure Ω E) : VectorMeasure Uo E where
  measureOf' s := if MeasurableSet s then μ (Set.inclusion hU '' s) else 0
  empty' := by simp
  not_measurable' s hs := by simp [hs]
  m_iUnion' f hf hd := by
    have hincl := measurableEmbedding_inclusion_opens hU
    simp only [MeasurableSet.iUnion hf, ↓reduceIte]
    have h1 : ∀ n, (if MeasurableSet (f n) then μ (Set.inclusion hU '' f n) else 0) =
        μ (Set.inclusion hU '' f n) := fun n ↦ by
      split_ifs with h
      · rfl
      · exact absurd (hf n) h
    simp_rw [h1]
    rw [Set.image_iUnion]
    exact μ.m_iUnion (fun n ↦ hincl.measurableSet_image.mpr (hf n))
      (fun i j hij ↦ Set.disjoint_image_of_injective hincl.injective (hd hij))

private lemma comapInclusion_apply {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Uo Ω : Opens R2} (hU : Uo ≤ Ω) (μ : VectorMeasure Ω E) {s : Set Uo} (hs : MeasurableSet s) :
    comapInclusion hU μ s = μ (Set.inclusion hU '' s) := by
  classical
  change (if MeasurableSet s then μ (Set.inclusion hU '' s) else 0) = _
  simp [hs]

private lemma variation_comapInclusion_le {Uo Ω : Opens R2} (hU : Uo ≤ Ω)
    (μ : VectorMeasure Ω (Matrix (Fin 2) (Fin 2) ℝ)) :
    (comapInclusion hU μ).variation Set.univ ≤ μ.variation Set.univ := by
  have hincl := measurableEmbedding_inclusion_opens hU
  have h1 : (comapInclusion hU μ).variation Set.univ ≤
      (μ.variation.comap (Set.inclusion hU)) Set.univ :=
    VectorMeasure.variation_apply_le_of_forall_eNorm_le MeasurableSet.univ fun E hE _ ↦ by
      rw [comapInclusion_apply hU μ hE,
        Measure.comap_apply _ hincl.injective (fun t ht ↦ hincl.measurableSet_image.mpr ht) _ hE]
      exact VectorMeasure.eNorm_measure_le_variation μ (Set.inclusion hU '' E)
  refine h1.trans ?_
  rw [Measure.comap_apply _ hincl.injective (fun t ht ↦ hincl.measurableSet_image.mpr ht) _
    MeasurableSet.univ]
  exact measure_mono (Set.subset_univ _)

private lemma hasSymmDeriv_comapInclusion {Uo Ω : Opens R2} (hU : Uo ≤ Ω)
    {w : R2 → R2} {Ew : VectorMeasure Ω (Matrix (Fin 2) (Fin 2) ℝ)}
    (hw : HasSymmDeriv Ω w Ew) :
    HasSymmDeriv Uo w (comapInclusion hU Ew) := by
  have hincl := measurableEmbedding_inclusion_opens hU
  have ⟨hw1, hw2, hw3⟩ := hasSymmDeriv_iff_testFunction.mp hw
  refine hasSymmDeriv_iff_testFunction.mpr ⟨hw1.mono_set hU, fun s ↦ ?_, fun φ j k ↦ ?_⟩
  · by_cases hs : MeasurableSet s
    · rw [comapInclusion_apply hU Ew hs]; exact hw2 _
    · have h0 : comapInclusion hU Ew s = 0 := by
        classical
        change (if MeasurableSet s then Ew (Set.inclusion hU '' s) else 0) = 0
        simp [hs]
      rw [h0]; exact Matrix.isSymm_zero
  · let φΩ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
    have hlhs : ∫ x in (Uo : Set R2),
          (w x j * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single k 1) +
            w x k * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1)) =
        ∫ x in (Ω : Set R2),
          (w x j * lineDeriv ℝ (φΩ : R2 → ℝ) x (EuclideanSpace.single k 1) +
            w x k * lineDeriv ℝ (φΩ : R2 → ℝ) x (EuclideanSpace.single j 1)) := by
      rw [← integral_indicator Uo.isOpen.measurableSet, ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ (Uo : Set R2)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU hx)]; rfl
      · have hnot : x ∉ tsupport (φ : R2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        have h0k : lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single k 1) = 0 := by
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)]
          simp
        have h0j : lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1) = 0 := by
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)]
          simp
        rw [Set.indicator_of_notMem hx]
        by_cases hxΩ : x ∈ (Ω : Set R2)
        · rw [Set.indicator_of_mem hxΩ]
          change 0 = w x j * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single k 1) +
            w x k * lineDeriv ℝ (φ : R2 → ℝ) x (EuclideanSpace.single j 1)
          rw [h0k, h0j]; ring
        · rw [Set.indicator_of_notMem hxΩ]
    have hrhs : ∫ᵛ y : Uo, φ y ∂[ContinuousLinearMap.mul ℝ ℝ;
          (comapInclusion hU Ew).matrixEntry j k] =
        ∫ᵛ x : Ω, φΩ x ∂[ContinuousLinearMap.mul ℝ ℝ; Ew.matrixEntry j k] := by
      let σ : SignedMeasure Ω := Ew.matrixEntry j k
      let μp : Measure Ω := σ.toJordanDecomposition.posPart
      let μn : Measure Ω := σ.toJordanDecomposition.negPart
      let μpU : Measure Uo := μp.comap (Set.inclusion hU)
      let μnU : Measure Uo := μn.comap (Set.inclusion hU)
      have hfin_p : IsFiniteMeasure μpU := by
        refine ⟨?_⟩
        rw [Measure.comap_apply _ hincl.injective (fun t ht ↦ hincl.measurableSet_image.mpr ht) _
          MeasurableSet.univ]
        exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μp Set.univ)
      have hfin_n : IsFiniteMeasure μnU := by
        refine ⟨?_⟩
        rw [Measure.comap_apply _ hincl.injective (fun t ht ↦ hincl.measurableSet_image.mpr ht) _
          MeasurableSet.univ]
        exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μn Set.univ)
      have hcomp_eq : (comapInclusion hU Ew).matrixEntry j k =
          μpU.toSignedMeasure - μnU.toSignedMeasure := by
        ext s hs
        rw [VectorMeasure.matrixEntry_apply, comapInclusion_apply hU Ew hs,
          ← VectorMeasure.matrixEntry_apply Ew j k,
          show Ew.matrixEntry j k = σ from rfl,
          ← σ.toSignedMeasure_toJordanDecomposition,
          JordanDecomposition.toSignedMeasure, sub_apply, sub_apply,
          Measure.toSignedMeasure_apply_measurable (hincl.measurableSet_image.mpr hs),
          Measure.toSignedMeasure_apply_measurable (hincl.measurableSet_image.mpr hs),
          Measure.toSignedMeasure_apply_measurable hs,
          Measure.toSignedMeasure_apply_measurable hs]
        dsimp only [μpU, μnU]
        simp only [Measure.real,
          Measure.comap_apply _ hincl.injective (fun t ht ↦ hincl.measurableSet_image.mpr ht) _ hs]
        rfl
      have hmap_eq : ∀ (ν : Measure Ω),
          (ν.comap (Set.inclusion hU)).map (Set.inclusion hU) =
            ν.restrict (Set.range (Set.inclusion hU)) := fun ν ↦ by
        ext t ht
        rw [Measure.map_apply hincl.measurable ht, Measure.restrict_apply ht,
          Measure.comap_apply _ hincl.injective (fun s hs ↦ hincl.measurableSet_image.mpr hs) _
            (hincl.measurable ht)]
        congr 1; ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y, rfl⟩
        · rintro ⟨hx, y, rfl⟩; exact ⟨y, hx, rfl⟩
      have hzero : ∀ x : Ω, x ∉ Set.range (Set.inclusion hU) → φΩ x = 0 := fun x hx ↦ by
        apply image_eq_zero_of_notMem_tsupport
        intro hm; exact hx ⟨⟨x.1, φ.tsupport_subset hm⟩, rfl⟩
      have hint_eq : ∀ (ν : Measure Ω),
          ∫ y : Uo, φ y ∂(ν.comap (Set.inclusion hU)) = ∫ x : Ω, φΩ x ∂ν := fun ν ↦ by
        have h1 : ∫ x : Ω, φΩ x ∂((ν.comap (Set.inclusion hU)).map (Set.inclusion hU)) =
            ∫ y : Uo, φΩ (Set.inclusion hU y) ∂(ν.comap (Set.inclusion hU)) :=
          hincl.integral_map (fun x : Ω ↦ φΩ x)
        rw [hmap_eq ν] at h1
        rw [show (fun y : Uo ↦ φΩ (Set.inclusion hU y)) = fun y : Uo ↦ φ y from rfl] at h1
        rw [← h1]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
      have hφ_int_p : Integrable (fun y : Uo ↦ φ y) μpU := by
        obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        exact (integrable_const (max B 0)).mono'
          (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
          (ae_of_all _ fun y ↦ (hB y.1).trans (le_max_left B 0))
      have hφ_int_n : Integrable (fun y : Uo ↦ φ y) μnU := by
        obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        exact (integrable_const (max B 0)).mono'
          (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
          (ae_of_all _ fun y ↦ (hB y.1).trans (le_max_left B 0))
      have hφ_int : σ.Integrable (fun x : Ω ↦ φΩ x) := by
        obtain ⟨B, hB⟩ := φΩ.hasCompactSupport.exists_bound_of_continuous φΩ.continuous
        have : IsFiniteMeasure σ.variation := by
          rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
        exact (integrable_const (max B 0)).mono'
          (φΩ.continuous.comp continuous_subtype_val).aestronglyMeasurable
          (ae_of_all _ fun x ↦ (hB x.1).trans (le_max_left B 0))
      rw [hcomp_eq, VectorMeasure.integral_mul_toSignedMeasure_sub hφ_int_p hφ_int_n,
        show Ew.matrixEntry j k = σ from rfl,
        VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hφ_int,
        hint_eq μp, hint_eq μn]
    rw [hlhs, hrhs, hw3 φΩ j k]

/-! ### 4. Finite Star-Shaped Cover of a Bounded Lipschitz Domain in `ℝ²` -/

/-- Every open ball `Metric.ball c r` (`r > 0`) in `ℝ²` is strictly star-shaped wrt
`closedBall c (r / 2)`. -/
theorem isStarShapedWrtBall_ball (c : R2) {r : ℝ} (hr : 0 < r) :
    IsStarShapedWrtBall (Metric.ball c r) c (r / 2) where
  isOpen := Metric.isOpen_ball
  isBounded := Metric.isBounded_ball
  pos_radius := by linarith
  closedBall_subset := Metric.closedBall_subset_ball (by linarith)
  segment_mem x hx y hy t ht := by
    have h1 : ‖x - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : ‖y - c‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : (1 - t) • y + t • x - c = (1 - t) • (y - c) + t • (x - c) := by module
    rw [heq]
    calc ‖(1 - t) • (y - c) + t • (x - c)‖
        ≤ ‖(1 - t) • (y - c)‖ + ‖t • (x - c)‖ := norm_add_le _ _
      _ = (1 - t) * ‖y - c‖ + t * ‖x - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
      _ < (1 - t) * r + t * r := by
          by_cases ht1 : t = 1
          · subst ht1; simpa using h1
          · have hlt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
            have hlt1 : (1 - t) * ‖y - c‖ < (1 - t) * r :=
              mul_lt_mul_of_pos_left (by linarith) hlt
            have hle2 : t * ‖x - c‖ ≤ t * r := mul_le_mul_of_nonneg_left h1.le ht.1
            linarith
      _ = r := by ring

/-- Every bounded Lipschitz domain `Ω ⊂ ℝ²` can be covered by finitely many open subsets
`U_i ⊆ Ω`, each strictly star-shaped with respect to some closed ball `closedBall x_i ρ_i ⊆ U_i`. -/
theorem exists_finite_starShaped_cover {Ω : Set R2} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ (N : ℕ) (U : Fin N → Set R2) (c : Fin N → R2) (ρ : Fin N → ℝ),
      (∀ i, IsStarShapedWrtBall (U i) (c i) (ρ i)) ∧
      (∀ i, U i ⊆ Ω) ∧
      Ω ⊆ ⋃ i, U i := by
  obtain ⟨hbdd, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨_, hr₀, hM, hopen, hcharts⟩ := hasLipschitzBoundary_iff.mp hL
  let a : ℝ := r₀ / (16 * (M + 1))
  let H : ℝ := r₀ / 2
  let ρb : ℝ := r₀ / (64 * (M + 1))
  have ha_pos : 0 < a := by positivity
  have hρb_pos : 0 < ρb := by positivity
  have hMa_lt : M * a < r₀ / 16 := by
    dsimp only [a]
    calc M * (r₀ / (16 * (M + 1))) < (M + 1) * (r₀ / (16 * (M + 1))) := by gcongr; linarith
      _ = r₀ / 16 := by field_simp
  have hMρ_lt : M * ρb < r₀ / 64 := by
    dsimp only [ρb]
    calc M * (r₀ / (64 * (M + 1))) < (M + 1) * (r₀ / (64 * (M + 1))) := by gcongr; linarith
      _ = r₀ / 64 := by field_simp
  -- For each boundary point `z ∈ frontier Ω`, build a star-shaped cylinder subset `V z ⊆ Ω`
  -- containing `ball z a ∩ Ω`.
  have hbdry_star : ∀ z ∈ frontier Ω, ∃ V : Set R2, ∃ cz : R2,
      IsStarShapedWrtBall V cz ρb ∧ V ⊆ Ω ∧ Metric.ball z a ∩ Ω ⊆ V := by
    intro z hz
    obtain ⟨C, hC_ctr, hC_zero, hC_lip, hC_match⟩ := hcharts z hz
    have hψ_bd : ∀ r : ℝ, |C.profile (EuclideanSpace.single 0 r)| ≤ M * |r| := fun r ↦ by
      have h := hC_lip (EuclideanSpace.single 0 r) 0
      rw [hC_zero, sub_zero, sub_zero] at h
      have hn : ‖(EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp [Real.sqrt_sq_eq_abs]
      rwa [hn] at h
    have hψ_lip : ∀ u v : ℝ,
        |C.profile (EuclideanSpace.single 0 u) - C.profile (EuclideanSpace.single 0 v)| ≤
          M * |u - v| := fun u v ↦ by
      have h := hC_lip (EuclideanSpace.single 0 u) (EuclideanSpace.single 0 v)
      have hn : ‖(EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 1)) -
          EuclideanSpace.single 0 v‖ = |u - v| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp [Real.sqrt_sq_eq_abs]
      rwa [hn] at h
    let W : Set R2 := {y | |y 0| < a ∧ C.profile (EuclideanSpace.single 0 (y 0)) < y 1 ∧ y 1 < H}
    let p₀ : R2 := mkR2 0 (3 * r₀ / 8)
    have hW_cyl : W ⊆ boundaryCylinder 2 r₀ M := by
      intro y ⟨hy0, hy1l, hy1u⟩
      rw [mem_boundaryCylinder]
      constructor
      · have htn : ‖tangentialCoord y‖ = |y 0| := by
          rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
          simp [tangentialCoord_apply, Real.sqrt_sq_eq_abs]
        rw [htn]
        calc |y 0| < a := hy0
          _ < r₀ := by dsimp only [a]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      · rw [verticalCoord_apply_of_pos (by norm_num)]
        change |y 1| < (2 * M + 2) * r₀
        have hlow : -(M * a) < y 1 := by
          have hb := (abs_le.mp (hψ_bd (y 0))).1
          have hm : M * |y 0| ≤ M * a := mul_le_mul_of_nonneg_left hy0.le hM.le
          linarith
        have hMa_nn : 0 ≤ M * a := mul_nonneg hM.le ha_pos.le
        dsimp only [H] at hy1u
        rw [abs_lt]; constructor <;> nlinarith [hMa_lt, hr₀, hM, hMa_nn]
    have hW_star : IsStarShapedWrtBall W p₀ ρb := by
      refine ⟨?_, ?_, hρb_pos, ?_, ?_⟩
      · have hψ_c : Continuous (fun y : R2 ↦ C.profile (EuclideanSpace.single 0 (y 0))) := by
          have hlip : Continuous C.profile :=
            (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun u v ↦ by
              simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
                using hC_lip u v).continuous
          have hcs : Continuous (fun r : ℝ ↦
              (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1))) := by
            have heq : (fun r : ℝ ↦ (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1))) =
                fun r ↦ r • EuclideanSpace.single 0 1 := by ext r i; fin_cases i; simp
            rw [heq]; exact continuous_id.smul continuous_const
          exact hlip.comp (hcs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
        exact (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.abs continuous_const).inter
          ((isOpen_lt hψ_c (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const))
      · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨a + H + M * a,
          fun y ⟨hy0, hy1l, hy1u⟩ ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : |y 1| ≤ H + M * a := by
          have hb := (abs_le.mp (hψ_bd (y 0))).1
          have hm : M * |y 0| ≤ M * a := mul_le_mul_of_nonneg_left hy0.le hM.le
          have hH_nn : 0 ≤ H := by dsimp only [H]; linarith
          have hMa_nn : 0 ≤ M * a := mul_nonneg hM.le ha_pos.le
          rw [abs_le]; constructor <;> linarith
        calc ‖y‖ ≤ |y 0| + |y 1| := r2_norm_le_sum_abs' y
          _ ≤ a + H + M * a := by linarith
      · intro q hq
        have hq0 : |q 0| ≤ ρb := by
          have : ‖q - p₀‖ ≤ ρb := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
          simpa [p₀, mkR2_apply_zero] using (abs_coord_le_norm' (q - p₀) 0).trans this
        have hq1 : |q 1 - 3 * r₀ / 8| ≤ ρb := by
          have : ‖q - p₀‖ ≤ ρb := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
          simpa [p₀, mkR2_apply_one] using (abs_coord_le_norm' (q - p₀) 1).trans this
        have hρ_lt_a : ρb < a := by
          have h4 : a = 4 * ρb := by dsimp only [a, ρb]; field_simp; ring
          linarith
        have hρ_lt_r : ρb < r₀ / 64 := by
          dsimp only [ρb]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hq1_lo : 3 * r₀ / 8 - ρb ≤ q 1 := by linarith [(abs_le.mp hq1).1]
        have hq1_hi : q 1 ≤ 3 * r₀ / 8 + ρb := by linarith [(abs_le.mp hq1).2]
        refine ⟨hq0.trans_lt hρ_lt_a, ?_, by dsimp only [H]; linarith⟩
        have hb := (abs_le.mp (hψ_bd (q 0))).2
        have hm : M * |q 0| ≤ M * a := mul_le_mul_of_nonneg_left (hq0.trans_lt hρ_lt_a).le hM.le
        linarith [hMa_lt]
      · intro y ⟨hy0, hy1l, hy1u⟩ q hq t ht
        have ht1_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hq0 : |q 0| ≤ ρb := by
          have : ‖q - p₀‖ ≤ ρb := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
          simpa [p₀, mkR2_apply_zero] using (abs_coord_le_norm' (q - p₀) 0).trans this
        have hq1 : |q 1 - 3 * r₀ / 8| ≤ ρb := by
          have : ‖q - p₀‖ ≤ ρb := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
          simpa [p₀, mkR2_apply_one] using (abs_coord_le_norm' (q - p₀) 1).trans this
        have hρ_lt_a : ρb < a := by
          have h4 : a = 4 * ρb := by dsimp only [a, ρb]; field_simp; ring
          linarith
        have hρ_lt_r : ρb < r₀ / 64 := by
          dsimp only [ρb]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hq1_lo : 3 * r₀ / 8 - ρb ≤ q 1 := by linarith [(abs_le.mp hq1).1]
        have hq1_hi : q 1 ≤ 3 * r₀ / 8 + ρb := by linarith [(abs_le.mp hq1).2]
        have hz0 : |((1 - t) • q + t • y) 0| < a := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc |(1 - t) * q 0 + t * y 0| ≤ (1 - t) * |q 0| + t * |y 0| := by
                have := abs_add_le ((1 - t) * q 0) (t * y 0)
                rwa [abs_mul, abs_mul, abs_of_nonneg ht1_nn, abs_of_nonneg ht.1] at this
            _ < (1 - t) * a + t * a := by
                by_cases ht1 : t = 1
                · subst ht1; simpa using hy0
                · have hlt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
                  have hlt1 := mul_lt_mul_of_pos_left (hq0.trans_lt hρ_lt_a) hlt
                  have hle2 := mul_le_mul_of_nonneg_left hy0.le ht.1
                  linarith
            _ = a := by ring
        have hz1u : ((1 - t) • q + t • y) 1 < H := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hq1u : q 1 < H := by dsimp only [H]; linarith
          by_cases ht1 : t = 1
          · subst ht1; simpa using hy1u
          · have hlt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
            have hlt1 := mul_lt_mul_of_pos_left hq1u hlt
            have hle2 := mul_le_mul_of_nonneg_left hy1u.le ht.1
            linarith
        have hz1l : C.profile (EuclideanSpace.single 0 (((1 - t) • q + t • y) 0)) <
            ((1 - t) • q + t • y) 1 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          by_cases hcase : r₀ / 4 ≤ y 1
          · have hlow : r₀ / 4 ≤ (1 - t) * q 1 + t * y 1 := by
              have h1 := mul_le_mul_of_nonneg_left (show r₀ / 4 ≤ q 1 by linarith) ht1_nn
              have h2 := mul_le_mul_of_nonneg_left hcase ht.1
              linarith
            have hup : C.profile (EuclideanSpace.single 0 ((1 - t) * q 0 + t * y 0)) ≤ r₀ / 16 := by
              have h0 : |((1 - t) • q + t • y) 0| < a := hz0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
              linarith [(abs_le.mp (hψ_bd ((1 - t) * q 0 + t * y 0))).2,
                mul_le_mul_of_nonneg_left h0.le hM.le, hMa_lt]
            linarith
          · push Not at hcase
            have hdiff_q : M * |q 0 - y 0| < q 1 - y 1 := by
              have h1 : |q 0 - y 0| ≤ ρb + a := by
                linarith [abs_sub (q 0) (y 0), hq0, hy0.le]
              have h2 : M * |q 0 - y 0| ≤ M * ρb + M * a := by
                have := mul_le_mul_of_nonneg_left h1 hM.le; linarith
              linarith [hMρ_lt, hMa_lt, hρ_lt_r]
            have hlip_s : C.profile (EuclideanSpace.single 0 ((1 - t) * q 0 + t * y 0)) -
                C.profile (EuclideanSpace.single 0 (y 0)) ≤ (1 - t) * (M * |q 0 - y 0|) := by
              have h := hψ_lip ((1 - t) * q 0 + t * y 0) (y 0)
              have hs : ((1 - t) * q 0 + t * y 0) - y 0 = (1 - t) * (q 0 - y 0) := by ring
              rw [hs, abs_mul, abs_of_nonneg ht1_nn] at h
              linarith [(abs_le.mp h).2]
            by_cases ht1 : t = 1
            · subst ht1; simpa using hy1l
            · have hlt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
              have hlt1 := mul_lt_mul_of_pos_left hdiff_q hlt
              linarith
        exact ⟨hz0, hz1l, hz1u⟩
    let V : Set R2 := C.fromCoord '' W
    let cz : R2 := C.fromCoord p₀
    have hV_star : IsStarShapedWrtBall V cz ρb := by
      let e := C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)
      have hrew : C.fromCoord = (e : R2 → R2) := funext fun y ↦ C.fromCoord_apply y
      refine ⟨?_, ?_, hρb_pos, ?_, ?_⟩
      · change IsOpen (C.fromCoord '' W)
        rw [hrew]; exact e.isOpen_image.mpr hW_star.isOpen
      · obtain ⟨R, hR⟩ := hW_star.isBounded.subset_closedBall p₀
        refine (Metric.isBounded_iff_subset_closedBall cz).mpr ⟨R, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hd : dist (C.fromCoord y) cz = dist y p₀ := by
          simp only [cz, dist_eq_norm, BoundaryGraphChart.fromCoord_apply]
          rw [show (C.center + C.rotation.symm y) - (C.center + C.rotation.symm p₀) =
            C.rotation.symm (y - p₀) from by rw [map_sub]; abel]
          exact C.rotation.symm.norm_map _
        simpa [Metric.mem_closedBall, hd] using hR hy
      · intro x hx
        refine ⟨C.toCoord x, hW_star.closedBall_subset ?_, C.fromCoord_toCoord x⟩
        have h : ‖C.toCoord x - p₀‖ = ‖x - cz‖ := by
          simp only [cz, BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.fromCoord_apply]
          rw [show C.rotation (x - C.center) - p₀ = C.rotation (x - (C.center + C.rotation.symm p₀))
            from by simp only [map_sub, map_add, C.rotation.apply_symm_apply]; abel]
          exact C.rotation.norm_map _
        simpa [Metric.mem_closedBall, dist_eq_norm, h] using hx
      · rintro _ ⟨y, hy, rfl⟩ q hq t ht
        have hq' : C.toCoord q ∈ Metric.closedBall p₀ ρb := by
          have : ‖C.toCoord q - p₀‖ = ‖q - cz‖ := by
            simp only [cz, BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.fromCoord_apply]
            rw [show C.rotation (q - C.center) - p₀ =
              C.rotation (q - (C.center + C.rotation.symm p₀))
              from by simp only [map_sub, map_add, C.rotation.apply_symm_apply]; abel]
            exact C.rotation.norm_map _
          simpa [Metric.mem_closedBall, dist_eq_norm, this] using hq
        refine ⟨(1 - t) • C.toCoord q + t • y, hW_star.segment_mem y hy (C.toCoord q) hq' t ht, ?_⟩
        rw [BoundaryGraphChart.fromCoord_apply, map_add, map_smul, map_smul]
        have hqc : C.rotation.symm (C.toCoord q) = q - C.center := by
          simp [BoundaryGraphChart.toCoord_apply]
        rw [hqc, BoundaryGraphChart.fromCoord_apply]
        module
    have hV_sub : V ⊆ Ω := by
      rintro _ ⟨y, hy, rfl⟩
      have hcyl := hW_cyl hy
      have h1 := (BoundaryGraphChart.matchesCylinder_iff.mp hC_match).1
      have hmem : y ∈ C.toCoord '' Ω ∩ boundaryCylinder 2 r₀ M := by
        rw [h1]; exact ⟨hcyl, by
          rw [verticalCoord_apply_of_pos (by norm_num)]
          have : tangentialCoord y = EuclideanSpace.single 0 (y 0) := by
            ext i; fin_cases i; simp [tangentialCoord_apply]
          rw [this]; exact hy.2.1⟩
      exact (C.mem_image_toCoord.mp hmem.1)
    have hV_cov : Metric.ball z a ∩ Ω ⊆ V := by
      intro x ⟨hx_ball, hx_Ω⟩
      refine ⟨C.toCoord x, ?_, C.fromCoord_toCoord x⟩
      have hnorm : ‖C.toCoord x‖ < a := by
        have : ‖C.toCoord x‖ = dist x z := by
          rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, hC_ctr, dist_eq_norm]
        simpa [Metric.mem_ball, this] using hx_ball
      have hcyl : C.toCoord x ∈ boundaryCylinder 2 r₀ M := by
        rw [mem_boundaryCylinder]; constructor
        · have := (norm_tangentialCoord_le (C.toCoord x)).trans_lt hnorm
          calc ‖tangentialCoord (C.toCoord x)‖ < a := this
            _ < r₀ := by dsimp only [a]; rw [div_lt_iff₀ (by positivity)]; nlinarith
        · rw [verticalCoord_apply_of_pos (by norm_num)]
          change |(C.toCoord x) 1| < (2 * M + 2) * r₀
          calc |(C.toCoord x) 1| ≤ ‖C.toCoord x‖ := abs_coord_le_norm' _ 1
            _ < a := hnorm
            _ < (2 * M + 2) * r₀ := by
                dsimp only [a]; rw [div_lt_iff₀ (by positivity)]
                nlinarith [mul_nonneg hM.le hr₀.le, mul_nonneg (sq_nonneg M) hr₀.le]
      have h1 := (BoundaryGraphChart.matchesCylinder_iff.mp hC_match).1
      have hmem : C.toCoord x ∈ {y | y ∈ boundaryCylinder 2 r₀ M ∧
          C.profile (tangentialCoord y) < verticalCoord y} := by
        rw [← h1]; exact ⟨⟨x, hx_Ω, rfl⟩, hcyl⟩
      have ht : tangentialCoord (C.toCoord x) = EuclideanSpace.single 0 ((C.toCoord x) 0) := by
        ext i; fin_cases i; simp [tangentialCoord_apply]
      refine ⟨(abs_coord_le_norm' _ 0).trans_lt hnorm, ?_, ?_⟩
      · have h2 := hmem.2
        rw [ht, verticalCoord_apply_of_pos (by norm_num)] at h2
        exact h2
      · calc (C.toCoord x) 1 ≤ |(C.toCoord x) 1| := le_abs_self _
          _ ≤ ‖C.toCoord x‖ := abs_coord_le_norm' _ 1
          _ < a := hnorm
          _ < H := by
              dsimp only [a, H]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact ⟨V, C.fromCoord p₀, hV_star, hV_sub, hV_cov⟩
  -- Cover the compact boundary `frontier Ω` by finitely many balls `Metric.ball z (a / 2)`.
  have hfr_cpt : IsCompact (frontier Ω) := hbdd.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨F_b, hF_b_cov⟩ := hfr_cpt.elim_finite_subcover
    (fun z : frontier Ω ↦ Metric.ball z.1 a) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self ha_pos⟩)
  choose Vb cb hVb_star hVb_sub hVb_cov using fun z : frontier Ω ↦ hbdry_star z.1 z.2
  -- Cover the compact interior remainder `closure Ω \ ⋃_{z ∈ F_b} ball z a ⊆ Ω` by finitely many
  -- interior open balls contained in `Ω`.
  let K_int : Set R2 := closure Ω \ ⋃ z ∈ F_b, Metric.ball z.1 a
  have hK_int_sub : K_int ⊆ Ω := by
    intro x ⟨hx_cl, hx_not⟩
    by_contra hx_nΩ
    have hx_fr : x ∈ frontier Ω := ⟨hx_cl, by rwa [hopen.interior_eq]⟩
    exact hx_not (hF_b_cov hx_fr)
  have hK_int_cpt : IsCompact K_int := hbdd.isCompact_closure.diff
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hrad_int : ∀ x : K_int, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ Ω := fun x ↦
    Metric.isOpen_iff.mp hopen x.1 (hK_int_sub x.2)
  choose ri hri_pos hri_sub using hrad_int
  obtain ⟨F_i, hF_i_cov⟩ := hK_int_cpt.elim_finite_subcover
    (fun x : K_int ↦ Metric.ball x.1 (ri x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hri_pos ⟨x, hx⟩)⟩)
  -- Assemble the finite cover using `Fin (F_b.card + F_i.card)`.
  let eb := F_b.equivFin.symm
  let ei := F_i.equivFin.symm
  let U : Fin (F_b.card + F_i.card) → Set R2 := fun k ↦
    Fin.addCases (fun j ↦ Vb (eb j).1) (fun j ↦ Metric.ball (ei j).1.1 (ri (ei j).1)) k
  let c : Fin (F_b.card + F_i.card) → R2 := fun k ↦
    Fin.addCases (fun j ↦ cb (eb j).1) (fun j ↦ (ei j).1.1) k
  let ρ : Fin (F_b.card + F_i.card) → ℝ := fun k ↦
    Fin.addCases (fun _ ↦ ρb) (fun j ↦ ri (ei j).1 / 2) k
  refine ⟨F_b.card + F_i.card, U, c, ρ, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · refine Fin.addCases (motive := fun k ↦ IsStarShapedWrtBall (U k) (c k) (ρ k))
      (fun j ↦ ?_) (fun j ↦ ?_) k
    · simp only [U, c, ρ, Fin.addCases_left]; exact hVb_star (eb j).1
    · simp only [U, c, ρ, Fin.addCases_right]; exact isStarShapedWrtBall_ball _ (hri_pos _)
  · refine Fin.addCases (motive := fun k ↦ U k ⊆ Ω) (fun j ↦ ?_) (fun j ↦ ?_) k
    · simp only [U, Fin.addCases_left]; exact hVb_sub (eb j).1
    · simp only [U, Fin.addCases_right]; exact hri_sub _
  · intro x hx
    by_cases hmem : x ∈ ⋃ z ∈ F_b, Metric.ball z.1 a
    · rw [Set.mem_iUnion₂] at hmem
      obtain ⟨z, hzF, hxz⟩ := hmem
      refine Set.mem_iUnion.mpr ⟨Fin.castAdd F_i.card (F_b.equivFin ⟨z, hzF⟩), ?_⟩
      simp only [U, Fin.addCases_left, eb, Equiv.symm_apply_apply]
      exact hVb_cov z ⟨hxz, hx⟩
    · have hxK : x ∈ K_int := ⟨subset_closure hx, hmem⟩
      have hcov := hF_i_cov hxK
      rw [Set.mem_iUnion₂] at hcov
      obtain ⟨y, hyF, hxy⟩ := hcov
      refine Set.mem_iUnion.mpr ⟨Fin.natAdd F_b.card (F_i.equivFin ⟨y, hyF⟩), ?_⟩
      simp only [U, Fin.addCases_right, ei, Equiv.symm_apply_apply]
      exact hxy
where
  r2_norm_le_sum_abs' (v : R2) : ‖v‖ ≤ |v 0| + |v 1| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]
  abs_coord_le_norm' (v : R2) (j : Fin 2) : |v j| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

/-! ### 5. Compact Embedding `BD(Ω) ↪↪ L¹(Ω; ℝ²)` -/

/-- **Temam–Strang / Anzellotti–Giaquinta compact embedding**: on any bounded Lipschitz domain
`Ω ⊂ ℝ²`, every sequence `(w_n)` uniformly bounded in `BD(Ω)` admits a subsequence converging
strongly in `L¹(Ω; ℝ²)`. -/
theorem bd_compact_embedding_L1 {Ω : Opens R2} (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {M : ℝ} (hM : 0 ≤ M)
    (w : ℕ → R2 → R2) (hw : ∀ n, MemBD Ω (w n))
    (hbd : ∀ n, bdNorm Ω (w n) ≤ M) :
    ∃ (u : Lp R2 1 (volume.restrict (Ω : Set R2))) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k ↦ ∫ x in (Ω : Set R2), ‖w (φ k) x - u x‖) atTop (𝓝 0) := by
  obtain ⟨N, U, c, ρ, hU_star, hU_sub, hU_cov⟩ := exists_finite_starShaped_cover hΩ
  let Uo : Fin N → Opens R2 := fun i ↦ ⟨U i, (hU_star i).isOpen⟩
  -- Restrict `HasSymmDeriv` to each `U_i ⊆ Ω`.
  have hsd_sub : ∀ (i : Fin N) (n : ℕ),
      HasSymmDeriv (Uo i) (w n)
        (comapInclusion (hU_sub i) (symmDeriv Ω (w n))) := fun i n ↦
    hasSymmDeriv_comapInclusion (hU_sub i) (hw n).hasSymmDeriv
  -- Show the sequence `f n := toLp (w n)` is totally bounded in `L¹(Ω; ℝ²)`.
  let f : ℕ → Lp R2 1 (volume.restrict (Ω : Set R2)) := fun n ↦
    ((memLp_one_iff_integrable.mpr (hw n).integrableOn).toLp (w n))
  have htb : TotallyBounded (Set.range f) := by
    rw [Metric.totallyBounded_iff]
    intro η hη
    -- For each patch `i`, construct a finite `(η / (2 * (N + 1)))`-net in `L¹(U_i; ℝ²)`.
    have hnet_i : ∀ i : Fin N, ∃ S : Finset (R2 → R2), ∀ n, ∃ g ∈ S,
        IntegrableOn g (U i) volume ∧ (∫ x in U i, ‖w n x - g x‖) < η / (2 * (N + 1)) := by
      intro i
      refine bd_totallyBounded_of_starShaped (hU_star i) hM w
        (fun n ↦ comapInclusion (hU_sub i) (symmDeriv Ω (w n))) (hsd_sub i) ?_ (by positivity)
      intro n
      have h1 : ∫ x in U i, ‖w n x‖ ≤ ∫ x in (Ω : Set R2), ‖w n x‖ :=
        setIntegral_mono_set (hw n).integrableOn.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
          (ae_of_all _ (hU_sub i))
      have h2 : ((comapInclusion (hU_sub i) (symmDeriv Ω (w n))).variation Set.univ).toReal ≤
          ((symmDeriv Ω (w n)).variation Set.univ).toReal :=
        ENNReal.toReal_mono (by
          have : IsFiniteMeasure (symmDeriv Ω (w n)).variation :=
            VectorMeasure.isFiniteMeasure_variation_matrix _
          exact (measure_lt_top _ _).ne) (variation_comapInclusion_le (Uo := Uo i) (hU_sub i) _)
      have hbd_eq := bdNorm_def (Ω := Ω) (u := w n)
      linarith [hbd n]
    choose S hS using hnet_i
    -- Partition `Ω` into disjoint measurable sets `P i := U i \ ⋃_{j < i} U j`.
    let P : Fin N → Set R2 := fun i ↦ U i \ ⋃ (j : Fin N) (_ : j < i), U j
    have hP_meas : ∀ i, MeasurableSet (P i) := fun i ↦
      (hU_star i).isOpen.measurableSet.diff
        (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hU_star j).isOpen.measurableSet)
    have hP_sub : ∀ i, P i ⊆ U i := fun _ ↦ Set.sdiff_subset
    have hP_disj : Pairwise (Function.onFun Disjoint P) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Set.disjoint_left.mpr fun x hx hy ↦ hy.2 ?_
        exact Set.mem_iUnion₂.mpr ⟨i, hlt, hx.1⟩
      · refine Set.disjoint_left.mpr fun x hx hy ↦ hx.2 ?_
        exact Set.mem_iUnion₂.mpr ⟨j, hgt, hy.1⟩
    have hP_cov : Ω.1 ⊆ ⋃ i, P i := by
      intro x hx
      classical
      have hne : ∃ k : ℕ, ∃ hk : k < N, x ∈ U ⟨k, hk⟩ := by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU_cov hx)
        exact ⟨i.1, i.2, hi⟩
      let k0 : ℕ := Nat.find hne
      obtain ⟨hk0, hx0⟩ := Nat.find_spec hne
      refine Set.mem_iUnion.mpr ⟨⟨k0, hk0⟩, hx0, fun hbad ↦ ?_⟩
      rw [Set.mem_iUnion₂] at hbad
      obtain ⟨j, hlt, hj⟩ := hbad
      exact Nat.find_min hne hlt ⟨j.2, hj⟩
    -- Piece together functions from `∏ i, S i` over the disjoint partition `P i`.
    let glue : (∀ i : Fin N, {g : R2 → R2 // g ∈ S i}) → (R2 → R2) := fun g x ↦
      ∑ i : Fin N, (P i).indicator (g i).1 x
    let T_fin : Set (Lp R2 1 (volume.restrict (Ω : Set R2))) := by
      classical
      exact Set.range fun g : ∀ i : Fin N, {g : R2 → R2 // g ∈ S i} ↦
        if h : IntegrableOn (glue g) (Ω : Set R2) volume then
          (memLp_one_iff_integrable.mpr h).toLp (glue g)
        else 0
    refine ⟨T_fin, Set.finite_range _, ?_⟩
    rintro _ ⟨n, rfl⟩
    choose gn hgn_mem hgn_int hgn_lt using fun i ↦ hS i n
    let g_idx : ∀ i : Fin N, {g : R2 → R2 // g ∈ S i} := fun i ↦ ⟨gn i, hgn_mem i⟩
    have hglue_int : IntegrableOn (glue g_idx) (Ω : Set R2) volume := by
      refine IntegrableOn.mono_set ?_ hP_cov
      have : ∀ (s : Finset (Fin N)),
          IntegrableOn (fun x ↦ ∑ i ∈ s, (P i).indicator (g_idx i).1 x) (⋃ i, P i) volume := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hterm : IntegrableOn ((P a).indicator (g_idx a).1) (⋃ i, P i) volume :=
            (((hgn_int a).mono_set (hP_sub a)).integrable_indicator (hP_meas a)).integrableOn
          have hsum := hterm.add ih
          rw [show (fun x ↦ ∑ i ∈ insert a s, (P i).indicator (g_idx i).1 x) =
            (P a).indicator (g_idx a).1 + fun x ↦ ∑ i ∈ s, (P i).indicator (g_idx i).1 x
            from funext fun x ↦ Finset.sum_insert ha]
          exact hsum
      exact this Finset.univ
    refine Set.mem_iUnion₂.mpr ⟨(memLp_one_iff_integrable.mpr hglue_int).toLp (glue g_idx),
      ⟨g_idx, by classical exact dite_eq_left hglue_int⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, Lp.norm_def]
    have hmeas : AEStronglyMeasurable (fun x ↦ w n x - glue g_idx x)
        (volume.restrict (Ω : Set R2)) :=
      ((hw n).integrableOn.sub hglue_int).aestronglyMeasurable
    have heq : (f n - (memLp_one_iff_integrable.mpr hglue_int).toLp (glue g_idx) :
        Lp R2 1 (volume.restrict (Ω : Set R2))) =ᵐ[volume.restrict (Ω : Set R2)]
        fun x ↦ w n x - glue g_idx x := by
      filter_upwards
        [Lp.coeFn_sub (f n) ((memLp_one_iff_integrable.mpr hglue_int).toLp (glue g_idx)),
        (memLp_one_iff_integrable.mpr (hw n).integrableOn).coeFn_toLp,
        (memLp_one_iff_integrable.mpr hglue_int).coeFn_toLp] with x hs h1 h2
      rw [hs]
      change (f n : R2 → R2) x -
        ((memLp_one_iff_integrable.mpr hglue_int).toLp (glue g_idx) : R2 → R2) x = _
      rw [h1, h2]
    rw [eLpNorm_congr_ae heq, eLpNorm_one_eq_lintegral_eNorm hmeas,
      ← integral_norm_eq_lintegral_eNorm hmeas]
    have hsplit_int : ∫ x in (Ω : Set R2), ‖w n x - glue g_idx x‖ ≤
        ∑ i : Fin N, ∫ x in U i, ‖w n x - gn i x‖ := by
      have hsub_u : (⋃ i : Fin N, P i) ⊆ (Ω : Set R2) :=
        Set.iUnion_subset fun i ↦ (hP_sub i).trans (hU_sub i)
      have heq_u : (Ω : Set R2) = ⋃ i : Fin N, P i := Set.Subset.antisymm hP_cov hsub_u
      calc ∫ x in (Ω : Set R2), ‖w n x - glue g_idx x‖
          = ∫ x in ⋃ i, P i, ‖w n x - glue g_idx x‖ := by rw [heq_u]
        _ = ∑ i : Fin N, ∫ x in P i, ‖w n x - glue g_idx x‖ :=
            integral_iUnion_fintype hP_meas hP_disj
              (fun i ↦ IntegrableOn.mono_set ((hw n).integrableOn.sub hglue_int).norm
                ((hP_sub i).trans (hU_sub i)))
        _ = ∑ i : Fin N, ∫ x in P i, ‖w n x - gn i x‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hP_meas i) fun x hx ↦ ?_
            congr 1; congr 1
            simp only [glue]
            rw [Finset.sum_eq_single i]
            · simp [Set.indicator_of_mem hx, g_idx]
            · intro j _ hji
              exact Set.indicator_of_notMem (Set.disjoint_left.mp (hP_disj hji.symm) hx) _
            · simp
        _ ≤ ∑ i : Fin N, ∫ x in U i, ‖w n x - gn i x‖ :=
            Finset.sum_le_sum fun i _ ↦
              setIntegral_mono_set ((hw n).integrableOn.mono_set (hU_sub i) |>.sub (hgn_int i)).norm
                (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ (hP_sub i))
    calc ∫ x in (Ω : Set R2), ‖w n x - glue g_idx x‖
        ≤ ∑ i : Fin N, ∫ x in U i, ‖w n x - gn i x‖ := hsplit_int
      _ ≤ ∑ _i : Fin N, η / (2 * (N + 1)) := Finset.sum_le_sum fun i _ ↦ (hgn_lt i).le
      _ = N * (η / (2 * (N + 1))) := by simp
      _ < η := by
          have : (N : ℝ) < N + 1 := by linarith
          calc (N : ℝ) * (η / (2 * (N + 1))) < (N + 1) * (η / (2 * (N + 1))) := by gcongr
            _ = η / 2 := by field_simp
            _ < η := by linarith
  -- Extract a strongly convergent subsequence from compactness of `closure (Set.range f)`.
  have hcomp : IsCompact (closure (Set.range f)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨u, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  refine ⟨u, φ, hφ_mono, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hφ_tend
  refine hφ_tend.congr fun k ↦ ?_
  have heq : ((f ∘ φ) k - u : Lp R2 1 (volume.restrict (Ω : Set R2))) =ᵐ[
      volume.restrict (Ω : Set R2)] fun x ↦ w (φ k) x - u x := by
    filter_upwards [Lp.coeFn_sub (f (φ k)) u,
      (memLp_one_iff_integrable.mpr (hw (φ k)).integrableOn).coeFn_toLp] with x hs h1
    change (f (φ k) - u : Lp R2 1 (volume.restrict (Ω : Set R2))) x = w (φ k) x - u x
    rw [hs]
    change (f (φ k) : R2 → R2) x - u x = w (φ k) x - u x
    exact congrArg (· - u x) h1
  have hmeas : AEStronglyMeasurable (fun x ↦ w (φ k) x - u x) (volume.restrict (Ω : Set R2)) :=
    (hw (φ k)).integrableOn.aestronglyMeasurable.sub (Lp.aestronglyMeasurable u)
  rw [Lp.norm_def, eLpNorm_congr_ae heq, eLpNorm_one_eq_lintegral_eNorm hmeas,
    ← integral_norm_eq_lintegral_eNorm hmeas]

end Papers.arxiv_2611_07837
