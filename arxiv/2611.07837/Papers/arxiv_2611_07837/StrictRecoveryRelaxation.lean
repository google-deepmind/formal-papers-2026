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

public import Papers.arxiv_2611_07837.StrictRecoveryMoll

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sections 5.3–5.4: Strict `TD²`-Recovery and Relaxation Identity

Formalizes:
* `strict_recovery_of_mem_XT` (remark after Theorem 5.5): boundary-preserving strict
  `TD²`-recovery on any bounded open set `Ω ⊂ ℝ²` for any `ψ ∈ 𝒳_T(Ω)`.
* `theorem_5_5_strict_recovery` (Theorem 5.5, `thm:TD_strict_recovery`): for every `ψ ∈ ℬ(ψ_b)`,
  there is a sequence `ψ_k ∈ 𝒜(ψ_b) ∩ C^∞(Ω)` with `ψ_k - ψ ∈ W^{1,1}_0(Ω)`,
  `ψ_k → ψ` in `W^{1,1}(Ω)`, `TD²ψ_k ⇀* TD²ψ` in `𝓜(Ω; ℝ²)`, `|TD²ψ_k|(Ω) → |TD²ψ|(Ω)`, and
  `𝒥[ψ_k] → 𝒥[ψ]`.
* `relaxedEnergyExt` (`𝒥̄`) and `relaxedEnv` (`J_rel`).
* `theorem_5_6_relaxation_identity` (Theorem 5.6, `thm:relaxed_dense_relaxation_identity`):
  pointwise equality `J_rel[ψ] = 𝒥̄[ψ]` for all `ψ ∈ W^{1,1}(Ω)`, and
  `min_{ℬ} 𝒥 = inf_{𝒜} J`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal Pointwise Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Section 5.3: Strict `TD²`-Recovery (Theorem 5.5) -/

private lemma tsum_half_pow_succ : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
  have hgeom : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hshift : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) 1 := by
    have h := hgeom.mul_left (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h
  have hfun : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) = fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i :=
    funext fun i ↦ pow_succ' _ _
  rw [hfun]
  exact hshift.tsum_eq

private lemma exists_radius_for_term {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    (φ η : 𝓓(Ω, ℝ)) (ψ : W1p volume Ω 1) (N : ℕ)
    (hts : tsupport (φ : R2 → ℝ) ⊆ (exhaustU Ω N : Set R2))
    (hη_one : ∀ x ∈ (exhaustU Ω N : Set R2), η x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (hδ : 0 < δ),
      (∀ x ∈ tsupport (φ : R2 → ℝ), Metric.closedBall x δ ⊆ (exhaustU Ω N : Set R2)) ∧
      ‖testFunctionSMul φ
        (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1 (localMollFn η ψ δ hδ)) - ψ)‖ ≤ ε ∧
      ∫ x in (Ω : Set R2), ‖td2Rem φ
        (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1 (localMollFn η ψ δ hδ)) - ψ) x‖ ≤
        ε ∧
      ∀ x : R2, |((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ : R2 → ℝ)) x - φ x| ≤ ε := by
  have hK_dist : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x ∈ tsupport (φ : R2 → ℝ), Metric.closedBall x δ₁ ⊆ (exhaustU Ω N : Set R2) := by
    by_cases hne : (tsupport (φ : R2 → ℝ)).Nonempty
    · have hc_ne : (exhaustU Ω N : Set R2)ᶜ.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
        have htop := exhaustU_subset_open hbd N
        rw [h, Set.univ_subset_iff] at htop
        obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbd
        have := hR (mkR2 (max R 0 + 1) 0) (by simp [htop])
        have h0 : max R 0 + 1 ≤ ‖mkR2 (max R 0 + 1) 0‖ := by
          calc max R 0 + 1 = |max R 0 + 1| := (abs_of_pos (by positivity)).symm
            _ = ‖mkR2 (max R 0 + 1) 0 0‖ := by simp
            _ ≤ ‖mkR2 (max R 0 + 1) 0‖ := PiLp.norm_apply_le _ 0
        linarith [le_max_left R 0]
      obtain ⟨x₀, hx₀, hmin⟩ := φ.hasCompactSupport.exists_isMinOn hne
        (Metric.continuous_infDist_pt (exhaustU Ω N : Set R2)ᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ (exhaustU Ω N : Set R2)ᶜ :=
        ((exhaustU Ω N).isOpen.isClosed_compl.notMem_iff_infDist_pos hc_ne).mp
          (Set.notMem_compl_iff.mpr (hts hx₀))
      refine ⟨Metric.infDist x₀ (exhaustU Ω N : Set R2)ᶜ / 2, half_pos hpos, fun x hx y hy ↦ ?_⟩
      by_contra hyn
      have hle : Metric.infDist x (exhaustU Ω N : Set R2)ᶜ ≤ dist x y :=
        Metric.infDist_le_dist_of_mem hyn
      have hd : dist x y ≤ Metric.infDist x₀ (exhaustU Ω N : Set R2)ᶜ / 2 := by
        simpa [dist_comm] using Metric.mem_closedBall.mp hy
      have hxmin : Metric.infDist x₀ (exhaustU Ω N : Set R2)ᶜ ≤
          Metric.infDist x (exhaustU Ω N : Set R2)ᶜ := hmin hx
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun x hx ↦ by simp [hne] at hx⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hK_dist
  obtain ⟨δ₂, hδ₂, hw11⟩ := exists_delta_w11_and_rem_le φ η ψ (exhaustU Ω N).isOpen hts hη_one hε
  obtain ⟨δ₃, hδ₃, hsup⟩ := exists_delta_sup_mollify_sub_le φ hε
  let δ : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have hle1 : δ ≤ δ₁ := by
    have : δ < δ₁ := (half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))).trans_le (min_le_left _ _)
    exact this.le
  have hlt2 : δ < δ₂ :=
    (half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hlt3 : δ < δ₃ :=
    (half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, fun x hx ↦ (Metric.closedBall_subset_closedBall hle1).trans (hball₁ x hx),
    (hw11 δ hδ hlt2).1, (hw11 δ hδ hlt2).2, hsup δ hδ hlt3⟩

private lemma summable_w1p_of_norm_le {Ω : Opens R2} {w : ℕ → W1p volume Ω 1} {b : ℕ → ℝ}
    (hb : Summable b) (hle : ∀ i, ‖w i‖ ≤ b i) : Summable w :=
  Summable.of_norm_bounded hb hle

private lemma value_tsum_ae_of_local_fin {Ω : Opens R2} {U : ℕ → Opens R2}
    (hcover : ⋃ N, (U N : Set R2) = (Ω : Set R2))
    {w : ℕ → W1p volume Ω 1} (hw : Summable w)
    {h : ℕ → R2 → ℝ}
    (hh_ae : ∀ i, W1p.value (w i) =ᵐ[volume.restrict (Ω : Set R2)] h i)
    (hfin : ∀ N x, x ∈ (U N : Set R2) → ∀ i ≥ N + 2, h i x = 0) :
    W1p.value (∑' i, w i) =ᵐ[volume.restrict (Ω : Set R2)] fun x ↦ ∑' i, h i x := by
  have hval_sum : W1p.value (∑' i, w i) = ∑' i, W1p.value (w i) := by
    have ht := (W1p.valueL (mu := volume) (Omega := Ω) (p := 1)).hasSum hw.hasSum
    simpa only [W1p.valueL_apply] using ht.tsum_eq.symm
  have hpt : ∀ N, W1p.value (∑' i, w i) =ᵐ[volume.restrict (U N : Set R2)]
      fun x ↦ ∑' i, h i x := fun N ↦ by
    have hsub_meas : (U N : Set R2) ⊆ (Ω : Set R2) := by
      intro x hx; rw [← hcover]; exact Set.mem_iUnion.mpr ⟨N, hx⟩
    have hrest : ∀ i, W1p.value (w i) =ᵐ[volume.restrict (U N : Set R2)] h i := fun i ↦
      ae_restrict_of_ae_restrict_of_subset hsub_meas (hh_ae i)
    have hres_eq : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, W1p.value (w i)) atTop
        (𝓝 (∑' i, W1p.value (w i))) := by
      have ht :=
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 1)).continuous.continuousAt.tendsto.comp
          hw.hasSum.tendsto_sum_nat
      rw [W1p.valueL_apply, hval_sum] at ht
      exact ht.congr fun n ↦ by
        change W1p.valueL (∑ i ∈ Finset.range n, w i) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ W1p.valueL_apply _
    have hL1_eq : (∑' i, W1p.value (w i)) =ᵐ[volume.restrict (U N : Set R2)]
        fun x ↦ ∑ i ∈ Finset.range (N + 2), h i x := by
      have hsub : Tendsto (fun n ↦
          ∫ x in (U N : Set R2), ‖(∑' i, W1p.value (w i)) x -
            (∑ i ∈ Finset.range n, W1p.value (w i)) x‖) atTop (𝓝 0) := by
        have htn : Tendsto (fun n ↦ ‖(∑' i, W1p.value (w i)) -
            ∑ i ∈ Finset.range n, W1p.value (w i)‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hres_eq |>.congr fun n ↦ norm_sub_rev _ _
        refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htn
        rw [L1.norm_eq_integral_norm]
        refine (le_of_eq (integral_congr_ae ?_)).trans (setIntegral_mono_set
          (L1.integrable_coeFn
            ((∑' i, W1p.value (w i)) - ∑ i ∈ Finset.range n, W1p.value (w i))).norm
          (ae_of_all _ fun x ↦ (norm_nonneg _ : (0 : ℝ) ≤
            ‖((∑' i, W1p.value (w i)) - ∑ i ∈ Finset.range n, W1p.value (w i)) x‖))
          (ae_of_all _ fun _ hx ↦ hsub_meas hx))
        have hsub_ae := ae_restrict_of_ae_restrict_of_subset hsub_meas
          (Lp.coeFn_sub (∑' i, W1p.value (w i)) (∑ i ∈ Finset.range n, W1p.value (w i)))
        filter_upwards [hsub_ae] with x hx
        rw [hx]; rfl
      have hconst : ∀ n ≥ N + 2,
          (∑ i ∈ Finset.range n, W1p.value (w i)) =ᵐ[volume.restrict (U N : Set R2)]
            fun x ↦ ∑ i ∈ Finset.range (N + 2), h i x := fun n hn ↦ by
        have hfin_ae : ∀ᵐ x ∂volume.restrict (U N : Set R2),
            ∀ i ∈ Finset.range n, W1p.value (w i) x = h i x :=
          (ae_all_iff.mpr hrest).mono fun x hx i _ ↦ hx i
        have hsum_ae : ∀ m,
            (∑ i ∈ Finset.range m, W1p.value (w i)) =ᵐ[volume.restrict (U N : Set R2)]
              fun x ↦ ∑ i ∈ Finset.range m, W1p.value (w i) x := by
          intro m
          induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_meas
              (Lp.coeFn_zero ℝ 1 _)] with x hx
            exact hx
          | succ m ih =>
            have hadd := ae_restrict_of_ae_restrict_of_subset hsub_meas
              (Lp.coeFn_add (∑ i ∈ Finset.range m, W1p.value (w i)) (W1p.value (w m)))
            filter_upwards [ih, hadd] with x h1 h2
            rw [Finset.sum_range_succ, Finset.sum_range_succ, h2, Pi.add_apply, h1]
        filter_upwards [hsum_ae n, hfin_ae, ae_restrict_mem (U N).isOpen.measurableSet] with
          x hs ha hxU
        rw [hs, Finset.sum_congr rfl fun i hi ↦ ha i hi]
        symm
        exact Finset.sum_subset (Finset.range_mono hn) fun i _ hi ↦
          hfin N x hxU i (by simpa [Finset.mem_range, not_lt] using hi)
      have hzero : ∫ x in (U N : Set R2),
          ‖(∑' i, W1p.value (w i)) x - ∑ i ∈ Finset.range (N + 2), h i x‖ = 0 := by
        have hev : ∀ᶠ n in atTop,
            ∫ x in (U N : Set R2),
              ‖(∑' i, W1p.value (w i)) x - (∑ i ∈ Finset.range n, W1p.value (w i)) x‖ =
            ∫ x in (U N : Set R2),
              ‖(∑' i, W1p.value (w i)) x - ∑ i ∈ Finset.range (N + 2), h i x‖ :=
          (eventually_ge_atTop (N + 2)).mono fun n hn ↦
            integral_congr_ae ((hconst n hn).mono fun x hx ↦ by dsimp only; rw [hx])
        exact tendsto_nhds_unique tendsto_const_nhds (hsub.congr' hev)
      have hint_d : Integrable (fun x ↦
          ‖(∑' i, W1p.value (w i)) x - ∑ i ∈ Finset.range (N + 2), h i x‖)
          (volume.restrict (U N : Set R2)) := by
        have h1 : Integrable (fun x ↦ (∑' i, W1p.value (w i)) x)
            (volume.restrict (U N : Set R2)) :=
          (L1.integrable_coeFn (∑' i, W1p.value (w i))).mono_measure
            (Measure.restrict_mono hsub_meas le_rfl)
        have h2 : ∀ m, Integrable (fun x ↦ ∑ i ∈ Finset.range m, h i x)
            (volume.restrict (U N : Set R2)) := by
          intro m
          induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            exact ⟨aestronglyMeasurable_const, by simp [HasFiniteIntegral]⟩
          | succ m ih =>
            have hm : Integrable (h m) (volume.restrict (U N : Set R2)) :=
              ((L1.integrable_coeFn (W1p.value (w m))).mono_measure
                (Measure.restrict_mono hsub_meas le_rfl)).congr (hrest m)
            exact (ih.add hm).congr (ae_of_all _ fun x ↦ by
              simp only [Pi.add_apply, Finset.sum_range_succ])
        exact (h1.sub (h2 (N + 2))).norm
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint_d).mp hzero
      filter_upwards [hae0] with x hx
      exact sub_eq_zero.mp (norm_eq_zero.mp hx)
    rw [hval_sum]
    filter_upwards [hL1_eq, ae_restrict_mem (U N).isOpen.measurableSet] with x hx hxU
    rw [hx]
    symm
    exact tsum_eq_sum fun i hi ↦ hfin N x hxU i (by simpa [Finset.mem_range, not_lt] using hi)
  have hcov_ae : ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      ∀ N : ℕ, x ∈ (U N : Set R2) → W1p.value (∑' i, w i) x = ∑' i, h i x := by
    refine ae_all_iff.mpr fun N ↦ ?_
    have hsub : (U N : Set R2) ⊆ (Ω : Set R2) := by
      intro x hx; rw [← hcover]; exact Set.mem_iUnion.mpr ⟨N, hx⟩
    have hpt' : W1p.value (∑' i, w i) =ᵐ[(volume.restrict (Ω : Set R2)).restrict (U N : Set R2)]
        fun x ↦ ∑' i, h i x := by
      rw [Measure.restrict_restrict (U N).isOpen.measurableSet, Set.inter_eq_left.mpr hsub]
      exact hpt N
    exact (ae_restrict_iff' (U N).isOpen.measurableSet).mp hpt'
  filter_upwards [hcov_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [← hcover] at hxΩ
  obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
  exact hx N hxU

private lemma one_recovery_step {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {ψ : W1p volume Ω 1} {μ : VectorMeasure Ω R2} (hμ : HasDistTD2Measure Ω ψ μ)
    (χ φ : ℕ → 𝓓(Ω, ℝ))
    (hφ_Icc : ∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1)
    (hφ_ts : ∀ i, tsupport (φ i : R2 → ℝ) ⊆ (exhaustU Ω (i + 1) : Set R2))
    (hloc : ∀ N x, x ∈ (exhaustU Ω N : Set R2) →
      (∀ i ≥ N + 2, φ i x = 0) ∧ ∑ i ∈ Finset.range (N + 2), φ i x = 1)
    (hη : ∀ i x, x ∈ (exhaustU Ω (i + 1) : Set R2) → χ (i + 2) x = 1)
    (k : ℕ) :
    ∃ (ψk : W1p volume Ω 1) (g : R2 → ℝ) (hglp : MemLp (td2Classical g) 1
        (volume.restrict (Ω : Set R2))),
      ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set R2) ∧
      W1p.value ψk =ᵐ[volume.restrict (Ω : Set R2)] g ∧
      HasDistTD2L1 Ω ψk (hglp.toLp (td2Classical g)) ∧
      ψk - ψ ∈ w1p0Submodule volume Ω 1 ∧
      ‖ψk - ψ‖ ≤ 1 / ((k : ℝ) + 1) ∧
      ∫ x in (Ω : Set R2), ‖td2Classical g x‖ ≤
        (1 + 1 / ((k : ℝ) + 1)) * (μ.variation Set.univ).toReal + 1 / ((k : ℝ) + 1) := by
  have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set R2)) :=
    ⟨by simpa using hbd.measure_lt_top (μ := volume)⟩
  have hfinμ : IsFiniteMeasure μ.variation := ⟨hμ.1.variation_univ_lt_top⟩
  let ε : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1) / ((k : ℝ) + 1)
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ by dsimp only [ε]; positivity
  have hε_sum : Summable ε := by
    have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
      have h0 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
      exact h0.congr fun i ↦ (pow_succ' (1 / 2 : ℝ) i).symm
    exact hgeom.div_const ((k : ℝ) + 1)
  have hε_tsum : ∑' i : ℕ, ε i = 1 / ((k : ℝ) + 1) := by
    simp only [ε, tsum_div_const, tsum_half_pow_succ]
  have hch : ∀ i : ℕ, ∃ (δ : ℝ) (hδ : 0 < δ),
      (∀ x ∈ tsupport (φ i : R2 → ℝ), Metric.closedBall x δ ⊆ (exhaustU Ω (i + 1) : Set R2)) ∧
      ‖testFunctionSMul (φ i)
        (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1
          (localMollFn (χ (i + 2)) ψ δ hδ)) - ψ)‖ ≤ ε i ∧
      ∫ x in (Ω : Set R2), ‖td2Rem (φ i)
        (W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1
          (localMollFn (χ (i + 2)) ψ δ hδ)) - ψ) x‖ ≤ ε i ∧
      ∀ x : R2, |((stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ i : R2 → ℝ)) x - φ i x| ≤ ε i := fun i ↦
    exists_radius_for_term hbd (φ i) (χ (i + 2)) ψ (i + 1) (hφ_ts i) (hη i) (hε_pos i)
  choose δ hδ hball hw11 hrem hsup using hch
  let f : ℕ → 𝓓((⊤ : Opens R2), ℝ) := fun i ↦ localMollFn (χ (i + 2)) ψ (δ i) (hδ i)
  let v : ℕ → W1p volume Ω 1 := fun i ↦ W1p.restrictL le_top (W1p.ofTestFunctionₗ volume ⊤ 1 (f i))
  let w : ℕ → W1p volume Ω 1 := fun i ↦ testFunctionSMul (φ i) (v i - ψ)
  have hw_sum : Summable w := summable_w1p_of_norm_le hε_sum hw11
  let d : W1p volume Ω 1 := ∑' i, w i
  let ψk : W1p volume Ω 1 := ψ + d
  have hd_mem : d ∈ w1p0Submodule volume Ω 1 := by
    have hcl : IsClosed (w1p0Submodule volume Ω 1 : Set (W1p volume Ω 1)) :=
      (w1p0Submodule volume Ω 1).isClosed
    exact hcl.mem_of_tendsto hw_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n ↦
        (w1p0Submodule volume Ω 1).sum_mem fun i _ ↦ testFunctionSMul_mem_w1p0 (φ i) (v i - ψ))
  have hw_norm_sum : Summable (fun i ↦ ‖w i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hw11 hε_sum
  have hnorm_d : ‖d‖ ≤ 1 / ((k : ℝ) + 1) := by
    have hnd : ‖∑' i, w i‖ ≤ ∑' i, ‖w i‖ :=
      le_of_tendsto_of_tendsto hw_sum.hasSum.tendsto_sum_nat.norm
        hw_norm_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun n ↦ norm_sum_le _ _)
    calc ‖∑' i, w i‖ ≤ ∑' i, ‖w i‖ := hnd
      _ ≤ ∑' i, ε i := hw_norm_sum.tsum_le_tsum hw11 hε_sum
      _ = 1 / ((k : ℝ) + 1) := hε_tsum
  -- Define smooth pointwise representative `g(x) = ∑' i, φ_i(x) * f_i(x)`
  let g : R2 → ℝ := fun x ↦ ∑' i, φ i x * f i x
  have hcover : ⋃ N, (exhaustU Ω N : Set R2) = (Ω : Set R2) := by
    ext x; constructor
    · rintro ⟨_, ⟨N, rfl⟩, hx⟩; exact exhaustU_subset_open hbd N hx
    · intro hx
      obtain ⟨N, hN⟩ := exists_exhaustU_superset_of_isCompact hbd isCompact_singleton
        (Set.singleton_subset_iff.mpr hx)
      exact Set.mem_iUnion.mpr ⟨N, hN rfl⟩
  have hg_loc_eq : ∀ N x, x ∈ (exhaustU Ω N : Set R2) →
      g x = ∑ i ∈ Finset.range (N + 2), φ i x * f i x := fun N x hx ↦
    tsum_eq_sum fun i hi ↦ by
      rw [(hloc N x hx).1 i (by simpa [Finset.mem_range, not_lt] using hi), zero_mul]
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set R2) := fun x hx ↦ by
    rw [← hcover] at hx
    obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hx
    have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∑ i ∈ Finset.range (N + 2), φ i y * f i y) :=
      ContDiff.sum fun i _ ↦ (φ i).contDiff.mul (f i).contDiff
    have hev : g =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ Finset.range (N + 2), φ i y * f i y :=
      Filter.eventually_of_mem ((exhaustU Ω N).isOpen.mem_nhds hxU) (hg_loc_eq N)
    exact (hsum_cd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hψk_ae : W1p.value ψk =ᵐ[volume.restrict (Ω : Set R2)] g := by
    have hd_ae := value_tsum_ae_of_local_fin hcover hw_sum
      (h := fun i x ↦ φ i x * (f i x - W1p.value ψ x))
      (fun i ↦ by
        have hfv : W1p.value (v i) =ᵐ[volume.restrict (Ω : Set R2)] (f i : R2 → ℝ) := by
          have h1 := W1p.value_restrictL_ae (mu := volume) (p := 1) (le_top : Ω ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 1 (f i))
          have h2 : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 1 (f i))
              =ᵐ[volume.restrict (Ω : Set R2)] (f i : R2 → ℝ) := by
            rw [W1p.value_ofTestFunctionₗ]
            exact ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
              (testFunctionLp_apply_ae (mu := volume) 1 (f i))
          exact h1.trans h2
        filter_upwards [value_testFunctionSMul_ae (φ i) (v i - ψ),
          W1p.value_sub_ae (v i) ψ, hfv] with x h1 h2 h3
        change W1p.value (testFunctionSMul (φ i) (v i - ψ)) x =
          φ i x * (f i x - W1p.value ψ x)
        rw [h1, h2]
        change φ i x * (W1p.value (v i) x - W1p.value ψ x) = _
        rw [h3])
      (fun N x hxU i hi ↦ by rw [(hloc N x hxU).1 i hi, zero_mul])
    filter_upwards [W1p.value_add_ae ψ d, hd_ae,
      ae_restrict_mem Ω.isOpen.measurableSet] with x ha hd hxΩ
    change W1p.value (ψ + d) x = g x
    rw [ha]
    change W1p.value ψ x + W1p.value (∑' i, w i) x = g x
    rw [hd]
    rw [← hcover] at hxΩ
    obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
    rw [hg_loc_eq N x hxU, tsum_eq_sum (s := Finset.range (N + 2)) fun i hi ↦ by
      rw [(hloc N x hxU).1 i (by simpa [Finset.mem_range, not_lt] using hi), zero_mul]]
    have h1 := (hloc N x hxU).2
    calc W1p.value ψ x + ∑ i ∈ Finset.range (N + 2), φ i x * (f i x - W1p.value ψ x)
        = W1p.value ψ x + (∑ i ∈ Finset.range (N + 2), φ i x * f i x -
            (∑ i ∈ Finset.range (N + 2), φ i x) * W1p.value ψ x) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i ∈ Finset.range (N + 2), φ i x * f i x := by rw [h1]; ring
  -- Pointwise decomposition `td2Classical g = M + r` on `Ω`
  let M : R2 → R2 := fun x ↦ ∑' i, φ i x • td2Classical (f i : R2 → ℝ) x
  let r : R2 → R2 := fun x ↦ ∑' i, td2Rem (φ i) (v i - ψ) x
  have hrem_zero_out : ∀ N x, x ∈ (exhaustU Ω N : Set R2) → ∀ i ≥ N + 2,
      td2Rem (φ i) (v i - ψ) x = 0 := fun N x hxU i hi ↦ by
    have hnot : x ∉ tsupport (φ i : R2 → ℝ) := fun ht ↦ by
      have : ∀ᶠ y in 𝓝 x, φ i y = 0 :=
        Filter.eventually_of_mem ((exhaustU Ω N).isOpen.mem_nhds hxU)
          fun y hy ↦ (hloc N y hy).1 i hi
      exact (notMem_tsupport_iff_eventuallyEq.mpr this) ht
    have h0 : ∀ j : Fin 2, partialDeriv j (φ i : R2 → ℝ) x = 0 := fun j ↦ by
      have hev : (φ i : R2 → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
      simp [partialDeriv, Filter.EventuallyEq.fderiv_eq hev]
    have h02 : ∀ j l : Fin 2, partialDeriv2 j l (φ i : R2 → ℝ) x = 0 := fun j l ↦ by
      have hev : partialDeriv l (φ i : R2 → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        have h0y : (φ i : R2 → ℝ) =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        simp [partialDeriv, Filter.EventuallyEq.fderiv_eq h0y]
      simp [partialDeriv2, Filter.EventuallyEq.fderiv_eq hev]
    ext j; fin_cases j <;> simp [td2Rem, h0, h02]
  have hg_td2_ae : td2Classical g =ᵐ[volume.restrict (Ω : Set R2)] fun x ↦ M x + r x := by
    have hrem_eq_all : ∀ᵐ x ∂volume.restrict (Ω : Set R2), ∀ i : ℕ,
        td2Rem (φ i) (v i - ψ) x =
          td2RemClassical (φ i : R2 → ℝ) (f i : R2 → ℝ) x - td2Rem (φ i) ψ x :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [td2Rem_sub_ae (φ i) (v i) ψ,
          td2Rem_eq_classical_ae (φ i) (f i)] with x h1 h2
        rw [h1, h2]
    filter_upwards [hrem_eq_all, ae_restrict_mem Ω.isOpen.measurableSet] with x hrx hxΩ
    rw [← hcover] at hxΩ
    obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
    have hev : g =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ Finset.range (N + 2), φ i y * f i y :=
      Filter.eventually_of_mem ((exhaustU Ω N).isOpen.mem_nhds hxU) (hg_loc_eq N)
    have htd_eq : td2Classical g x =
        ∑ i ∈ Finset.range (N + 2), td2Classical (fun y ↦ φ i y * f i y) x := by
      have hpd1 : ∀ l : Fin 2, partialDeriv l g =ᶠ[𝓝 x]
          fun y ↦ ∑ i ∈ Finset.range (N + 2), partialDeriv l (fun z ↦ φ i z * f i z) y :=
        fun l ↦ (eventually_eventually_nhds.mpr hev).mono fun y hy ↦ by
          have hf1 : HasFDerivAt (fun z ↦ ∑ i ∈ Finset.range (N + 2), φ i z * f i z)
              (∑ i ∈ Finset.range (N + 2), fderiv ℝ (fun z ↦ φ i z * f i z) y) y :=
            HasFDerivAt.fun_sum fun i _ ↦
              ((φ i).contDiff.mul (f i).contDiff).differentiable (by simp) y |>.hasFDerivAt
          have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single l 1))
            ((Filter.EventuallyEq.fderiv_eq hy).trans hf1.fderiv)
          simpa [partialDeriv, sum_apply] using this
      have hpd2 : ∀ j l : Fin 2, partialDeriv2 j l g x =
          ∑ i ∈ Finset.range (N + 2), partialDeriv2 j l (fun z ↦ φ i z * f i z) x := fun j l ↦ by
        have hpd_d : ∀ i : ℕ, DifferentiableAt ℝ (partialDeriv l (fun z ↦ φ i z * f i z)) x :=
          fun i ↦ (contDiff_partialDeriv ((φ i).contDiff.mul (f i).contDiff) l).differentiable
            (by simp) x
        have hf2 : HasFDerivAt
            (fun y ↦ ∑ i ∈ Finset.range (N + 2), partialDeriv l (fun z ↦ φ i z * f i z) y)
            (∑ i ∈ Finset.range (N + 2), fderiv ℝ (partialDeriv l (fun z ↦ φ i z * f i z)) x) x :=
          HasFDerivAt.fun_sum fun i _ ↦ (hpd_d i).hasFDerivAt
        have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
          ((Filter.EventuallyEq.fderiv_eq (hpd1 l)).trans hf2.fderiv)
        simpa [partialDeriv2, sum_apply] using this
      ext j
      rw [show (∑ i ∈ Finset.range (N + 2), td2Classical (fun y ↦ φ i y * f i y) x) j =
          ∑ i ∈ Finset.range (N + 2), td2Classical (fun y ↦ φ i y * f i y) x j by simp]
      fin_cases j
      · simp [td2Classical, hpd2 0 1, Finset.mul_sum]
      · simp [td2Classical, hpd2 0 0, hpd2 1 1, Finset.sum_sub_distrib]
    have hM_eq : M x = ∑ i ∈ Finset.range (N + 2), φ i x • td2Classical (f i : R2 → ℝ) x :=
      tsum_eq_sum fun i hi ↦ by
        rw [(hloc N x hxU).1 i (by simpa [Finset.mem_range, not_lt] using hi), zero_smul]
    have hr_eq : r x = ∑ i ∈ Finset.range (N + 2), td2Rem (φ i) (v i - ψ) x :=
      tsum_eq_sum fun i hi ↦
        hrem_zero_out N x hxU i (by simpa [Finset.mem_range, not_lt] using hi)
    rw [htd_eq, hM_eq, hr_eq, ← Finset.sum_add_distrib]
    have hvan : ∑ i ∈ Finset.range (N + 2), td2Rem (φ i) ψ x = 0 :=
      sum_td2Rem_eq_zero_of_eq_one (exhaustU Ω N).isOpen (fun y hy ↦ (hloc N y hy).2) ψ hxU
    have hsum_eq : ∑ i ∈ Finset.range (N + 2),
          (φ i x • td2Classical (f i : R2 → ℝ) x + td2Rem (φ i) (v i - ψ) x) =
        ∑ i ∈ Finset.range (N + 2),
          (φ i x • td2Classical (f i : R2 → ℝ) x +
            td2RemClassical (φ i : R2 → ℝ) (f i : R2 → ℝ) x) -
        ∑ i ∈ Finset.range (N + 2), td2Rem (φ i) ψ x := by
      simp only [hrx, Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel
    rw [hsum_eq, hvan, sub_zero]
    exact Finset.sum_congr rfl fun i _ ↦ td2Classical_mul (φ i).contDiff (f i).contDiff x
  -- Bound `∫_Ω ‖r‖ ≤ 1 / (k + 1)`
  have hr_int : Integrable r (volume.restrict (Ω : Set R2)) ∧
      ∫ x in (Ω : Set R2), ‖r x‖ ≤ 1 / ((k : ℝ) + 1) := by
    have hterm_int : ∀ i, IntegrableOn (td2Rem (φ i) (v i - ψ)) (Ω : Set R2) volume := fun i ↦
      ((exists_td2Rem_bound (φ i)).choose_spec.2 (v i - ψ)).1
    have hsum_lint : ∫⁻ x in (Ω : Set R2), ∑' i, ‖td2Rem (φ i) (v i - ψ) x‖ₑ ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rw [lintegral_tsum fun i ↦ (hterm_int i).aestronglyMeasurable.eNorm]
      calc ∑' i, ∫⁻ x in (Ω : Set R2), ‖td2Rem (φ i) (v i - ψ) x‖ₑ
          ≤ ∑' i, ENNReal.ofReal (ε i) := tsum_le_tsum fun i ↦ by
            rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int i)]
            exact ENNReal.ofReal_le_ofReal (hrem i)
        _ = ENNReal.ofReal (∑' i, ε i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hε_pos i).le) hε_sum).symm
        _ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by rw [hε_tsum]
    have hr_meas : AEStronglyMeasurable r (volume.restrict (Ω : Set R2)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n x ↦ ∑ i ∈ Finset.range n, td2Rem (φ i) (v i - ψ) x)
        (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n)
          fun i _ ↦ (hterm_int i).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      rw [← hcover] at hxΩ
      obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
      refine tendsto_atTop_of_eventually_const (i₀ := N + 2) fun n hn ↦ ?_
      symm
      exact tsum_eq_sum fun i hi ↦
        hrem_zero_out N x hxU i (hn.trans (by simpa [Finset.mem_range, not_lt] using hi))
    have hr_lint : ∫⁻ x in (Ω : Set R2), ‖r x‖ₑ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      refine (lintegral_mono_ae ?_).trans hsum_lint
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      rw [← hcover] at hxΩ
      obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
      have h1 : r x = ∑ i ∈ Finset.range (N + 2), td2Rem (φ i) (v i - ψ) x :=
        tsum_eq_sum fun i hi ↦
          hrem_zero_out N x hxU i (by simpa [Finset.mem_range, not_lt] using hi)
      rw [h1]
      exact (eNorm_sum_le _ _).trans (sum_le_tsum (Finset.range (N + 2)))
    have hr_i : Integrable r (volume.restrict (Ω : Set R2)) :=
      ⟨hr_meas, lt_of_le_of_lt hr_lint ENNReal.ofReal_lt_top⟩
    refine ⟨hr_i, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)),
      ofReal_integral_norm_eq_lintegral_eNorm hr_i]
    exact hr_lint
  -- Bound `∫_Ω ‖M‖ ≤ (1 + 1 / (k + 1)) * |μ|(Ω)` via Tonelli
  have hM_int : Integrable M (volume.restrict (Ω : Set R2)) ∧
      ∫ x in (Ω : Set R2), ‖M x‖ ≤ (1 + 1 / ((k : ℝ) + 1)) * (μ.variation Set.univ).toReal := by
    have hM_meas : AEStronglyMeasurable M (volume.restrict (Ω : Set R2)) := by
      have htc : ∀ i, Continuous (fun x ↦ φ i x • td2Classical (f i : R2 → ℝ) x) := fun i ↦ by
        have hpd2c : ∀ j l : Fin 2, Continuous (partialDeriv2 j l (f i : R2 → ℝ)) := fun j l ↦
          (contDiff_partialDeriv2 (f i).contDiff j l).continuous
        have heq : td2Classical (f i : R2 → ℝ) = fun x ↦
            (2 * partialDeriv2 0 1 (f i : R2 → ℝ) x) • EuclideanSpace.single 0 (1 : ℝ) +
            (partialDeriv2 0 0 (f i : R2 → ℝ) x - partialDeriv2 1 1 (f i : R2 → ℝ) x) •
              EuclideanSpace.single 1 (1 : ℝ) := by
          funext x; ext j; fin_cases j <;> simp [td2Classical]
        exact (φ i).continuous.smul (by
          rw [heq]
          exact (((hpd2c 0 1).const_mul 2).smul continuous_const).add
            (((hpd2c 0 0).sub (hpd2c 1 1)).smul continuous_const))
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n x ↦ ∑ i ∈ Finset.range n, φ i x • td2Classical (f i : R2 → ℝ) x)
        (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n)
          fun i _ ↦ (htc i).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      rw [← hcover] at hxΩ
      obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
      refine tendsto_atTop_of_eventually_const (i₀ := N + 2) fun n hn ↦ ?_
      symm
      exact tsum_eq_sum fun i hi ↦ by
        rw [(hloc N x hxU).1 i (hn.trans (by simpa [Finset.mem_range, not_lt] using hi)),
          zero_smul]
    let mollφ : ℕ → Ω → ℝ := fun i y ↦
      ((stdBump (δ i) (hδ i)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (φ i : R2 → ℝ)) y.1
    have hmollφ_nn : ∀ i (y : Ω), 0 ≤ mollφ i y := fun i y ↦
      integral_nonneg fun t ↦ mul_nonneg ((stdBump (δ i) (hδ i)).nonneg_normed t)
        (hφ_Icc i (y.1 - t)).1
    have hmollφ_le : ∀ i (y : Ω), mollφ i y ≤ φ i y.1 + ε i := fun i y ↦ by
      have := (abs_le.mp (hsup i y.1)).2
      linarith
    have hmollφ_sum_le : ∀ y : Ω, ∑' i, ENNReal.ofReal (mollφ i y) ≤
        ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := fun y ↦ by
      have hsumm : Summable (fun i ↦ φ i y.1 + ε i) := by
        have hφ_s : Summable (fun i ↦ φ i y.1) := by
          have hyΩ : y.1 ∈ (Ω : Set R2) := y.2
          rw [← hcover] at hyΩ
          obtain ⟨N, hyU⟩ := Set.mem_iUnion.mp hyΩ
          exact summable_of_ne_finset_zero (s := Finset.range (N + 2)) fun i hi ↦
            (hloc N y.1 hyU).1 i (by simpa [Finset.mem_range, not_lt] using hi)
        exact hφ_s.add hε_sum
      have hφ_tsum : ∑' i, φ i y.1 = 1 := by
        have hyΩ : y.1 ∈ (Ω : Set R2) := y.2
        rw [← hcover] at hyΩ
        obtain ⟨N, hyU⟩ := Set.mem_iUnion.mp hyΩ
        rw [tsum_eq_sum (s := Finset.range (N + 2)) fun i hi ↦
          (hloc N y.1 hyU).1 i (by simpa only [Finset.mem_range, not_lt] using hi)]
        exact (hloc N y.1 hyU).2
      have hm_s : Summable (fun i ↦ mollφ i y) :=
        Summable.of_nonneg_of_le (fun i ↦ hmollφ_nn i y) (fun i ↦ hmollφ_le i y) hsumm
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hmollφ_nn i y) hm_s]
      refine ENNReal.ofReal_le_ofReal ?_
      have hφ_s : Summable (fun i ↦ φ i y.1) := by
        have hyΩ : y.1 ∈ (Ω : Set R2) := y.2
        rw [← hcover] at hyΩ
        obtain ⟨N, hyU⟩ := Set.mem_iUnion.mp hyΩ
        exact summable_of_ne_finset_zero (s := Finset.range (N + 2)) fun i hi ↦
          (hloc N y.1 hyU).1 i (by simpa [Finset.mem_range, not_lt] using hi)
      calc ∑' i, mollφ i y ≤ ∑' i, (φ i y.1 + ε i) :=
            hm_s.tsum_le_tsum (fun i ↦ hmollφ_le i y) hsumm
        _ = (∑' i, φ i y.1) + ∑' i, ε i := hφ_s.tsum_add hε_sum
        _ = 1 + 1 / ((k : ℝ) + 1) := by rw [hφ_tsum, hε_tsum]
    have hM_lint : ∫⁻ x in (Ω : Set R2), ‖M x‖ₑ ≤
        ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 1)) * (μ.variation Set.univ).toReal) := by
      have h1 : ∫⁻ x in (Ω : Set R2), ‖M x‖ₑ ≤
          ∑' i, ∫⁻ x in (Ω : Set R2),
            ENNReal.ofReal (φ i x * ‖td2Classical (f i : R2 → ℝ) x‖) := by
        have hmeas_t : ∀ i, AEMeasurable
            (fun x ↦ ENNReal.ofReal (φ i x * ‖td2Classical (f i : R2 → ℝ) x‖))
            (volume.restrict (Ω : Set R2)) := fun i ↦ by
          have hpd2c : ∀ j l : Fin 2, Continuous (partialDeriv2 j l (f i : R2 → ℝ)) := fun j l ↦
            (contDiff_partialDeriv2 (f i).contDiff j l).continuous
          have heq : td2Classical (f i : R2 → ℝ) = fun x ↦
              (2 * partialDeriv2 0 1 (f i : R2 → ℝ) x) • EuclideanSpace.single 0 (1 : ℝ) +
              (partialDeriv2 0 0 (f i : R2 → ℝ) x - partialDeriv2 1 1 (f i : R2 → ℝ) x) •
                EuclideanSpace.single 1 (1 : ℝ) := by
            funext x; ext j; fin_cases j <;> simp [td2Classical]
          have hc : Continuous (fun x ↦ φ i x * ‖td2Classical (f i : R2 → ℝ) x‖) :=
            (φ i).continuous.mul (continuous_norm.comp (by
              rw [heq]
              exact (((hpd2c 0 1).const_mul 2).smul continuous_const).add
                (((hpd2c 0 0).sub (hpd2c 1 1)).smul continuous_const)))
          exact hc.measurable.ennreal_ofReal.aemeasurable
        rw [← lintegral_tsum hmeas_t]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
        rw [← hcover] at hxΩ
        obtain ⟨N, hxU⟩ := Set.mem_iUnion.mp hxΩ
        have hMeq : M x = ∑ i ∈ Finset.range (N + 2), φ i x • td2Classical (f i : R2 → ℝ) x :=
          tsum_eq_sum fun i hi ↦ by
            rw [(hloc N x hxU).1 i (by simpa [Finset.mem_range, not_lt] using hi), zero_smul]
        rw [hMeq]
        refine (eNorm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range (N + 2), ‖φ i x • td2Classical (f i : R2 → ℝ) x‖ₑ
            = ∑ i ∈ Finset.range (N + 2),
                ENNReal.ofReal (φ i x * ‖td2Classical (f i : R2 → ℝ) x‖) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (hφ_Icc i x).1]
          _ ≤ ∑' i, ENNReal.ofReal (φ i x * ‖td2Classical (f i : R2 → ℝ) x‖) :=
              sum_le_tsum (Finset.range (N + 2))
      have h2 : ∑' i, ∫⁻ x in (Ω : Set R2),
            ENNReal.ofReal (φ i x * ‖td2Classical (f i : R2 → ℝ) x‖) ≤
          ∑' i, ∫⁻ y : Ω, ENNReal.ofReal (mollφ i y) ∂μ.variation :=
        tsum_le_tsum fun i ↦ by
          have hpd2c : ∀ j l : Fin 2, Continuous (partialDeriv2 j l (f i : R2 → ℝ)) := fun j l ↦
            (contDiff_partialDeriv2 (f i).contDiff j l).continuous
          have heq : td2Classical (f i : R2 → ℝ) = fun x ↦
              (2 * partialDeriv2 0 1 (f i : R2 → ℝ) x) • EuclideanSpace.single 0 (1 : ℝ) +
              (partialDeriv2 0 0 (f i : R2 → ℝ) x - partialDeriv2 1 1 (f i : R2 → ℝ) x) •
                EuclideanSpace.single 1 (1 : ℝ) := by
            funext x; ext j; fin_cases j <;> simp [td2Classical]
          have hlint_i : Integrable
              (fun x ↦ φ i x * ‖td2Classical (f i : R2 → ℝ) x‖)
              (volume.restrict (Ω : Set R2)) := by
            have htd2c : Continuous (td2Classical (f i : R2 → ℝ)) := by
              rw [heq]
              exact (((hpd2c 0 1).const_mul 2).smul continuous_const).add
                (((hpd2c 0 0).sub (hpd2c 1 1)).smul continuous_const)
            have hcont_i := (φ i).continuous.mul (continuous_norm.comp htd2c)
            exact (hcont_i.integrable_of_hasCompactSupport
              (φ i).hasCompactSupport.mul_right).integrableOn
          have hmoll_int : Integrable (mollφ i) μ.variation := by
            have hmc : Continuous (mollφ i) :=
              ((stdBump (δ i) (hδ i)).hasCompactSupport_normed.contDiff_convolution_left
                (n := (0 : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
                ((stdBump (δ i) (hδ i)).contDiff_normed (n := (0 : ℕ∞)))
                (φ i).continuous.locallyIntegrable).continuous.comp continuous_subtype_val
            obtain ⟨Mφ, _, hMφ, _⟩ := exists_testFunction_bound (φ i)
            exact (integrable_const (Mφ + ε i)).mono' hmc.aestronglyMeasurable
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (hmollφ_nn i y)]
                exact (hmollφ_le i y).trans
                  (add_le_add ((le_abs_self _).trans (hMφ y.1)) le_rfl))
          rw [← ofReal_integral_eq_lintegral_ofReal hlint_i
              (ae_of_all _ fun x ↦ mul_nonneg (hφ_Icc i x).1 (norm_nonneg _)),
            ← ofReal_integral_eq_lintegral_ofReal hmoll_int (ae_of_all _ (hmollφ_nn i))]
          exact ENNReal.ofReal_le_ofReal
            (integral_mul_norm_td2Classical_localMollFn_le hbd (fun x ↦ (hφ_Icc i x).1) hμ
              (exhaustU_subset_open hbd (i + 1)) (hη i) (hδ i) (hball i))
      have hmoll_m : ∀ i, AEMeasurable (fun y : Ω ↦ ENNReal.ofReal (mollφ i y)) μ.variation :=
        fun i ↦
          (((stdBump (δ i) (hδ i)).hasCompactSupport_normed.contDiff_convolution_left
            (n := (0 : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
            ((stdBump (δ i) (hδ i)).contDiff_normed (n := (0 : ℕ∞)))
            (φ i).continuous.locallyIntegrable).continuous.comp
            continuous_subtype_val).measurable.ennreal_ofReal.aemeasurable
      calc ∫⁻ x in (Ω : Set R2), ‖M x‖ₑ
          ≤ ∑' i, ∫⁻ y : Ω, ENNReal.ofReal (mollφ i y) ∂μ.variation := h1.trans h2
        _ = ∫⁻ y : Ω, ∑' i, ENNReal.ofReal (mollφ i y) ∂μ.variation :=
            (lintegral_tsum hmoll_m).symm
        _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) ∂μ.variation :=
            lintegral_mono hmollφ_sum_le
        _ = ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) * μ.variation Set.univ := by
            rw [lintegral_const]
        _ = ENNReal.ofReal ((1 + 1 / ((k : ℝ) + 1)) * (μ.variation Set.univ).toReal) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal (measure_lt_top μ.variation Set.univ).ne]
    have hM_i : Integrable M (volume.restrict (Ω : Set R2)) :=
      ⟨hM_meas, lt_of_le_of_lt hM_lint ENNReal.ofReal_lt_top⟩
    refine ⟨hM_i, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
      ofReal_integral_norm_eq_lintegral_eNorm hM_i]
    exact hM_lint
  have hg_int : Integrable (td2Classical g) (volume.restrict (Ω : Set R2)) :=
    (hM_int.1.add hr_int.1).congr hg_td2_ae.symm
  have hglp : MemLp (td2Classical g) 1 (volume.restrict (Ω : Set R2)) :=
    memLp_one_iff_integrable.mpr hg_int
  have hg_bound : ∫ x in (Ω : Set R2), ‖td2Classical g x‖ ≤
      (1 + 1 / ((k : ℝ) + 1)) * (μ.variation Set.univ).toReal + 1 / ((k : ℝ) + 1) := by
    calc ∫ x in (Ω : Set R2), ‖td2Classical g x‖
        = ∫ x in (Ω : Set R2), ‖M x + r x‖ :=
          integral_congr_ae (hg_td2_ae.mono fun x hx ↦ by simp [hx])
      _ ≤ ∫ x in (Ω : Set R2), (‖M x‖ + ‖r x‖) :=
          integral_mono (hM_int.1.add hr_int.1).norm (hM_int.1.norm.add hr_int.1.norm)
            fun x ↦ norm_add_le _ _
      _ = (∫ x in (Ω : Set R2), ‖M x‖) + ∫ x in (Ω : Set R2), ‖r x‖ :=
          integral_add hM_int.1.norm hr_int.1.norm
      _ ≤ (1 + 1 / ((k : ℝ) + 1)) * (μ.variation Set.univ).toReal + 1 / ((k : ℝ) + 1) :=
          add_le_add hM_int.2 hr_int.2
  refine ⟨ψk, g, hglp, hg_cd, hψk_ae, hasDistTD2L1_of_contDiffOn hg_cd hψk_ae hglp,
    by simpa [ψk] using hd_mem, by simpa [ψk] using hnorm_d, hg_bound⟩

/-- Boundary-preserving strict `TD²`-recovery on an arbitrary bounded open set `Ω ⊂ ℝ²`
for any `ψ ∈ 𝒳_T(Ω)` (remark after Theorem 5.5). -/
theorem strict_recovery_of_mem_XT {Ω : Opens R2} (hbd : Bornology.IsBounded (Ω : Set R2))
    {ψ : W1p volume Ω 1} (hψ : ψ ∈ XT Ω) :
    ∃ ψk : ℕ → W1p volume Ω 1,
      (∀ k, (∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω (ψk k) g) ∧
        (∃ f : R2 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (Ω : Set R2) ∧
          W1p.value (ψk k) =ᵐ[volume.restrict (Ω : Set R2)] f) ∧
        ψk k - ψ ∈ w1p0Submodule volume Ω 1) ∧
      Tendsto ψk atTop (𝓝 ψ) ∧
      WeakStarConverges Ω (fun k ↦ td2Measure Ω (ψk k)) (td2Measure Ω ψ) ∧
      Tendsto (fun k ↦ ((td2Measure Ω (ψk k)).variation Set.univ).toReal) atTop
        (𝓝 (((td2Measure Ω ψ).variation Set.univ).toReal)) ∧
      Tendsto (fun k ↦ relaxedEnergy Ω (ψk k)) atTop (𝓝 (relaxedEnergy Ω ψ)) := by
  have hμ := hasDistTD2Measure_td2Measure hψ
  obtain ⟨χ, φ, _, _, _, hφ_Icc, hφ_ts, hloc, hη⟩ := exists_telescoping_pou hbd
  have hsteps : ∀ k : ℕ, ∃ (ψk : W1p volume Ω 1) (g : R2 → ℝ)
      (hglp : MemLp (td2Classical g) 1 (volume.restrict (Ω : Set R2))),
      ContDiffOn ℝ (⊤ : ℕ∞) g (Ω : Set R2) ∧
      W1p.value ψk =ᵐ[volume.restrict (Ω : Set R2)] g ∧
      HasDistTD2L1 Ω ψk (hglp.toLp (td2Classical g)) ∧
      ψk - ψ ∈ w1p0Submodule volume Ω 1 ∧
      ‖ψk - ψ‖ ≤ 1 / ((k : ℝ) + 1) ∧
      ∫ x in (Ω : Set R2), ‖td2Classical g x‖ ≤
        (1 + 1 / ((k : ℝ) + 1)) * ((td2Measure Ω ψ).variation Set.univ).toReal +
          1 / ((k : ℝ) + 1) :=
    fun k ↦ one_recovery_step hbd hμ χ φ hφ_Icc hφ_ts hloc hη k
  choose ψk g hglp hg_cd hψk_ae htd2 hsub hnorm hvar_up using hsteps
  have htend_ψ : Tendsto ψk atTop (𝓝 ψ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero (fun k ↦ norm_nonneg _) hnorm
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hvar_eq : ∀ k, ((td2Measure Ω (ψk k)).variation Set.univ).toReal =
      ∫ x in (Ω : Set R2), ‖td2Classical (g k) x‖ := fun k ↦ by
    have h1 := relaxedEnergy_eq_denseEnergyL1 (htd2 k)
    rw [relaxedEnergy_def, denseEnergyL1_def] at h1
    have hpi : (1 / π : ℝ) ≠ 0 := by positivity
    have h2 := mul_left_cancel₀ hpi h1
    rw [h2]
    exact integral_congr_ae ((hglp k).coeFn_toLp.mono fun x hx ↦ by simp [hx])
  have hvar_le : ∀ k, ((td2Measure Ω (ψk k)).variation Set.univ).toReal ≤
      (1 + 1 / ((k : ℝ) + 1)) * ((td2Measure Ω ψ).variation Set.univ).toReal +
        1 / ((k : ℝ) + 1) := fun k ↦ (hvar_eq k).symm ▸ hvar_up k
  have hvar_bd : ∀ k, relaxedEnergy Ω (ψk k) ≤
      (1 / π) * (2 * ((td2Measure Ω ψ).variation Set.univ).toReal + 1) := fun k ↦ by
    rw [relaxedEnergy_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1k : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hnn : 0 ≤ ((td2Measure Ω ψ).variation Set.univ).toReal := ENNReal.toReal_nonneg
    calc ((td2Measure Ω (ψk k)).variation Set.univ).toReal
        ≤ (1 + 1 / ((k : ℝ) + 1)) * ((td2Measure Ω ψ).variation Set.univ).toReal +
            1 / ((k : ℝ) + 1) := hvar_le k
      _ ≤ 2 * ((td2Measure Ω ψ).variation Set.univ).toReal + 1 := by
          linarith only [h1k, mul_le_mul_of_nonneg_right h1k hnn]
  have hB : ∀ k, ψk k ∈ AdmissibleB Ω ψ := fun k ↦
    mem_admissibleB_iff.mpr ⟨mem_XT_iff.mpr ⟨_, hasDistTD2Measure_of_hasDistTD2L1 (htd2 k)⟩, hsub k⟩
  have hclosed := lemma_5_1_relaxed_dense_closedness ψk hB htend_ψ hvar_bd
  have hup_tend : Tendsto (fun k : ℕ ↦
      (1 / π) * ((1 + 1 / ((k : ℝ) + 1)) * ((td2Measure Ω ψ).variation Set.univ).toReal +
        1 / ((k : ℝ) + 1))) atTop
      (𝓝 (relaxedEnergy Ω ψ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [relaxedEnergy_def]
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ)).add h0).mul_const
      ((td2Measure Ω ψ).variation Set.univ).toReal).add h0).const_mul (1 / π)
    simpa only [add_zero, one_mul] using h1
  have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ relaxedEnergy Ω (ψk k)) :=
    isBoundedUnder_of ⟨(1 / π) * (2 * ((td2Measure Ω ψ).variation Set.univ).toReal + 1), hvar_bd⟩
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ relaxedEnergy Ω (ψk k)) :=
    isBoundedUnder_of ⟨0, fun k ↦ relaxedEnergy_nonneg Ω (ψk k)⟩
  have hlimsup_le : limsup (fun k ↦ relaxedEnergy Ω (ψk k)) atTop ≤ relaxedEnergy Ω ψ := by
    calc limsup (fun k ↦ relaxedEnergy Ω (ψk k)) atTop
        ≤ limsup (fun k : ℕ ↦
            (1 / π) * ((1 + 1 / ((k : ℝ) + 1)) * ((td2Measure Ω ψ).variation Set.univ).toReal +
              1 / ((k : ℝ) + 1))) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k ↦ by
            rw [relaxedEnergy_def]
            exact mul_le_mul_of_nonneg_left (hvar_le k) (by positivity))
            hbdd_lo.isCoboundedUnder_le hup_tend.isBoundedUnder_le
      _ = relaxedEnergy Ω ψ := hup_tend.limsup_eq
  have hen_tend : Tendsto (fun k ↦ relaxedEnergy Ω (ψk k)) atTop (𝓝 (relaxedEnergy Ω ψ)) :=
    tendsto_of_le_liminf_of_limsup_le hclosed.2.2 hlimsup_le hbdd_up hbdd_lo
  have hvar_tend : Tendsto (fun k ↦ ((td2Measure Ω (ψk k)).variation Set.univ).toReal) atTop
      (𝓝 (((td2Measure Ω ψ).variation Set.univ).toReal)) := by
    have hmul := hen_tend.const_mul π
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    simpa [relaxedEnergy_def, ← mul_assoc, hpi] using hmul
  refine ⟨ψk, fun k ↦ ⟨⟨_, htd2 k⟩, ⟨g k, hg_cd k, hψk_ae k⟩, hsub k⟩,
    htend_ψ, hclosed.2.1, hvar_tend, hen_tend⟩

/-- **Theorem 5.5 (`thm:TD_strict_recovery`)**: boundary-preserving strict `TD²`-recovery in
`𝒜(ψ_b) ∩ C^∞(Ω)` for every `ψ ∈ ℬ(ψ_b)`. -/
theorem theorem_5_5_strict_recovery {Ω : Opens R2} (hΩ : AdmissibleDomain Ω)
    {ψb : W1p volume Ω 1} (_hψb : FiniteEnergyLifting Ω ψb)
    {ψ : W1p volume Ω 1} (hψ : ψ ∈ AdmissibleB Ω ψb) :
    ∃ ψk : ℕ → W1p volume Ω 1,
      (∀ k, ψk k ∈ AdmissibleA Ω ψb ∧
        (∃ f : R2 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (Ω : Set R2) ∧
          W1p.value (ψk k) =ᵐ[volume.restrict (Ω : Set R2)] f) ∧
        ψk k - ψ ∈ w1p0Submodule volume Ω 1) ∧
      Tendsto ψk atTop (𝓝 ψ) ∧
      WeakStarConverges Ω (fun k ↦ td2Measure Ω (ψk k)) (td2Measure Ω ψ) ∧
      Tendsto (fun k ↦ ((td2Measure Ω (ψk k)).variation Set.univ).toReal) atTop
        (𝓝 (((td2Measure Ω ψ).variation Set.univ).toReal)) ∧
      Tendsto (fun k ↦ relaxedEnergy Ω (ψk k)) atTop (𝓝 (relaxedEnergy Ω ψ)) := by
  obtain ⟨ψk, hmem, htend, hws, hvar, hen⟩ :=
    strict_recovery_of_mem_XT hΩ.isBounded (mem_admissibleB_iff.mp hψ).1
  refine ⟨ψk, fun k ↦ ?_, htend, hws, hvar, hen⟩
  obtain ⟨hL1, hsm, hsub⟩ := hmem k
  have htr : ψk k - ψb ∈ w1p0Submodule volume Ω 1 := by
    have heq : ψk k - ψb = (ψk k - ψ) + (ψ - ψb) := by abel
    rw [heq]
    exact (w1p0Submodule volume Ω 1).add_mem hsub (mem_admissibleB_iff.mp hψ).2
  exact ⟨mem_admissibleA_iff.mpr ⟨hL1, htr⟩, hsm, hsub⟩

/-! ### 2. Section 5.4: Relaxation Identity (Theorem 5.6) -/

/-- Extended relaxed functional `𝒥̄[ψ]`: equals `𝒥[ψ]` on `ℬ(ψ_b)` and `⊤` outside `ℬ(ψ_b)`. -/
@[expose]
def relaxedEnergyExt (Ω : Opens R2) (ψb ψ : W1p volume Ω 1) : ℝ≥0∞ :=
  by classical exact if ψ ∈ AdmissibleB Ω ψb then ENNReal.ofReal (relaxedEnergy Ω ψ) else ⊤

theorem relaxedEnergyExt_def (Ω : Opens R2) (ψb ψ : W1p volume Ω 1) :
    relaxedEnergyExt Ω ψb ψ =
      by classical exact if ψ ∈ AdmissibleB Ω ψb then ENNReal.ofReal (relaxedEnergy Ω ψ) else ⊤ :=
  rfl

/-- Lower-semicontinuous envelope (relaxation) `J_rel[ψ]` of `J` on `𝒜(ψ_b)` with respect to
strong `W^{1,1}(Ω)` convergence, with `inf ∅ = ⊤`. -/
@[expose]
def relaxedEnv (Ω : Opens R2) (ψb ψ : W1p volume Ω 1) : ℝ≥0∞ :=
  sInf {L : ℝ≥0∞ | ∃ ψn : ℕ → W1p volume Ω 1,
    (∀ k, ψn k ∈ AdmissibleA Ω ψb) ∧
    Tendsto ψn atTop (𝓝 ψ) ∧
    L = liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop}

theorem relaxedEnv_def (Ω : Opens R2) (ψb ψ : W1p volume Ω 1) :
    relaxedEnv Ω ψb ψ =
      sInf {L : ℝ≥0∞ | ∃ ψn : ℕ → W1p volume Ω 1,
        (∀ k, ψn k ∈ AdmissibleA Ω ψb) ∧
        Tendsto ψn atTop (𝓝 ψ) ∧
        L = liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop} := rfl

/-- **Theorem 5.6 (`thm:relaxed_dense_relaxation_identity`)**: `J_rel[ψ] = 𝒥̄[ψ]` for every
`ψ ∈ W^{1,1}(Ω)`, and consequently `min_{ℬ} 𝒥 = inf_{𝒜} J`. -/
theorem theorem_5_6_relaxation_identity {Ω : Opens R2} (hΩ : AdmissibleDomain Ω)
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb) :
    (∀ ψ : W1p volume Ω 1, relaxedEnv Ω ψb ψ = relaxedEnergyExt Ω ψb ψ) ∧
    (∃ ψ_star ∈ AdmissibleB Ω ψb,
      (∀ ψ ∈ AdmissibleB Ω ψb, relaxedEnergy Ω ψ_star ≤ relaxedEnergy Ω ψ) ∧
      relaxedEnergy Ω ψ_star =
        sInf {E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
          ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
            HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g}) := by
  have hpoint : ∀ ψ : W1p volume Ω 1, relaxedEnv Ω ψb ψ = relaxedEnergyExt Ω ψb ψ := fun ψ ↦ by
    apply le_antisymm
    · -- Upper bound: `J_rel[ψ] ≤ 𝒥̄[ψ]`
      by_cases hB : ψ ∈ AdmissibleB Ω ψb
      · rw [relaxedEnergyExt_def, ite_eq_left hB]
        obtain ⟨ψk, hmem, htend, _, _, hen⟩ := theorem_5_5_strict_recovery hΩ hψb hB
        refine sInf_le ⟨ψk, fun k ↦ (hmem k).1, htend, ?_⟩
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hen).liminf_eq.symm
      · rw [relaxedEnergyExt_def, ite_eq_right hB]; exact le_top
    · -- Lower bound: `𝒥̄[ψ] ≤ J_rel[ψ]`
      refine le_sInf ?_
      rintro L ⟨ψn, hA, htend, rfl⟩
      by_cases htop : liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop = ⊤
      · rw [htop]; exact le_top
      · have hlt : liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop < ⊤ :=
          lt_top_iff_ne_top.mpr htop
        let Lr : ℝ := (liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop).toReal
        have hLr_eq : ENNReal.ofReal Lr =
            liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop :=
          ENNReal.ofReal_toReal htop
        -- Extract a subsequence with `relaxedEnergy Ω (ψn (σ j)) ≤ Lr + 1`
        have hex : ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧ relaxedEnergy Ω (ψn m) < Lr + 1 / ((j : ℝ) + 1) := by
          intro j
          have hposj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          have hsum_pos : 0 < Lr + 1 / ((j : ℝ) + 1) :=
            add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hposj
          have hltj : liminf (fun k ↦ ENNReal.ofReal (relaxedEnergy Ω (ψn k))) atTop <
              ENNReal.ofReal (Lr + 1 / ((j : ℝ) + 1)) := by
            rw [← hLr_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mpr (by linarith)
          have hfreq : ∃ᶠ k in atTop,
              ENNReal.ofReal (relaxedEnergy Ω (ψn k)) < ENNReal.ofReal (Lr + 1 / ((j : ℝ) + 1)) :=
            frequently_lt_of_liminf_lt (IsBoundedUnder.isCoboundedUnder_ge ⟨⊤,
              Eventually.of_forall fun _ ↦ le_top⟩) hltj
          obtain ⟨m, hjm, hm⟩ := (Filter.frequently_atTop.mp hfreq) j
          exact ⟨m, hjm, (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp hm⟩
        choose m hmj hmlt using hex
        let σ : ℕ → ℕ := Nat.rec (m 0) (fun j s ↦ m (max (j + 1) (s + 1)))
        have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun j ↦
          lt_of_lt_of_le (Nat.lt_succ_self _)
            ((le_max_right (j + 1) (σ j + 1)).trans (hmj (max (j + 1) (σ j + 1))))
        have hσ_bd : ∀ j : ℕ, relaxedEnergy Ω (ψn (σ j)) ≤ Lr + 1 := fun j ↦ by
          cases j with
          | zero =>
            have h0 := hmlt 0
            norm_num at h0
            change relaxedEnergy Ω (ψn (m 0)) ≤ Lr + 1
            linarith
          | succ j =>
            have h1 : (1 : ℝ) / ((max (j + 1) (σ j + 1) : ℕ) + 1 : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max (j + 1) (σ j + 1))])
                (by positivity)
            linarith [hmlt (max (j + 1) (σ j + 1)), h1]
        have hsub_tend : Tendsto (fun j ↦ ψn (σ j)) atTop (𝓝 ψ) :=
          htend.comp hσ_mono.tendsto_atTop
        have hB_sub : ∀ j, ψn (σ j) ∈ AdmissibleB Ω ψb :=
          fun j ↦ admissibleA_subset_admissibleB (hA (σ j))
        have hcl := lemma_5_1_relaxed_dense_closedness (fun j ↦ ψn (σ j)) hB_sub hsub_tend hσ_bd
        rw [relaxedEnergyExt_def, ite_eq_left hcl.1, ← hLr_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlim_up : liminf (fun j ↦ relaxedEnergy Ω (ψn (σ j))) atTop ≤ Lr := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
          have hev : ∀ j ≥ J, relaxedEnergy Ω (ψn (σ j)) ≤ Lr + ε := fun j hj ↦ by
            cases j with
            | zero =>
              have hJ0 : J = 0 := by omega
              rw [hJ0] at hJ
              have h0 := hmlt 0
              norm_num at h0 hJ
              change relaxedEnergy Ω (ψn (m 0)) ≤ Lr + ε
              linarith
            | succ j =>
              have hge : J ≤ max (j + 1) (σ j + 1) := by omega
              have hd : (1 : ℝ) / ((max (j + 1) (σ j + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((J : ℝ) + 1) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right hge 1)
              linarith [hmlt (max (j + 1) (σ j + 1)), hd, hJ]
          exact liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ ↦ relaxedEnergy_nonneg _ _⟩)
            fun a ha ↦ by
              obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
              exact (hN (max N J) (le_max_left N J)).trans (hev (max N J) (le_max_right N J))
        exact hcl.2.2.trans hlim_up
  refine ⟨hpoint, ?_⟩
  obtain ⟨ψ_star, hψs_B, hψs_min⟩ :=
    theorem_5_4_existence hΩ.nonempty hΩ.isLipschitz hΩ.isConnected hψb
  let S : Set ℝ := {E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
    ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g}
  have hS_ne : S.Nonempty := by
    obtain ⟨g, hg⟩ := finiteEnergyLifting_iff.mp hψb
    exact ⟨denseEnergyL1 Ω g, ψb, hψb.mem_admissibleA, g, hg, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, g, _, rfl⟩; exact denseEnergyL1_nonneg Ω g⟩
  refine ⟨ψ_star, hψs_B, hψs_min, le_antisymm ?_ ?_⟩
  · refine le_csInf hS_ne ?_
    rintro _ ⟨ψ, hψA, g, hg, rfl⟩
    rw [← relaxedEnergy_eq_denseEnergyL1 hg]
    exact hψs_min ψ (admissibleA_subset_admissibleB hψA)
  · obtain ⟨ψk, hmem, _, _, _, hen⟩ := theorem_5_5_strict_recovery hΩ hψb hψs_B
    have hge : ∀ k, sInf S ≤ relaxedEnergy Ω (ψk k) := fun k ↦ by
      obtain ⟨g, hg⟩ := (mem_admissibleA_iff.mp (hmem k).1).1
      rw [relaxedEnergy_eq_denseEnergyL1 hg]
      exact csInf_le hS_bdd ⟨ψk k, (hmem k).1, g, hg, rfl⟩
    exact ge_of_tendsto hen (Eventually.of_forall hge)

end Papers.arxiv_2611_07837
