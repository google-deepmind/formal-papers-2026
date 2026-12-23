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

public import Papers.arxiv_2611_15678.SmoothingKernel

import PaperLib.Analysis.Calculus.MultiIndexRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Smoothing and Vanishing-Moment Approximation Estimates (Lemmas 6.2 & 6.3)

This module establishes the spatial smoothing bounds for `S_θ w` (`smoothOp`):
- `lemma_6_2_smoothing_same`: `|S_θ w|_{s, σ} ≤ (∫ |ρ|) |w|_{s, σ}` (`GGKTZ_revised.tex:1556`);
- `nonnegMollifier_spatialNorm_le`: sharp unit-constant bound `|S_θ w|_s ≤ |w|_s` for
  nonnegative mollifiers;
- `lemma_6_2_smoothing`: smoothing gain `|S_θ w|_{r, σ} ≤ C θ^{r + σ - s} |w|_s`
  (`GGKTZ_revised.tex:1557`);
- `lemma_6_3_smoothing_approx`: approximation error
  `|(I - S_θ) w|_s ≤ C θ^{s - r - σ} |w|_{r, σ}` (`GGKTZ_revised.tex:1666`);
- `nonnegMollifier_approx_zero`: `|S_{η⁻¹} w - w|_0 ≤ n η |w|_1`.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ContDiff

public section

noncomputable section

/-! ### Helper Bounds and Integrability -/

private lemma integrable_sum {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (S : Finset ι) (f : ι → α → F)
    (hf : ∀ i ∈ S, Integrable (f i) μ) : Integrable (fun a ↦ ∑ i ∈ S, f i a) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rpow_interp_le {a A B σ : ℝ} (ha : 0 ≤ a) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hA : a ≤ A) (hB : a ≤ B) :
    a ≤ A ^ (1 - σ) * B ^ σ := by
  by_cases ha0 : a = 0
  · subst ha0
    exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hpow : a ^ (1 - σ) * a ^ σ ≤ A ^ (1 - σ) * B ^ σ :=
      mul_le_mul (Real.rpow_le_rpow ha hA (by linarith)) (Real.rpow_le_rpow ha hB hσ0)
        (Real.rpow_nonneg ha _) (Real.rpow_nonneg hA0 _)
    have heq : a = a ^ (1 - σ) * a ^ σ := by
      rw [← Real.rpow_add hapos, sub_add_cancel, Real.rpow_one]
    exact heq ▸ hpow

private lemma kernel_partialDerivAlpha_integrable {n r : ℕ} (K : SmoothingKernel n r)
    (α : MultiIndex n) : Integrable (fun y : Euc n ↦ α.partialDerivAlpha K.fn y) := by
  have hcd := MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞))
    (K.smooth α.degree) α (by simp)
  exact integrable_of_continuous_support_closedBall (contDiff_zero.mp hcd)
    (support_partialDerivAlpha_subset α.degree α rfl K.support_subset)

private lemma kernel_norm_ge_one {n r : ℕ} (K : SmoothingKernel n r) :
    1 ≤ ∫ y : Euc n, |K.fn y| := by
  have hint0 : Integrable K.fn := by
    simpa only [MultiIndex.partialDerivAlpha_zero] using
      kernel_partialDerivAlpha_integrable K 0
  calc
    (1 : ℝ) = |∫ y : Euc n, K.fn y| := by rw [K.integral_eq_one, abs_one]
    _ ≤ ∫ y : Euc n, |K.fn y| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm K.fn

private lemma kernel_smul_integrable {n r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : SmoothingKernel n r) (α : MultiIndex n)
    {g : Euc n → F} (hg_cont : Continuous g) :
    Integrable (fun y : Euc n ↦ α.partialDerivAlpha K.fn y • g y) := by
  have hcd := MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞))
    (K.smooth α.degree) α (by simp)
  have hsupp : Function.support (fun y : Euc n ↦ α.partialDerivAlpha K.fn y • g y) ⊆
      Metric.closedBall 0 1 := fun y hy ↦
    support_partialDerivAlpha_subset α.degree α rfl K.support_subset
      fun h0 ↦ hy (by dsimp; rw [h0, zero_smul])
  exact integrable_of_continuous_support_closedBall ((contDiff_zero.mp hcd).smul hg_cont) hsupp

private lemma hasBoundedSpatialDerivs_smoothOp {n r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (K : SmoothingKernel n r)
    {θ : ℝ} (hθ : 0 < θ) {T : ℝ} {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T 0 w) (s : ℕ) :
    HasBoundedSpatialDerivs n T s (smoothOp K θ w) := by
  rw [hasBoundedSpatialDerivs_iff]
  refine ⟨fun t ht ↦ smoothOp_contDiff_all K hθ hw ht s, ?_⟩
  let M : ℝ := ∑ α ∈ MultiIndex.degreeLeFinset n s,
    θ ^ α.degree * (∫ y : Euc n, |α.partialDerivAlpha K.fn y|) * spatialNorm n T 0 w
  refine ⟨M, fun α hα x t ht ↦ ?_⟩
  obtain ⟨δ, γ, hsplit, hγdeg, hval⟩ := spatialPartial_smoothOp_split K hθ hw α ht
  have hγ0 : γ = 0 := multiIndex_eq_zero_of_degree_eq_zero (by simp [hγdeg])
  subst hγ0
  rw [add_zero] at hsplit
  subst hsplit
  rw [hval x, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hθ _)]
  simp only [spatialPartial_zero]
  have hcw : Continuous (fun y : Euc n ↦ w (x - θ⁻¹ • y) t) := by
    have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht
    rw [Nat.cast_zero, contDiff_zero] at hw_x
    exact hw_x.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))
  have hint_g : Integrable (fun y : Euc n ↦ α.partialDerivAlpha K.fn y • w (x - θ⁻¹ • y) t) :=
    kernel_smul_integrable K α hcw
  have hint_abs :
      Integrable (fun y : Euc n ↦ |α.partialDerivAlpha K.fn y| * spatialNorm n T 0 w) :=
    (kernel_partialDerivAlpha_integrable K α).abs.mul_const _
  have hbd_int :
      ‖∫ y : Euc n, α.partialDerivAlpha K.fn y • w (x - θ⁻¹ • y) t‖ ≤
        (∫ y : Euc n, |α.partialDerivAlpha K.fn y|) * spatialNorm n T 0 w := by
    calc
      ‖∫ y : Euc n, α.partialDerivAlpha K.fn y • w (x - θ⁻¹ • y) t‖
        ≤ ∫ y : Euc n, ‖α.partialDerivAlpha K.fn y • w (x - θ⁻¹ • y) t‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y : Euc n, |α.partialDerivAlpha K.fn y| * spatialNorm n T 0 w := by
            refine integral_mono hint_g.norm hint_abs fun y ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_le_spatialNorm hw _ ht) (abs_nonneg _)
      _ = (∫ y : Euc n, |α.partialDerivAlpha K.fn y|) * spatialNorm n T 0 w :=
            integral_mul_const _ _
  calc
    θ ^ α.degree * ‖∫ y : Euc n, α.partialDerivAlpha K.fn y • w (x - θ⁻¹ • y) t‖
      ≤ θ ^ α.degree * ((∫ y : Euc n, |α.partialDerivAlpha K.fn y|) * spatialNorm n T 0 w) :=
          mul_le_mul_of_nonneg_left hbd_int (pow_pos hθ _).le
    _ = θ ^ α.degree * (∫ y : Euc n, |α.partialDerivAlpha K.fn y|) * spatialNorm n T 0 w := by
        ring
    _ ≤ M := Finset.single_le_sum (f := fun γ : MultiIndex n ↦
          θ ^ γ.degree * (∫ y : Euc n, |γ.partialDerivAlpha K.fn y|) * spatialNorm n T 0 w)
          (fun γ _ ↦ mul_nonneg (mul_nonneg (pow_pos hθ _).le
            (integral_nonneg fun _ ↦ abs_nonneg _)) (spatialNorm_nonneg _ _ _ _)) hα

private lemma monomial_abs_le_norm_pow {n : ℕ} (q : Euc n) (α : MultiIndex n) :
    |MultiIndex.monomial q.ofLp α| ≤ ‖q‖ ^ α.degree := by
  calc
    |MultiIndex.monomial q.ofLp α|
      = |∏ i : Fin n, (q.ofLp i) ^ (α i)| := rfl
    _ = ∏ i : Fin n, |q.ofLp i| ^ (α i) := by
          rw [Finset.abs_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [abs_pow]
    _ ≤ ∏ i : Fin n, ‖q‖ ^ (α i) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q i) _
    _ = ‖q‖ ^ α.degree := by
          rw [Finset.prod_pow_eq_pow_sum]; rfl

private lemma intervalIntegral_one_sub_pow_eq {k : ℕ} (hk : 1 ≤ k) :
    ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) = ((k : ℝ))⁻¹ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun τ ↦ -((1 - τ) ^ k / (k : ℝ))
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - τ) ^ (k - 1)) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ k)
        ((k : ℝ) * (1 - τ) ^ (k - 1) * (-1)) τ := h1.pow k
    have h3 : HasDerivAt F (-((k : ℝ) * (1 - τ) ^ (k - 1) * (-1) / (k : ℝ))) τ :=
      (h2.div_const (k : ℝ)).neg
    refine h3.congr_deriv ?_
    field_simp [hk0]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ (k - 1)) volume 0 1 :=
    ((continuous_const.sub continuous_id).pow (k - 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hk_pow : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  simp only [F, sub_self, hk_pow, zero_div, neg_zero, sub_zero, one_pow, zero_sub, neg_neg,
    one_div]

/-! ### Smoothing Bounds (`Lemma 6.2` and Nonnegative Mollifier Stability) -/

private lemma spatialHolderNorm_smoothOp_same_le {n r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (K : SmoothingKernel n r)
    {θ : ℝ} (hθ : 0 < θ) {T : ℝ} {s : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (_hσ1 : σ < 1)
    {w : Euc n → ℝ → F} (hw : HasFiniteSpatialHolder n T s σ w) :
    HasFiniteSpatialHolder n T s σ (smoothOp K θ w) ∧
      spatialHolderNorm n T s σ (smoothOp K θ w) ≤
        (∫ y : Euc n, |K.fn y|) * spatialHolderNorm n T s σ w := by
  have hw_bd : HasBoundedSpatialDerivs n T s w := ((hasFiniteSpatialHolder_iff _).mp hw).1
  have hw0 : HasBoundedSpatialDerivs n T 0 w := hw_bd.mono (Nat.zero_le s)
  have hsm_bd : HasBoundedSpatialDerivs n T s (smoothOp K θ w) :=
    hasBoundedSpatialDerivs_smoothOp K hθ hw0 s
  let C_K : ℝ := ∫ y : Euc n, |K.fn y|
  have hCK_pos : 0 < C_K := zero_lt_one.trans_le (kernel_norm_ge_one K)
  have hCK0 : 0 ≤ C_K := hCK_pos.le
  have hpartial_repr : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      spatialPartial α (smoothOp K θ w) x t =
        ∫ y : Euc n, K.fn y • spatialPartial α w (x - θ⁻¹ • y) t := by
    intro α hα x t ht
    obtain ⟨δ, γ, hsplit, hγdeg, hval⟩ := spatialPartial_smoothOp_split K hθ hw_bd α ht
    have hα_le : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
    have hγ_eq_deg : γ.degree = α.degree := by rw [hγdeg, min_eq_left hα_le]
    have hsum : δ.degree + γ.degree = α.degree := by rw [hsplit, degree_add_eq]
    have hδ0 : δ = 0 := multiIndex_eq_zero_of_degree_eq_zero (by omega)
    subst hδ0
    rw [zero_add] at hsplit
    subst hsplit
    simpa only [MultiIndex.degree_zero, pow_zero, one_smul,
      MultiIndex.partialDerivAlpha_zero] using hval x
  have hsup_bd : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖spatialPartial α (smoothOp K θ w) x t‖ ≤ C_K * spatialNorm n T s w := by
    intro α hα x t ht
    rw [hpartial_repr α hα x t ht]
    have hcd : Continuous (fun y : Euc n ↦ spatialPartial α w (x - θ⁻¹ • y) t) := by
      have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw_bd).1 t ht
      have hsub_cd := MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞))
        (hw_x.of_le (Nat.cast_le.mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα))) α (by simp)
      have hcont0 : Continuous (fun z ↦ spatialPartial α w z t) := by
        rw [funext fun z ↦ spatialPartial_def α w z t]
        exact contDiff_zero.mp hsub_cd
      exact hcont0.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))
    have hint_g : Integrable (fun y : Euc n ↦ K.fn y • spatialPartial α w (x - θ⁻¹ • y) t) := by
      simpa only [MultiIndex.partialDerivAlpha_zero] using kernel_smul_integrable K 0 hcd
    have hint_abs : Integrable (fun y : Euc n ↦ |K.fn y| * spatialNorm n T s w) := by
      simpa only [MultiIndex.partialDerivAlpha_zero] using
        (kernel_partialDerivAlpha_integrable K 0).abs.mul_const _
    calc
      ‖∫ y : Euc n, K.fn y • spatialPartial α w (x - θ⁻¹ • y) t‖
        ≤ ∫ y : Euc n, ‖K.fn y • spatialPartial α w (x - θ⁻¹ • y) t‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y : Euc n, |K.fn y| * spatialNorm n T s w := by
            refine integral_mono hint_g.norm hint_abs fun y ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_spatialPartial_le hw_bd hα _ ht) (abs_nonneg _)
      _ = C_K * spatialNorm n T s w := integral_mul_const _ _
  by_cases hσ_eq0 : σ = 0
  · subst hσ_eq0
    refine ⟨(hasFiniteSpatialHolder_iff _).mpr ⟨hsm_bd, fun hne ↦ absurd rfl hne⟩, ?_⟩
    rw [spatialHolderNorm_zero_exp, spatialHolderNorm_zero_exp]
    exact spatialNorm_le (mul_nonneg hCK0 (spatialNorm_nonneg _ _ _ _)) hsup_bd
  · have hsemi_set_bd : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n,
        ∀ t ∈ Set.Icc (0 : ℝ) T, x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ ≤
          spatialHolderNorm n T s σ w - spatialNorm n T s w := by
      intro α hα x y t ht hne hxy
      rw [spatialHolderNorm_pos_exp hσ_eq0]
      have hsub_le : ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ ≤
          sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
            ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
              r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
        obtain ⟨H, hH⟩ := ((hasFiniteSpatialHolder_iff _).mp hw).2 hσ_eq0
        have hb : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
            ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
              r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
          refine ⟨max H 0, fun z hz ↦ ?_⟩
          rcases hz with rfl | ⟨α', hα', x', y', t', ht', hne', hxy', rfl⟩
          · exact le_max_right _ _
          · have hnorm_pos : 0 < ‖x' - y'‖ ^ σ :=
              Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne')) σ
            exact ((div_le_iff₀ hnorm_pos).mpr (hH α' hα' x' y' t' ht' hne' hxy')).trans
              (le_max_left _ _)
        exact le_csSup hb (Or.inr ⟨α, hα, x, y, t, ht, hne, hxy, rfl⟩)
      linarith
    let H : ℝ := spatialHolderNorm n T s σ w - spatialNorm n T s w
    have hH0 : 0 ≤ H := by
      dsimp [H]
      linarith [spatialNorm_le_spatialHolderNorm n T s σ w]
    have hsemi_bd : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n,
        ∀ t ∈ Set.Icc (0 : ℝ) T, x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖ ≤
          (C_K * H) * ‖x - y‖ ^ σ := by
      intro α hα x y t ht hne hxy
      rw [hpartial_repr α hα x t ht, hpartial_repr α hα y t ht]
      have hcd_fn : ∀ z₀ : Euc n,
          Continuous (fun z : Euc n ↦ spatialPartial α w (z₀ - θ⁻¹ • z) t) := fun z₀ ↦ by
        have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw_bd).1 t ht
        have hsub_cd := MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞))
          (hw_x.of_le (Nat.cast_le.mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα))) α (by simp)
        have hcont0 : Continuous (fun u ↦ spatialPartial α w u t) := by
          rw [funext fun u ↦ spatialPartial_def α w u t]
          exact contDiff_zero.mp hsub_cd
        exact hcont0.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))
      have hint_x : Integrable (fun z : Euc n ↦ K.fn z • spatialPartial α w (x - θ⁻¹ • z) t) := by
        simpa only [MultiIndex.partialDerivAlpha_zero] using kernel_smul_integrable K 0 (hcd_fn x)
      have hint_y : Integrable (fun z : Euc n ↦ K.fn z • spatialPartial α w (y - θ⁻¹ • z) t) := by
        simpa only [MultiIndex.partialDerivAlpha_zero] using kernel_smul_integrable K 0 (hcd_fn y)
      have hdiff_eq : (∫ z : Euc n, K.fn z • spatialPartial α w (x - θ⁻¹ • z) t) -
          (∫ z : Euc n, K.fn z • spatialPartial α w (y - θ⁻¹ • z) t) =
          ∫ z : Euc n, K.fn z •
            (spatialPartial α w (x - θ⁻¹ • z) t - spatialPartial α w (y - θ⁻¹ • z) t) := by
        rw [← integral_sub hint_x hint_y]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [smul_sub]
      rw [hdiff_eq]
      have hint_sub : Integrable (fun z : Euc n ↦ K.fn z •
          (spatialPartial α w (x - θ⁻¹ • z) t - spatialPartial α w (y - θ⁻¹ • z) t)) :=
        (hint_x.sub hint_y).congr (ae_of_all _ fun z ↦ by dsimp; rw [smul_sub])
      have hint_abs_h : Integrable (fun z : Euc n ↦ |K.fn z| * (H * ‖x - y‖ ^ σ)) := by
        simpa only [MultiIndex.partialDerivAlpha_zero] using
          (kernel_partialDerivAlpha_integrable K 0).abs.mul_const _
      calc
        ‖∫ z : Euc n, K.fn z •
            (spatialPartial α w (x - θ⁻¹ • z) t - spatialPartial α w (y - θ⁻¹ • z) t)‖
          ≤ ∫ z : Euc n, ‖K.fn z •
              (spatialPartial α w (x - θ⁻¹ • z) t - spatialPartial α w (y - θ⁻¹ • z) t)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ z : Euc n, |K.fn z| * (H * ‖x - y‖ ^ σ) := by
              refine integral_mono hint_sub.norm hint_abs_h fun z ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hshift_ne : x - θ⁻¹ • z ≠ y - θ⁻¹ • z := fun h ↦ hne (by
                have := congr_arg (fun u ↦ u + θ⁻¹ • z) h
                simpa using this)
              have hshift_sub : (x - θ⁻¹ • z) - (y - θ⁻¹ • z) = x - y := by abel
              have hdiv := hsemi_set_bd α hα (x - θ⁻¹ • z) (y - θ⁻¹ • z) t ht hshift_ne
                (by rwa [hshift_sub])
              have hpow_pos : 0 < ‖x - y‖ ^ σ :=
                Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) σ
              rw [hshift_sub] at hdiv
              exact (div_le_iff₀ hpow_pos).mp hdiv
        _ = (C_K * H) * ‖x - y‖ ^ σ := by rw [integral_mul_const]; ring
    have hfin_sm : HasFiniteSpatialHolder n T s σ (smoothOp K θ w) :=
      (hasFiniteSpatialHolder_iff _).mpr ⟨hsm_bd, fun _ ↦ ⟨C_K * H, hsemi_bd⟩⟩
    refine ⟨hfin_sm, ?_⟩
    have hbound := spatialHolderNorm_le hσ_eq0 (mul_nonneg hCK0 (spatialNorm_nonneg _ _ _ _))
      (mul_nonneg hCK0 hH0) hsup_bd hsemi_bd
    have heq_mul : C_K * spatialNorm n T s w + C_K * H = C_K * spatialHolderNorm n T s σ w := by
      dsimp [H]; ring
    exact heq_mul ▸ hbound

/-- **Smoothing stability (`GGKTZ_revised.tex:1556`)**: `|S_θ w|_{s, σ} ≤ (∫ |ρ|) |w|_{s, σ}`
with `C_s := ∫ |ρ| > 0` depending only on the smoothing kernel. -/
theorem lemma_6_2_smoothing_same {n r : ℕ} (K : SmoothingKernel n r) {θ : ℝ} (hθ : 0 < θ)
    {T : ℝ} {s : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) :
    HasFiniteSpatialHolder n T s σ (smoothOp K θ w) ∧
      spatialHolderNorm n T s σ (smoothOp K θ w) ≤
        (∫ y : Euc n, |K.fn y|) * spatialHolderNorm n T s σ w :=
  spatialHolderNorm_smoothOp_same_le K hθ hσ0 hσ1 hw

/-- Nonnegative unit-mass mollification does not increase any integer spatial norm `|·|_s`. -/
theorem nonnegMollifier_spatialNorm_le {n : ℕ} (φ : NonnegMollifier n) {θ : ℝ} (hθ : 0 < θ)
    {T : ℝ} {s : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w : Euc n → ℝ → F} (hw : HasBoundedSpatialDerivs n T s w) :
    HasBoundedSpatialDerivs n T s (smoothOp φ.toSmoothingKernel θ w) ∧
      spatialNorm n T s (smoothOp φ.toSmoothingKernel θ w) ≤ spatialNorm n T s w := by
  have hw_fin : HasFiniteSpatialHolder n T s 0 w :=
    (hasFiniteSpatialHolder_iff _).mpr ⟨hw, fun h ↦ absurd rfl h⟩
  obtain ⟨hfin, hle⟩ := lemma_6_2_smoothing_same φ.toSmoothingKernel hθ le_rfl one_pos hw_fin
  have hint1 : (∫ y : Euc n, |φ.toSmoothingKernel.fn y|) = 1 := by
    have habs : (fun y : Euc n ↦ |φ.fn y|) = φ.fn := funext fun y ↦ abs_of_nonneg (φ.nonneg y)
    rw [NonnegMollifier.toSmoothingKernel_fn, habs, φ.integral_eq_one]
  rw [spatialHolderNorm_zero_exp, spatialHolderNorm_zero_exp, hint1, one_mul] at hle
  exact ⟨((hasFiniteSpatialHolder_iff _).mp hfin).1, hle⟩

private lemma smoothing_integer_gain (n Nstar s r : ℕ) (hsr : s ≤ r)
    (K : SmoothingKernel n Nstar) :
    ∃ C > 0, ∀ (T θ : ℝ), 1 ≤ θ → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (w : Euc n → ℝ → F), HasBoundedSpatialDerivs n T s w →
      HasBoundedSpatialDerivs n T r (smoothOp K θ w) ∧
        spatialNorm n T r (smoothOp K θ w) ≤ C * θ ^ ((r : ℝ) - s) * spatialNorm n T s w := by
  let C : ℝ := (∑ δ ∈ MultiIndex.degreeLeFinset n (r - s),
    ∫ y : Euc n, |δ.partialDerivAlpha K.fn y|) + 1
  have hC_pos : 0 < C := by
    have hsum0 : 0 ≤ ∑ δ ∈ MultiIndex.degreeLeFinset n (r - s),
        ∫ y : Euc n, |δ.partialDerivAlpha K.fn y| :=
      Finset.sum_nonneg fun δ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  refine ⟨C, hC_pos, fun T θ hθ F _ _ _ w hw ↦ ?_⟩
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hw0 : HasBoundedSpatialDerivs n T 0 w := hw.mono (Nat.zero_le s)
  have hsm_bd := hasBoundedSpatialDerivs_smoothOp K hθ_pos hw0 r
  refine ⟨hsm_bd, spatialNorm_le (mul_nonneg (mul_nonneg hC_pos.le
    (Real.rpow_nonneg hθ_pos.le _)) (spatialNorm_nonneg _ _ _ _)) fun β hβ x t ht ↦ ?_⟩
  obtain ⟨δ, γ, hsplit, hγdeg, hval⟩ := spatialPartial_smoothOp_split K hθ_pos hw β ht
  have hβ_le : β.degree ≤ r := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hγ_le : γ.degree ≤ s := hγdeg ▸ min_le_right _ _
  have hγ_mem : γ ∈ MultiIndex.degreeLeFinset n s := MultiIndex.mem_degreeLeFinset_iff.mpr hγ_le
  have hsum_deg : δ.degree + γ.degree = β.degree := by rw [hsplit, degree_add_eq]
  have hδ_le : δ.degree ≤ r - s := by
    have hmin : min β.degree s = β.degree ∨ min β.degree s = s := min_choice _ _
    rcases hmin with hmin | hmin <;> rw [hγdeg, hmin] at hsum_deg <;> omega
  have hδ_mem : δ ∈ MultiIndex.degreeLeFinset n (r - s) :=
    MultiIndex.mem_degreeLeFinset_iff.mpr hδ_le
  rw [hval x, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hθ_pos _)]
  have hcw : Continuous (fun y : Euc n ↦ spatialPartial γ w (x - θ⁻¹ • y) t) := by
    have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht
    have hsub_cd := MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞))
      (hw_x.of_le (Nat.cast_le.mpr hγ_le)) γ (by simp)
    have hcont0 : Continuous (fun u ↦ spatialPartial γ w u t) := by
      rw [funext fun u ↦ spatialPartial_def γ w u t]
      exact contDiff_zero.mp hsub_cd
    exact hcont0.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))
  have hint_g : Integrable (fun y : Euc n ↦ δ.partialDerivAlpha K.fn y •
      spatialPartial γ w (x - θ⁻¹ • y) t) :=
    kernel_smul_integrable K δ hcw
  have hint_abs : Integrable (fun y : Euc n ↦ |δ.partialDerivAlpha K.fn y| * spatialNorm n T s w) :=
    (kernel_partialDerivAlpha_integrable K δ).abs.mul_const _
  have hbd_int :
      ‖∫ y : Euc n, δ.partialDerivAlpha K.fn y • spatialPartial γ w (x - θ⁻¹ • y) t‖ ≤
        (∫ y : Euc n, |δ.partialDerivAlpha K.fn y|) * spatialNorm n T s w := by
    calc
      ‖∫ y : Euc n, δ.partialDerivAlpha K.fn y • spatialPartial γ w (x - θ⁻¹ • y) t‖
        ≤ ∫ y : Euc n, ‖δ.partialDerivAlpha K.fn y • spatialPartial γ w (x - θ⁻¹ • y) t‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y : Euc n, |δ.partialDerivAlpha K.fn y| * spatialNorm n T s w := by
            refine integral_mono hint_g.norm hint_abs fun y ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_spatialPartial_le hw hγ_mem _ ht) (abs_nonneg _)
      _ = (∫ y : Euc n, |δ.partialDerivAlpha K.fn y|) * spatialNorm n T s w :=
            integral_mul_const _ _
  have hθ_pow : θ ^ δ.degree ≤ θ ^ ((r : ℝ) - s) := by
    rw [← Real.rpow_natCast θ δ.degree]
    exact Real.rpow_le_rpow_of_exponent_le hθ (by
      have hsub : (δ.degree : ℝ) ≤ ((r - s : ℕ) : ℝ) := Nat.cast_le.mpr hδ_le
      have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - s := Nat.cast_sub hsr
      linarith)
  have hI_le : ∫ y : Euc n, |δ.partialDerivAlpha K.fn y| ≤ C := by
    have hsingle := Finset.single_le_sum
      (f := fun α : MultiIndex n ↦ ∫ y : Euc n, |α.partialDerivAlpha K.fn y|)
      (fun α _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hδ_mem
    dsimp [C]; linarith
  calc
    θ ^ δ.degree * ‖∫ y : Euc n, δ.partialDerivAlpha K.fn y •
        spatialPartial γ w (x - θ⁻¹ • y) t‖
      ≤ θ ^ ((r : ℝ) - s) * ((∫ y : Euc n, |δ.partialDerivAlpha K.fn y|) *
          spatialNorm n T s w) :=
          mul_le_mul hθ_pow hbd_int (norm_nonneg _) (Real.rpow_nonneg hθ_pos.le _)
    _ ≤ θ ^ ((r : ℝ) - s) * (C * spatialNorm n T s w) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hI_le (spatialNorm_nonneg _ _ _ _))
            (Real.rpow_nonneg hθ_pos.le _)
    _ = C * θ ^ ((r : ℝ) - s) * spatialNorm n T s w := by ring

/-- **Smoothing estimate with derivative gain (`GGKTZ_revised.tex:1557`)**:
for integers `0 ≤ s ≤ r` and `0 ≤ σ < 1`,
`|S_θ w|_{r, σ} ≤ C θ^{r + σ - s} |w|_s` for all `θ ≥ 1`. -/
theorem lemma_6_2_smoothing (n Nstar s r : ℕ) (hsr : s ≤ r) (K : SmoothingKernel n Nstar)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T θ : ℝ), 1 ≤ θ → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (w : Euc n → ℝ → F), HasBoundedSpatialDerivs n T s w →
      HasFiniteSpatialHolder n T r σ (smoothOp K θ w) ∧
        spatialHolderNorm n T r σ (smoothOp K θ w) ≤
          C * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w := by
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ := smoothing_integer_gain n Nstar s r hsr K
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := smoothing_integer_gain n Nstar s (r + 1)
    (hsr.trans (Nat.le_succ r)) K
  let A₀ : ℝ := 2 * C₀
  let B₀ : ℝ := (n : ℝ) * C₁
  let H_coeff : ℝ := A₀ ^ (1 - σ) * B₀ ^ σ
  let C : ℝ := C₀ + H_coeff
  have hH_coeff0 : 0 ≤ H_coeff := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _)
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, fun T θ hθ F _ _ _ w hw ↦ ?_⟩
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  obtain ⟨hsm_r, hnorm_r⟩ := hbd₀ T θ hθ w hw
  obtain ⟨hsm_r1, hnorm_r1⟩ := hbd₁ T θ hθ w hw
  by_cases hσ_eq0 : σ = 0
  · subst hσ_eq0
    refine ⟨(hasFiniteSpatialHolder_iff _).mpr ⟨hsm_r, fun hne ↦ absurd rfl hne⟩, ?_⟩
    rw [spatialHolderNorm_zero_exp, add_zero]
    calc
      spatialNorm n T r (smoothOp K θ w) ≤ C₀ * θ ^ ((r : ℝ) - s) * spatialNorm n T s w := hnorm_r
      _ ≤ C * θ ^ ((r : ℝ) - s) * spatialNorm n T s w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hθ_pos.le _))
            (spatialNorm_nonneg _ _ _ _)
  · have hsemi : ∀ α ∈ MultiIndex.degreeLeFinset n r, ∀ x y : Euc n,
        ∀ t ∈ Set.Icc (0 : ℝ) T, x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖ ≤
          (H_coeff * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w) * ‖x - y‖ ^ σ := by
      intro α hα x y t ht _hne _hxy
      have hsub1 :
          ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖ ≤
            (A₀ * spatialNorm n T s w) * θ ^ ((r : ℝ) - s) := by
        calc
          ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖
            ≤ ‖spatialPartial α (smoothOp K θ w) x t‖ +
                ‖spatialPartial α (smoothOp K θ w) y t‖ := norm_sub_le _ _
          _ ≤ spatialNorm n T r (smoothOp K θ w) + spatialNorm n T r (smoothOp K θ w) :=
              add_le_add (norm_spatialPartial_le hsm_r hα x ht)
                (norm_spatialPartial_le hsm_r hα y ht)
          _ = 2 * spatialNorm n T r (smoothOp K θ w) := by ring
          _ ≤ 2 * (C₀ * θ ^ ((r : ℝ) - s) * spatialNorm n T s w) :=
              mul_le_mul_of_nonneg_left hnorm_r zero_le_two
          _ = (A₀ * spatialNorm n T s w) * θ ^ ((r : ℝ) - s) := by dsimp [A₀]; ring
      have hsub2 :
          ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖ ≤
            (B₀ * spatialNorm n T s w * ‖x - y‖) * θ ^ ((r : ℝ) + 1 - s) := by
        have hmvt := hsm_r1.norm_partial_sub_le_mul_norm hα x y ht hnorm_r1
        have hcast1 : (((r + 1 : ℕ) : ℝ) - s) = (r : ℝ) + 1 - s := by push_cast; ring
        rw [hcast1] at hmvt
        calc
          ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖
            ≤ (n : ℝ) * (C₁ * θ ^ ((r : ℝ) + 1 - s) * spatialNorm n T s w) * ‖x - y‖ := hmvt
          _ = (B₀ * spatialNorm n T s w * ‖x - y‖) * θ ^ ((r : ℝ) + 1 - s) := by
              dsimp [B₀]; ring
      have hinterp := rpow_interp_le (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (spatialNorm_nonneg _ _ _ _))
          (Real.rpow_nonneg hθ_pos.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (spatialNorm_nonneg _ _ _ _))
          (norm_nonneg _)) (Real.rpow_nonneg hθ_pos.le _))
        hσ0 hσ1.le hsub1 hsub2
      have hW0 : 0 ≤ spatialNorm n T s w := spatialNorm_nonneg _ _ _ _
      have htheta_eq : (θ ^ ((r : ℝ) - s)) ^ (1 - σ) * (θ ^ ((r : ℝ) + 1 - s)) ^ σ =
          θ ^ ((r : ℝ) + σ - s) := by
        rw [← Real.rpow_mul hθ_pos.le, ← Real.rpow_mul hθ_pos.le, ← Real.rpow_add hθ_pos]
        congr 1; ring
      have hW_eq : (spatialNorm n T s w) ^ (1 - σ) * (spatialNorm n T s w) ^ σ =
          spatialNorm n T s w := by
        by_cases hW : spatialNorm n T s w = 0
        · simp [hW, Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
        · have hWp : 0 < spatialNorm n T s w := lt_of_le_of_ne hW0 (Ne.symm hW)
          rw [← Real.rpow_add hWp, sub_add_cancel, Real.rpow_one]
      calc
        ‖spatialPartial α (smoothOp K θ w) x t - spatialPartial α (smoothOp K θ w) y t‖
          ≤ ((A₀ * spatialNorm n T s w) * θ ^ ((r : ℝ) - s)) ^ (1 - σ) *
              ((B₀ * spatialNorm n T s w * ‖x - y‖) * θ ^ ((r : ℝ) + 1 - s)) ^ σ := hinterp
        _ = (A₀ ^ (1 - σ) * B₀ ^ σ) *
              ((spatialNorm n T s w) ^ (1 - σ) * (spatialNorm n T s w) ^ σ) *
              ((θ ^ ((r : ℝ) - s)) ^ (1 - σ) * (θ ^ ((r : ℝ) + 1 - s)) ^ σ) *
              ‖x - y‖ ^ σ := by
              rw [Real.mul_rpow (mul_nonneg (by positivity) hW0) (Real.rpow_nonneg hθ_pos.le _),
                Real.mul_rpow (by positivity) hW0,
                Real.mul_rpow (mul_nonneg (mul_nonneg (by positivity) hW0) (norm_nonneg _))
                  (Real.rpow_nonneg hθ_pos.le _),
                Real.mul_rpow (mul_nonneg (by positivity) hW0) (norm_nonneg _),
                Real.mul_rpow (by positivity) hW0]
              ring
        _ = (H_coeff * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w) * ‖x - y‖ ^ σ := by
              rw [hW_eq, htheta_eq]; dsimp [H_coeff]; ring
    have hfin : HasFiniteSpatialHolder n T r σ (smoothOp K θ w) :=
      (hasFiniteSpatialHolder_iff _).mpr
        ⟨hsm_r, fun _ ↦ ⟨H_coeff * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w, hsemi⟩⟩
    refine ⟨hfin, ?_⟩
    have hθ_mono : θ ^ ((r : ℝ) - s) ≤ θ ^ ((r : ℝ) + σ - s) :=
      Real.rpow_le_rpow_of_exponent_le hθ (by linarith)
    have hsup_bd : ∀ α ∈ MultiIndex.degreeLeFinset n r, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖spatialPartial α (smoothOp K θ w) x t‖ ≤
          C₀ * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w := fun α hα x t ht ↦ by
      calc
        ‖spatialPartial α (smoothOp K θ w) x t‖ ≤ spatialNorm n T r (smoothOp K θ w) :=
            norm_spatialPartial_le hsm_r hα x ht
        _ ≤ C₀ * θ ^ ((r : ℝ) - s) * spatialNorm n T s w := hnorm_r
        _ ≤ C₀ * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_mono hC₀_pos.le)
              (spatialNorm_nonneg _ _ _ _)
    have hhol := spatialHolderNorm_le hσ_eq0
      (mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hθ_pos.le _))
        (spatialNorm_nonneg _ _ _ _))
      (mul_nonneg (mul_nonneg hH_coeff0 (Real.rpow_nonneg hθ_pos.le _))
        (spatialNorm_nonneg _ _ _ _))
      hsup_bd hsemi
    have hsum_eq : C₀ * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w +
        H_coeff * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w =
        C * θ ^ ((r : ℝ) + σ - s) * spatialNorm n T s w := by
      dsimp [C]; ring
    exact hsum_eq ▸ hhol

/-! ### Vanishing-Moment Approximation Error (`Lemma 6.3`) -/

private lemma taylor_rem_term_integrable {n Nstar k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : SmoothingKernel n Nstar) {θ : ℝ}
    (α : MultiIndex n) (x : Euc n) {g : Euc n → F} (hg_cont : Continuous g) {M : ℝ}
    (_hM0 : 0 ≤ M) (hg_bd : ∀ z : Euc n, ‖g z‖ ≤ M) (c₀ : ℝ) :
    Integrable (fun y : Euc n ↦ K.fn y •
      ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
        ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)) := by
  have hsupp : Function.support (fun y : Euc n ↦ K.fn y •
      ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
        ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)) ⊆
      Metric.closedBall 0 1 := fun y hy ↦
    K.support_subset fun h0 ↦ hy (by dsimp; rw [h0, zero_smul])
  refine integrable_of_continuous_support_closedBall ?_ hsupp
  have hcont_mon : Continuous (fun y : Euc n ↦
      (k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) := by
    refine continuous_const.mul ?_
    have hcd := MultiIndex.contDiff_monomial_euclideanSpace (𝕜 := ℝ)
      (n := ((0 : ℕ) : WithTop ℕ∞)) α
    exact hcd.continuous.comp (continuous_id.const_smul (-θ⁻¹))
  have hcont_int : Continuous (fun y : Euc n ↦
      ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)) := by
    let bound_τ : ℝ → ℝ := fun _ ↦ (1 + |c₀|) * M
    refine intervalIntegral.continuous_of_dominated_interval (bound := bound_τ) ?_ ?_
      intervalIntegrable_const ?_
    · exact fun y ↦
        ((((continuous_const.sub continuous_id).pow (k - 1)).smul
          ((hg_cont.comp (continuous_const.add
            (continuous_id.smul continuous_const))).sub continuous_const))).aestronglyMeasurable
    · refine fun y ↦ ae_of_all _ fun τ hτ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hmem : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hτ
      have hτ_le1 : |(1 - τ) ^ (k - 1)| ≤ 1 := by
        rw [abs_pow]
        have h01 : |1 - τ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hmem.2])]; linarith [hmem.1]
        exact pow_le_one₀ (abs_nonneg _) h01
      have hg_sub : ‖g (x + τ • (-θ⁻¹ • y)) - c₀ • g x‖ ≤ (1 + |c₀|) * M := by
        calc
          ‖g (x + τ • (-θ⁻¹ • y)) - c₀ • g x‖
            ≤ ‖g (x + τ • (-θ⁻¹ • y))‖ + ‖c₀ • g x‖ := norm_sub_le _ _
          _ ≤ M + |c₀| * M := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add (hg_bd _) (mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _))
          _ = (1 + |c₀|) * M := by ring
      calc
        |(1 - τ) ^ (k - 1)| * ‖g (x + τ • (-θ⁻¹ • y)) - c₀ • g x‖
          ≤ 1 * ((1 + |c₀|) * M) :=
              mul_le_mul hτ_le1 hg_sub (norm_nonneg _) zero_le_one
        _ = (1 + |c₀|) * M := one_mul _
    · refine ae_of_all _ fun τ _hτ ↦ ?_
      exact continuous_const.smul ((hg_cont.comp (continuous_const.add
        ((continuous_id.const_smul (-θ⁻¹)).const_smul τ))).sub continuous_const)
  exact (K.smooth 0).continuous.smul (hcont_mon.smul hcont_int)

private lemma taylor_rem_term_norm_le {n Nstar k : ℕ} (hk1 : 1 ≤ k) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : SmoothingKernel n Nstar) {θ : ℝ}
    (hθ_pos : 0 < θ) (α : MultiIndex n) (hα_deg : α.degree = k) (x : Euc n)
    {g : Euc n → F} (hg_cont : Continuous g) {M : ℝ} (hM0 : 0 ≤ M) (hg_bd : ∀ z : Euc n, ‖g z‖ ≤ M)
    (c₀ : ℝ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD_bd : ∀ y ∈ Metric.closedBall (0 : Euc n) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖g (x + τ • (-θ⁻¹ • y)) - c₀ • g x‖ ≤ D) :
    ‖∫ y : Euc n, K.fn y •
        ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
          ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖ ≤
      (∫ y : Euc n, |K.fn y|) * ((α.factorial : ℝ))⁻¹ * θ ^ (-(k : ℝ)) * D := by
  have hint := taylor_rem_term_integrable (k := k) (θ := θ) K α x hg_cont hM0 hg_bd c₀
  have hIk_abs : Integrable (fun y : Euc n ↦ |K.fn y|) := by
    simpa only [MultiIndex.partialDerivAlpha_zero] using
      (kernel_partialDerivAlpha_integrable K 0).abs
  let B_α : ℝ := ((α.factorial : ℝ))⁻¹ * θ ^ (-(k : ℝ)) * D
  have hB0 : 0 ≤ B_α := by positivity
  have hint_b : Integrable (fun y : Euc n ↦ |K.fn y| * B_α) := hIk_abs.mul_const B_α
  calc
    ‖∫ y : Euc n, K.fn y •
        ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
          ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖
      ≤ ∫ y : Euc n, ‖K.fn y •
          ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
            ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : Euc n, |K.fn y| * B_α := by
          refine integral_mono hint.norm hint_b fun y ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
          by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
          · have hy1 : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
            have hmon_bd : |MultiIndex.monomial (-θ⁻¹ • y.ofLp) α| ≤ θ ^ (-(k : ℝ)) := by
              calc
                |MultiIndex.monomial (-θ⁻¹ • y.ofLp) α|
                  ≤ ‖(-θ⁻¹ • y : Euc n)‖ ^ α.degree := monomial_abs_le_norm_pow _ α
                _ ≤ (θ⁻¹) ^ k := by
                    rw [hα_deg, norm_smul, Real.norm_eq_abs, abs_neg,
                      abs_of_pos (inv_pos.mpr hθ_pos)]
                    exact pow_le_pow_left₀ (by positivity)
                      (by simpa only [mul_one] using
                        mul_le_mul_of_nonneg_left hy1 (inv_pos.mpr hθ_pos).le) k
                _ = θ ^ (-(k : ℝ)) := by
                    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hθ_pos.le]
            have hint_τ_bd :
                ‖∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                    (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖ ≤ ((k : ℝ))⁻¹ * D := by
              have hint_norm_bd :
                  IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ (k - 1) * D) volume 0 1 :=
                (((continuous_const.sub continuous_id).pow (k - 1)).mul_const D).intervalIntegrable
                  0 1
              calc
                ‖∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖
                  ≤ ∫ τ in (0 : ℝ)..1, ‖(1 - τ) ^ (k - 1) •
                      (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖ :=
                      intervalIntegral.norm_integral_le_integral_norm zero_le_one
                _ ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) * D := by
                      refine intervalIntegral.integral_mono_on zero_le_one ?_
                        hint_norm_bd fun τ hτ ↦ ?_
                      · have hcont_sub : Continuous (fun τ : ℝ ↦
                            (1 - τ) ^ (k - 1) • (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)) :=
                          ((continuous_const.sub continuous_id).pow (k - 1)).smul
                            ((hg_cont.comp (continuous_const.add
                              (continuous_id.smul continuous_const))).sub continuous_const)
                        exact hcont_sub.norm.intervalIntegrable 0 1
                      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg
                          (by linarith [hτ.2]) _)]
                        exact mul_le_mul_of_nonneg_left (hD_bd y hy τ hτ)
                          (pow_nonneg (by linarith [hτ.2]) _)
                _ = ((k : ℝ))⁻¹ * D := by
                      rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub_pow_eq hk1]
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            calc
              |K.fn y| * (|(k : ℝ) * (α.factorial : ℝ)⁻¹ *
                  MultiIndex.monomial (-θ⁻¹ • y.ofLp) α| *
                  ‖∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                    (g (x + τ • (-θ⁻¹ • y)) - c₀ • g x)‖)
                ≤ |K.fn y| * (((k : ℝ) * ((α.factorial : ℝ))⁻¹ * θ ^ (-(k : ℝ))) *
                    (((k : ℝ))⁻¹ * D)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    refine mul_le_mul ?_ hint_τ_bd (norm_nonneg _) (by positivity)
                    have hfac_pos : (0 : ℝ) < (α.factorial : ℝ)⁻¹ :=
                      inv_pos.mpr (MultiIndex.cast_factorial_pos α)
                    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k),
                      abs_of_pos hfac_pos]
                    exact mul_le_mul_of_nonneg_left hmon_bd (by positivity)
              _ = |K.fn y| * B_α := by
                    dsimp [B_α]
                    calc
                      |K.fn y| * ((k : ℝ) * (α.factorial : ℝ)⁻¹ * θ ^ (-(k : ℝ)) *
                          ((k : ℝ)⁻¹ * D))
                        = |K.fn y| * ((α.factorial : ℝ)⁻¹ * θ ^ (-(k : ℝ)) * D *
                            ((k : ℝ) * (k : ℝ)⁻¹)) := by ring
                      _ = |K.fn y| * ((α.factorial : ℝ)⁻¹ * θ ^ (-(k : ℝ)) * D) := by
                            rw [mul_inv_cancel₀ hk_ne, mul_one]
          · have h0 : K.fn y = 0 := by
              by_contra hnz; exact hy (K.support_subset (Function.mem_support.mpr hnz))
            rw [h0, abs_zero, zero_mul, zero_mul]
    _ = (∫ y : Euc n, |K.fn y|) * ((α.factorial : ℝ))⁻¹ * θ ^ (-(k : ℝ)) * D := by
          rw [integral_mul_const]; dsimp [B_α]; ring

/-- **Smoothing approximation estimate (`GGKTZ_revised.tex:1666`)**:
for integers `0 ≤ s ≤ r`, `0 ≤ σ < 1`, and `r + σ ≤ N_* + 1`,
`|(I - S_θ) w|_s ≤ C θ^{s - r - σ} |w|_{r, σ}` for all `θ ≥ 1`. -/
theorem lemma_6_3_smoothing_approx (n Nstar s r : ℕ) (hsr : s ≤ r)
    (K : SmoothingKernel n Nstar) {σ : ℝ} (hσ0 : 0 ≤ σ) (_hσ1 : σ < 1)
    (hN : (r : ℝ) + σ ≤ (Nstar : ℝ) + 1) :
    ∃ C > 0, ∀ (T θ : ℝ), 1 ≤ θ → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] (w : Euc n → ℝ → F), HasFiniteSpatialHolder n T r σ w →
      HasBoundedSpatialDerivs n T s (fun x t ↦ w x t - smoothOp K θ w x t) ∧
        spatialNorm n T s (fun x t ↦ w x t - smoothOp K θ w x t) ≤
          C * θ ^ ((s : ℝ) - r - σ) * spatialHolderNorm n T r σ w := by
  let Ik : ℝ := ∫ y : Euc n, |K.fn y|
  have hIk_ge1 : 1 ≤ Ik := kernel_norm_ge_one K
  have hIk0 : 0 ≤ Ik := zero_le_one.trans hIk_ge1
  let C_sum : ℝ := ∑ k ∈ Finset.range (r + 1),
    ∑ α ∈ MultiIndex.degreeEqFinset n k, ((α.factorial : ℝ))⁻¹
  have hCsum0 : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity
  let C : ℝ := 2 * Ik * (1 + C_sum) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun T θ hθ F _ _ _ w hw ↦ ?_⟩
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hw_r : HasBoundedSpatialDerivs n T r w := ((hasFiniteSpatialHolder_iff _).mp hw).1
  have hw_s : HasBoundedSpatialDerivs n T s w := hw_r.mono hsr
  have hw0 : HasBoundedSpatialDerivs n T 0 w := hw_r.mono (Nat.zero_le r)
  have hsm_s : HasBoundedSpatialDerivs n T s (smoothOp K θ w) :=
    hasBoundedSpatialDerivs_smoothOp K hθ_pos hw0 s
  have hdiff_s : HasBoundedSpatialDerivs n T s (fun x t ↦ w x t - smoothOp K θ w x t) :=
    hw_s.sub hsm_s
  refine ⟨hdiff_s, spatialNorm_le (mul_nonneg (mul_nonneg hC_pos.le
    (Real.rpow_nonneg hθ_pos.le _)) (spatialHolderNorm_nonneg _ _ _ _ _)) fun β hβ x t ht ↦ ?_⟩
  have hβ_le : β.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw_r).1 t ht
  have hsm_x := ((hasBoundedSpatialDerivs_iff _).mp hsm_s).1 t ht
  have hsub_pt : spatialPartial β (fun z τ ↦ w z τ - smoothOp K θ w z τ) x t =
      spatialPartial β w x t - spatialPartial β (smoothOp K θ w) x t :=
    spatialPartial_sub β
      ((hw_x.of_le (Nat.cast_le.mpr (hβ_le.trans hsr))).contDiffAt)
      ((hsm_x.of_le (Nat.cast_le.mpr hβ_le)).contDiffAt)
  let v : Euc n → F := fun z ↦ spatialPartial β w z t
  have hv_cd : ContDiff ℝ ((r - β.degree : ℕ) : WithTop ℕ∞) v := by
    dsimp only [v]
    rw [funext fun z ↦ spatialPartial_def β w z t]
    exact MultiIndex.ContDiff.partialDerivAlpha hw_x β
      (by exact_mod_cast (Nat.sub_add_cancel (hβ_le.trans hsr)).le)
  have hsm_val : spatialPartial β (smoothOp K θ w) x t =
      ∫ y : Euc n, K.fn y • v (x - θ⁻¹ • y) := by
    obtain ⟨δ, γ, hsplit, hγdeg, hval⟩ := spatialPartial_smoothOp_split K hθ_pos hw_r β ht
    have hγ_eq : γ.degree = β.degree := by rw [hγdeg, min_eq_left (hβ_le.trans hsr)]
    have hsum : δ.degree + γ.degree = β.degree := by rw [hsplit, degree_add_eq]
    have hδ0 : δ = 0 := multiIndex_eq_zero_of_degree_eq_zero (by omega)
    subst hδ0
    rw [zero_add] at hsplit
    subst hsplit
    simpa only [MultiIndex.degree_zero, pow_zero, one_smul,
      MultiIndex.partialDerivAlpha_zero] using hval x
  have hK_int0 : Integrable K.fn := by
    simpa only [MultiIndex.partialDerivAlpha_zero] using kernel_partialDerivAlpha_integrable K 0
  have hint_const : ∫ y : Euc n, K.fn y • v x = v x := by
    rw [integral_smul_const, K.integral_eq_one, one_smul]
  have hint_shift : Integrable (fun y : Euc n ↦ K.fn y • v (x - θ⁻¹ • y)) := by
    have hv_cont : Continuous v := contDiff_zero.mp (hv_cd.of_le (by simp))
    have hcont : Continuous (fun y : Euc n ↦ v (x - θ⁻¹ • y)) :=
      hv_cont.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))
    simpa only [MultiIndex.partialDerivAlpha_zero] using kernel_smul_integrable K 0 hcont
  have hrepr : spatialPartial β (fun z τ ↦ w z τ - smoothOp K θ w z τ) x t =
      - ∫ y : Euc n, K.fn y • (v (x + (-θ⁻¹ • y)) - v x) := by
    rw [hsub_pt, hsm_val]
    change v x - ∫ y : Euc n, K.fn y • v (x - θ⁻¹ • y) = _
    calc
      v x - ∫ y : Euc n, K.fn y • v (x - θ⁻¹ • y)
        = (∫ y : Euc n, K.fn y • v x) - ∫ y : Euc n, K.fn y • v (x - θ⁻¹ • y) := by
          rw [hint_const]
      _ = ∫ y : Euc n, (K.fn y • v x - K.fn y • v (x - θ⁻¹ • y)) :=
          (integral_sub (hK_int0.smul_const (v x)) hint_shift).symm
      _ = ∫ y : Euc n, -(K.fn y • (v (x + -θ⁻¹ • y) - v x)) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          have hpt : x - θ⁻¹ • y = x + (-θ⁻¹ • y) := by rw [sub_eq_add_neg, neg_smul]
          rw [hpt, ← smul_neg, neg_sub, smul_sub]
      _ = -∫ y : Euc n, K.fn y • (v (x + -θ⁻¹ • y) - v x) := integral_neg _
  rw [hrepr, norm_neg]
  let k : ℕ := r - β.degree
  have hθ_pow_mono : θ ^ (-((k : ℝ) + σ)) ≤ θ ^ ((s : ℝ) - r - σ) := by
    refine Real.rpow_le_rpow_of_exponent_le hθ ?_
    have hk_eq : (k : ℝ) = (r : ℝ) - β.degree := Nat.cast_sub (hβ_le.trans hsr)
    have hβ_real : (β.degree : ℝ) ≤ s := Nat.cast_le.mpr hβ_le
    linarith
  have hW0 : 0 ≤ spatialHolderNorm n T r σ w := spatialHolderNorm_nonneg _ _ _ _ _
  have hIk_abs : Integrable (fun y : Euc n ↦ |K.fn y|) := by
    simpa only [MultiIndex.partialDerivAlpha_zero] using
      (kernel_partialDerivAlpha_integrable K 0).abs
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hβ_r : β.degree = r := by omega
    have hβ_mem_r : β ∈ MultiIndex.degreeLeFinset n r :=
      MultiIndex.mem_degreeLeFinset_iff.mpr (by omega)
    have hint_shift_add : Integrable (fun y : Euc n ↦ K.fn y • v (x + -θ⁻¹ • y)) :=
      hint_shift.congr (ae_of_all _ fun y ↦ by dsimp only; rw [sub_eq_add_neg, neg_smul])
    have hint_diff : Integrable (fun y : Euc n ↦ K.fn y • (v (x + (-θ⁻¹ • y)) - v x)) :=
      (hint_shift_add.sub (hK_int0.smul_const (v x))).congr
        (ae_of_all _ fun y ↦ by dsimp only; rw [Pi.sub_apply, ← smul_sub])
    have hint_bd :
        Integrable (fun y : Euc n ↦ |K.fn y| * (2 * spatialHolderNorm n T r σ w * θ ^ (-σ))) :=
      hIk_abs.mul_const _
    have hnorm_sub : ‖∫ y : Euc n, K.fn y • (v (x + (-θ⁻¹ • y)) - v x)‖ ≤
        2 * Ik * θ ^ (-σ) * spatialHolderNorm n T r σ w := by
      calc
        ‖∫ y : Euc n, K.fn y • (v (x + (-θ⁻¹ • y)) - v x)‖
          ≤ ∫ y : Euc n, ‖K.fn y • (v (x + (-θ⁻¹ • y)) - v x)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ y : Euc n, |K.fn y| * (2 * spatialHolderNorm n T r σ w * θ ^ (-σ)) := by
              refine integral_mono hint_diff.norm hint_bd fun y ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
              · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hy1 : ‖y‖ ≤ 1 := by
                  simpa only [Metric.mem_closedBall, dist_zero_right] using hy
                have hq : ‖(-θ⁻¹ • y : Euc n)‖ ≤ θ⁻¹ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hθ_pos)]
                  simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 (inv_pos.mpr hθ_pos).le
                have hqr : ‖(-θ⁻¹ • y : Euc n)‖ ^ σ ≤ θ ^ (-σ) := by
                  rw [Real.rpow_neg hθ_pos.le, ← Real.inv_rpow hθ_pos.le]
                  exact Real.rpow_le_rpow (norm_nonneg _) hq hσ0
                have hpt := norm_partial_sub_le_mul_rpow hw hσ0 hβ_mem_r (x + (-θ⁻¹ • y)) x ht
                have hdiff_pt : (x + (-θ⁻¹ • y)) - x = -θ⁻¹ • y := by abel
                rw [hdiff_pt] at hpt
                exact hpt.trans (mul_le_mul_of_nonneg_left hqr (by positivity))
              · have h0 : K.fn y = 0 := by
                  by_contra hnz; exact hy (K.support_subset (Function.mem_support.mpr hnz))
                simp [h0]
        _ = 2 * Ik * θ ^ (-σ) * spatialHolderNorm n T r σ w := by
              rw [integral_mul_const]; dsimp [Ik]; ring
    have hk0' : θ ^ (-σ) ≤ θ ^ ((s : ℝ) - r - σ) := by
      simpa only [hk0, Nat.cast_zero, zero_add] using hθ_pow_mono
    have h2Ik : 2 * Ik ≤ C := by
      have hprod : 0 ≤ 2 * Ik * C_sum := mul_nonneg (by positivity) hCsum0
      dsimp [C]; linarith
    exact hnorm_sub.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h2Ik hk0' (Real.rpow_nonneg hθ_pos.le _) hC_pos.le) hW0)
  · have htaylor : ∀ y : Euc n,
        v (x + (-θ⁻¹ • y)) - v x =
          (∑ α ∈ (MultiIndex.degreeLeFinset n k).filter (fun α : MultiIndex n ↦ 1 ≤ α.degree),
            ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              α.partialDerivAlpha v x) +
          ∑ α ∈ MultiIndex.degreeEqFinset n k,
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) - α.partialDerivAlpha v x) :=
      fun y ↦ MultiIndex.taylor_integral_multiIndex hk1 (fun _ _ ↦ hv_cd.contDiffAt)
    have hα_deriv_eq : ∀ α : MultiIndex n, α.degree ≤ k → ∀ z : Euc n,
        α.partialDerivAlpha v z = spatialPartial (α + β) w z t := fun α hα z ↦ by
      rw [spatialPartial_def]
      dsimp only [v]
      rw [funext fun u ↦ spatialPartial_def β w u t]
      exact (partialDerivAlpha_add_multi α.degree α β rfl
        (hw_x.of_le (Nat.cast_le.mpr (by omega))) z).symm
    have hα_bd : ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ z : Euc n,
        ‖α.partialDerivAlpha v z‖ ≤ spatialNorm n T r w := fun α hα z ↦ by
      have hα_le := MultiIndex.mem_degreeLeFinset_iff.mp hα
      rw [hα_deriv_eq α hα_le z]
      exact norm_spatialPartial_le hw_r
        (MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_add_eq]; omega)) z ht
    have hα_cont : ∀ α ∈ MultiIndex.degreeLeFinset n k, Continuous (α.partialDerivAlpha v) := by
      intro α hα
      have hα_le := MultiIndex.mem_degreeLeFinset_iff.mp hα
      exact contDiff_zero.mp (MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞))
        hv_cd α (by simp only [zero_add]; exact_mod_cast hα_le))
    have hT_int_zero : ∀ α : MultiIndex n, 1 ≤ α.degree → α.degree ≤ Nstar →
        ∫ y : Euc n, K.fn y • ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
          α.partialDerivAlpha v x = 0 := fun α h1 hN_le ↦ by
      have hrew : (fun y : Euc n ↦ K.fn y • ((α.factorial : ℝ)⁻¹ *
          MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) • α.partialDerivAlpha v x) =
          fun y ↦ ((α.factorial : ℝ)⁻¹ * (-θ⁻¹) ^ α.degree) •
            ((MultiIndex.monomial y.ofLp α * K.fn y) • α.partialDerivAlpha v x) := by
        ext y; rw [MultiIndex.monomial_smul, smul_smul, smul_smul]; congr 1; ring
      rw [hrew, integral_smul, integral_smul_const, K.vanishing_moments α h1 hN_le, zero_smul,
        smul_zero]
    have hT_term_int : ∀ α : MultiIndex n,
        Integrable (fun y : Euc n ↦
          K.fn y • ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
            α.partialDerivAlpha v x) := fun α ↦ by
      have hcont : Continuous (fun y : Euc n ↦
          ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
            α.partialDerivAlpha v x) :=
        (continuous_const.mul ((MultiIndex.contDiff_monomial_euclideanSpace (𝕜 := ℝ)
          (n := ((0 : ℕ) : WithTop ℕ∞)) α).continuous.comp
            (continuous_id.const_smul (-θ⁻¹)))).smul continuous_const
      have hsupp : Function.support (fun y : Euc n ↦
          K.fn y • ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
            α.partialDerivAlpha v x) ⊆ Metric.closedBall 0 1 := fun y hy ↦
        K.support_subset fun h0 ↦ hy (by dsimp; rw [h0, zero_smul])
      exact integrable_of_continuous_support_closedBall ((K.smooth 0).continuous.smul hcont) hsupp
    by_cases hσ_pos : 0 < σ
    · have hr_le_N : r ≤ Nstar := by
        have hlt : (r : ℝ) < (Nstar : ℝ) + 1 := by linarith
        have hlt_nat : r < Nstar + 1 := by exact_mod_cast hlt
        omega
      let S_T := (MultiIndex.degreeLeFinset n k).filter (fun α : MultiIndex n ↦ 1 ≤ α.degree)
      have hrem_int : ∀ α ∈ MultiIndex.degreeEqFinset n k,
          Integrable (fun y : Euc n ↦ K.fn y •
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                  (1 : ℝ) • α.partialDerivAlpha v x)) :=
        fun α hα ↦ by
          have hα_mem := MultiIndex.mem_degreeLeFinset_iff.mpr
            (MultiIndex.mem_degreeEqFinset_iff.mp hα).le
          exact taylor_rem_term_integrable (k := k) (θ := θ) K α x (hα_cont α hα_mem)
            (spatialNorm_nonneg _ _ _ _) (fun z ↦ hα_bd α hα_mem z) 1
      have hsplit_int :
          (∫ y : Euc n, K.fn y • (v (x + (-θ⁻¹ • y)) - v x)) =
            ∑ α ∈ MultiIndex.degreeEqFinset n k, ∫ y : Euc n, K.fn y •
              ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                  (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                    (1 : ℝ) • α.partialDerivAlpha v x) := by
        have hrew : (fun y : Euc n ↦ K.fn y • (v (x + (-θ⁻¹ • y)) - v x)) =
            fun y ↦ (∑ α ∈ S_T, K.fn y • ((α.factorial : ℝ)⁻¹ *
                MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) • α.partialDerivAlpha v x) +
              ∑ α ∈ MultiIndex.degreeEqFinset n k, K.fn y •
                ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                  ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                    (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                      (1 : ℝ) • α.partialDerivAlpha v x) := by
          ext y
          simp only [one_smul]
          rw [htaylor y, smul_add, Finset.smul_sum, Finset.smul_sum]
        rw [hrew, integral_add (integrable_sum _ _ fun α _ ↦ hT_term_int α)
          (integrable_sum _ _ hrem_int),
          MeasureTheory.integral_finsetSum S_T (fun α _ ↦ hT_term_int α),
          MeasureTheory.integral_finsetSum _ hrem_int]
        have hT0 : ∑ α ∈ S_T, ∫ y : Euc n, K.fn y • ((α.factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) • α.partialDerivAlpha v x = 0 :=
          Finset.sum_eq_zero fun α hα ↦ by
            have hmem := Finset.mem_filter.mp hα
            exact hT_int_zero α hmem.2 ((MultiIndex.mem_degreeLeFinset_iff.mp hmem.1).trans
              (by omega))
        rw [hT0, zero_add]
      rw [hsplit_int]
      have hterm_bd : ∀ α ∈ MultiIndex.degreeEqFinset n k,
          ‖∫ y : Euc n, K.fn y •
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                  (1 : ℝ) • α.partialDerivAlpha v x)‖ ≤
            Ik * ((α.factorial : ℝ))⁻¹ * θ ^ (-((k : ℝ) + σ)) *
              (2 * spatialHolderNorm n T r σ w) := fun α hα ↦ by
        have hα_deg := MultiIndex.mem_degreeEqFinset_iff.mp hα
        have hα_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hα_deg.le
        have hbd_main := taylor_rem_term_norm_le hk1 K hθ_pos α hα_deg x (hα_cont α hα_mem)
          (spatialNorm_nonneg _ _ _ _) (fun z ↦ hα_bd α hα_mem z) 1
          (D := 2 * spatialHolderNorm n T r σ w * θ ^ (-σ)) (by positivity)
          fun y hy τ hτ ↦ by
            have hy1 : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
            simp only [one_smul]
            rw [hα_deriv_eq α hα_deg.le _, hα_deriv_eq α hα_deg.le _]
            have hαβ_mem : α + β ∈ MultiIndex.degreeLeFinset n r :=
              MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_add_eq]; omega)
            have hpt := norm_partial_sub_le_mul_rpow hw hσ0 hαβ_mem (x + τ • (-θ⁻¹ • y)) x ht
            have hdiff_pt : (x + τ • (-θ⁻¹ • y)) - x = τ • (-θ⁻¹ • y) := by abel
            rw [hdiff_pt] at hpt
            have hstep : ‖τ • (-θ⁻¹ • y)‖ ≤ θ⁻¹ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1, norm_smul, Real.norm_eq_abs,
                abs_neg, abs_of_pos (inv_pos.mpr hθ_pos)]
              calc
                τ * (θ⁻¹ * ‖y‖) ≤ 1 * (θ⁻¹ * 1) := mul_le_mul hτ.2
                    (mul_le_mul_of_nonneg_left hy1 (inv_pos.mpr hθ_pos).le) (by positivity)
                    zero_le_one
                _ = θ⁻¹ := by ring
            have hrpow : ‖τ • (-θ⁻¹ • y)‖ ^ σ ≤ θ ^ (-σ) := by
              rw [Real.rpow_neg hθ_pos.le, ← Real.inv_rpow hθ_pos.le]
              exact Real.rpow_le_rpow (norm_nonneg _) hstep hσ0
            exact hpt.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
        have hpow_add : θ ^ (-(k : ℝ)) * θ ^ (-σ) = θ ^ (-((k : ℝ) + σ)) := by
          rw [← Real.rpow_add hθ_pos]; congr 1; ring
        refine hbd_main.trans_eq ?_
        dsimp [Ik]
        calc
          (∫ y : Euc n, |K.fn y|) * (α.factorial : ℝ)⁻¹ * θ ^ (-(k : ℝ)) *
              (2 * spatialHolderNorm n T r σ w * θ ^ (-σ))
            = (∫ y : Euc n, |K.fn y|) * (α.factorial : ℝ)⁻¹ *
                (θ ^ (-(k : ℝ)) * θ ^ (-σ)) * (2 * spatialHolderNorm n T r σ w) := by ring
          _ = (∫ y : Euc n, |K.fn y|) * (α.factorial : ℝ)⁻¹ *
                θ ^ (-((k : ℝ) + σ)) * (2 * spatialHolderNorm n T r σ w) := by rw [hpow_add]
      have hC_ge : (∑ α ∈ MultiIndex.degreeEqFinset n k, 2 * Ik * ((α.factorial : ℝ))⁻¹) ≤ C := by
        have hk_mem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
        have hsub_sum := Finset.single_le_sum (f := fun j : ℕ ↦
          ∑ α ∈ MultiIndex.degreeEqFinset n j, ((α.factorial : ℝ))⁻¹)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hk_mem
        rw [← Finset.mul_sum]
        have h2Ik : 2 * Ik * (∑ α ∈ MultiIndex.degreeEqFinset n k, ((α.factorial : ℝ))⁻¹) ≤
            2 * Ik * C_sum := mul_le_mul_of_nonneg_left hsub_sum (by positivity)
        dsimp [C]; linarith [hIk_ge1]
      calc
        ‖∑ α ∈ MultiIndex.degreeEqFinset n k, ∫ y : Euc n, K.fn y •
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                  (1 : ℝ) • α.partialDerivAlpha v x)‖
          ≤ ∑ α ∈ MultiIndex.degreeEqFinset n k, ‖∫ y : Euc n, K.fn y •
              ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                  (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                    (1 : ℝ) • α.partialDerivAlpha v x)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ α ∈ MultiIndex.degreeEqFinset n k, Ik * ((α.factorial : ℝ))⁻¹ *
              θ ^ (-((k : ℝ) + σ)) * (2 * spatialHolderNorm n T r σ w) :=
              Finset.sum_le_sum fun α hα ↦ hterm_bd α hα
        _ = (∑ α ∈ MultiIndex.degreeEqFinset n k, 2 * Ik * ((α.factorial : ℝ))⁻¹) *
              θ ^ (-((k : ℝ) + σ)) * spatialHolderNorm n T r σ w := by
              have hfac : ∀ α : MultiIndex n, Ik * ((α.factorial : ℝ))⁻¹ *
                  θ ^ (-((k : ℝ) + σ)) * (2 * spatialHolderNorm n T r σ w) =
                  (2 * Ik * ((α.factorial : ℝ))⁻¹) *
                    (θ ^ (-((k : ℝ) + σ)) * spatialHolderNorm n T r σ w) := fun _ ↦ by ring
              simp_rw [hfac, ← Finset.sum_mul]
              ring
        _ ≤ C * θ ^ ((s : ℝ) - r - σ) * spatialHolderNorm n T r σ w :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hC_ge hθ_pow_mono (Real.rpow_nonneg hθ_pos.le _) hC_pos.le) hW0
    · have hσ_eq0 : σ = 0 := le_antisymm (not_lt.mp hσ_pos) hσ0
      subst hσ_eq0
      have hr_le_N1 : r - 1 ≤ Nstar := by
        have hle_real : (r : ℝ) ≤ (Nstar : ℝ) + 1 := by linarith
        have hle_nat : r ≤ Nstar + 1 := by exact_mod_cast hle_real
        omega
      let S_strict := (MultiIndex.degreeLeFinset n (k - 1)).filter
        (fun α : MultiIndex n ↦ 1 ≤ α.degree)
      have hT_split : ∀ y : Euc n,
          v (x + (-θ⁻¹ • y)) - v x =
            (∑ α ∈ S_strict,
              ((α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                α.partialDerivAlpha v x) +
            ∑ α ∈ MultiIndex.degreeEqFinset n k,
              ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                  (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                    (0 : ℝ) • α.partialDerivAlpha v x) := fun y ↦ by
        have hty := htaylor y
        have hfilter_split :
            (MultiIndex.degreeLeFinset n k).filter (fun α : MultiIndex n ↦ 1 ≤ α.degree) =
              S_strict ∪ MultiIndex.degreeEqFinset n k := by
          ext α
          simp only [S_strict, Finset.mem_filter, Finset.mem_union,
            MultiIndex.mem_degreeLeFinset_iff, MultiIndex.mem_degreeEqFinset_iff]
          constructor
          · rintro ⟨hle, h1⟩
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact Or.inl ⟨by omega, h1⟩
            · exact Or.inr heq
          · rintro (⟨hle, h1⟩ | heq)
            · exact ⟨by omega, h1⟩
            · exact ⟨heq.le, by omega⟩
        have hdisj : Disjoint S_strict (MultiIndex.degreeEqFinset n k) := by
          rw [Finset.disjoint_left]
          intro α hα1 hα2
          simp only [S_strict, Finset.mem_filter, MultiIndex.mem_degreeLeFinset_iff] at hα1
          simp only [MultiIndex.mem_degreeEqFinset_iff] at hα2
          omega
        rw [hfilter_split, Finset.sum_union hdisj] at hty
        rw [hty, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hα_deg := MultiIndex.mem_degreeEqFinset_iff.mp hα
        have hα_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hα_deg.le
        have hsub_int : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
            (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) - α.partialDerivAlpha v x) =
            (∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) • α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y))) -
              ((k : ℝ))⁻¹ • α.partialDerivAlpha v x := by
          have hint1 : IntervalIntegrable (fun τ : ℝ ↦
              (1 - τ) ^ (k - 1) • α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y))) volume 0 1 :=
            (((continuous_const.sub continuous_id).pow (k - 1)).smul
              ((hα_cont α hα_mem).comp (continuous_const.add
                (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
          have hint2 : IntervalIntegrable (fun τ : ℝ ↦
              (1 - τ) ^ (k - 1) • α.partialDerivAlpha v x) volume 0 1 :=
            (((continuous_const.sub continuous_id).pow (k - 1)).smul
              continuous_const).intervalIntegrable 0 1
          have hrew : (fun τ : ℝ ↦ (1 - τ) ^ (k - 1) •
              (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) - α.partialDerivAlpha v x)) =
              fun τ ↦ (1 - τ) ^ (k - 1) • α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                (1 - τ) ^ (k - 1) • α.partialDerivAlpha v x := funext fun _ ↦ smul_sub _ _ _
          rw [hrew, intervalIntegral.integral_sub hint1 hint2,
            intervalIntegral.integral_smul_const, intervalIntegral_one_sub_pow_eq hk1]
        rw [hsub_int, smul_sub, smul_smul]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcancel : (k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α *
            ((k : ℝ))⁻¹ = (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α := by
          field_simp [hk_ne]
        rw [hcancel]
        simp only [zero_smul, sub_zero]
        abel
      have hrem_int2 : ∀ α ∈ MultiIndex.degreeEqFinset n k,
          Integrable (fun y : Euc n ↦ K.fn y •
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                  (0 : ℝ) • α.partialDerivAlpha v x)) := fun α hα ↦ by
        have hα_mem := MultiIndex.mem_degreeLeFinset_iff.mpr
          (MultiIndex.mem_degreeEqFinset_iff.mp hα).le
        exact taylor_rem_term_integrable (k := k) (θ := θ) K α x (hα_cont α hα_mem)
          (spatialNorm_nonneg _ _ _ _) (fun z ↦ hα_bd α hα_mem z) 0
      have hsplit_int2 :
          (∫ y : Euc n, K.fn y • (v (x + (-θ⁻¹ • y)) - v x)) =
            ∑ α ∈ MultiIndex.degreeEqFinset n k, ∫ y : Euc n, K.fn y •
              ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                  (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                    (0 : ℝ) • α.partialDerivAlpha v x) := by
        have hrew : (fun y : Euc n ↦ K.fn y • (v (x + (-θ⁻¹ • y)) - v x)) =
            fun y ↦ (∑ α ∈ S_strict, K.fn y • ((α.factorial : ℝ)⁻¹ *
                MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) • α.partialDerivAlpha v x) +
              ∑ α ∈ MultiIndex.degreeEqFinset n k, K.fn y •
                ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                  ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                    (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                      (0 : ℝ) • α.partialDerivAlpha v x) := by
          ext y
          rw [hT_split y, smul_add, Finset.smul_sum, Finset.smul_sum]
        rw [hrew, integral_add (integrable_sum _ _ fun α _ ↦ hT_term_int α)
          (integrable_sum _ _ hrem_int2),
          MeasureTheory.integral_finsetSum S_strict (fun α _ ↦ hT_term_int α),
          MeasureTheory.integral_finsetSum _ hrem_int2]
        have hT0 : ∑ α ∈ S_strict, ∫ y : Euc n, K.fn y • ((α.factorial : ℝ)⁻¹ *
            MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) • α.partialDerivAlpha v x = 0 :=
          Finset.sum_eq_zero fun α hα ↦ by
            have hmem := Finset.mem_filter.mp hα
            exact hT_int_zero α hmem.2 ((MultiIndex.mem_degreeLeFinset_iff.mp hmem.1).trans
              (by omega))
        rw [hT0, zero_add]
      rw [hsplit_int2]
      have hterm_bd2 : ∀ α ∈ MultiIndex.degreeEqFinset n k,
          ‖∫ y : Euc n, K.fn y •
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                  (0 : ℝ) • α.partialDerivAlpha v x)‖ ≤
            Ik * ((α.factorial : ℝ))⁻¹ * θ ^ (-(k : ℝ)) * spatialHolderNorm n T r 0 w := by
        intro α hα
        have hα_deg := MultiIndex.mem_degreeEqFinset_iff.mp hα
        have hα_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hα_deg.le
        have hbd_main := taylor_rem_term_norm_le hk1 K hθ_pos α hα_deg x (hα_cont α hα_mem)
          (spatialNorm_nonneg _ _ _ _) (fun z ↦ hα_bd α hα_mem z) 0
          (D := spatialNorm n T r w) (spatialNorm_nonneg _ _ _ _) fun y _ τ _ ↦ by
            simp only [zero_smul, sub_zero]
            exact hα_bd α hα_mem _
        dsimp only [Ik]
        rw [spatialHolderNorm_zero_exp]
        exact hbd_main
      have hC_ge2 : (∑ α ∈ MultiIndex.degreeEqFinset n k, Ik * ((α.factorial : ℝ))⁻¹) ≤ C := by
        have hk_mem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
        have hsub_sum := Finset.single_le_sum (f := fun j : ℕ ↦
          ∑ α ∈ MultiIndex.degreeEqFinset n j, ((α.factorial : ℝ))⁻¹)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hk_mem
        rw [← Finset.mul_sum]
        have h1 : Ik * (∑ α ∈ MultiIndex.degreeEqFinset n k, ((α.factorial : ℝ))⁻¹) ≤
            Ik * C_sum := mul_le_mul_of_nonneg_left hsub_sum hIk0
        dsimp [C]; linarith [hIk_ge1]
      have hk_pow0 : θ ^ (-(k : ℝ)) ≤ θ ^ ((s : ℝ) - r - 0) := by
        simpa only [add_zero, sub_zero] using hθ_pow_mono
      calc
        ‖∑ α ∈ MultiIndex.degreeEqFinset n k, ∫ y : Euc n, K.fn y •
            ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
              ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                  (0 : ℝ) • α.partialDerivAlpha v x)‖
          ≤ ∑ α ∈ MultiIndex.degreeEqFinset n k, ‖∫ y : Euc n, K.fn y •
              ((k : ℝ) * (α.factorial : ℝ)⁻¹ * MultiIndex.monomial (-θ⁻¹ • y.ofLp) α) •
                ∫ τ in (0 : ℝ)..1, (1 - τ) ^ (k - 1) •
                  (α.partialDerivAlpha v (x + τ • (-θ⁻¹ • y)) -
                    (0 : ℝ) • α.partialDerivAlpha v x)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ α ∈ MultiIndex.degreeEqFinset n k, Ik * ((α.factorial : ℝ))⁻¹ *
              θ ^ (-(k : ℝ)) * spatialHolderNorm n T r 0 w :=
              Finset.sum_le_sum fun α hα ↦ hterm_bd2 α hα
        _ = (∑ α ∈ MultiIndex.degreeEqFinset n k, Ik * ((α.factorial : ℝ))⁻¹) *
              θ ^ (-(k : ℝ)) * spatialHolderNorm n T r 0 w := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ C * θ ^ ((s : ℝ) - r - 0) * spatialHolderNorm n T r 0 w :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hC_ge2 hk_pow0 (Real.rpow_nonneg hθ_pos.le _) hC_pos.le)
                (spatialHolderNorm_nonneg _ _ _ _ _)

/-- Zero-order approximation error for a nonnegative mollifier `φ`:
`|S_{η⁻¹} w - w|_0 ≤ n * η * |w|_1`. -/
theorem nonnegMollifier_approx_zero {n : ℕ} (φ : NonnegMollifier n) {η : ℝ} (hη : 0 < η)
    {T : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w : Euc n → ℝ → F} (hw : HasBoundedSpatialDerivs n T 1 w) :
    HasBoundedSpatialDerivs n T 0 (fun x t ↦ smoothOp φ.toSmoothingKernel η⁻¹ w x t - w x t) ∧
      spatialNorm n T 0 (fun x t ↦ smoothOp φ.toSmoothingKernel η⁻¹ w x t - w x t) ≤
        (n : ℝ) * η * spatialNorm n T 1 w := by
  have hθ_pos : 0 < η⁻¹ := inv_pos.mpr hη
  have hw0 : HasBoundedSpatialDerivs n T 0 w := hw.mono (Nat.zero_le 1)
  have hsm0 : HasBoundedSpatialDerivs n T 0 (smoothOp φ.toSmoothingKernel η⁻¹ w) :=
    hasBoundedSpatialDerivs_smoothOp φ.toSmoothingKernel hθ_pos hw0 0
  refine ⟨hsm0.sub hw0, spatialNorm_le (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hη.le)
    (spatialNorm_nonneg _ _ _ _)) fun α hα x t ht ↦ ?_⟩
  have hα0 : α = 0 := multiIndex_eq_zero_of_degree_eq_zero
    (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
  subst hα0
  rw [spatialPartial_zero]
  have hK_int0 : Integrable φ.fn := by
    simpa only [MultiIndex.partialDerivAlpha_zero, NonnegMollifier.toSmoothingKernel_fn] using
      kernel_partialDerivAlpha_integrable φ.toSmoothingKernel 0
  have hint_const : ∫ y : Euc n, φ.fn y • w x t = w x t := by
    rw [integral_smul_const, φ.integral_eq_one, one_smul]
  have hcw : Continuous (fun y : Euc n ↦ w (x - (η⁻¹)⁻¹ • y) t) := by
    have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw0).1 t ht
    rw [Nat.cast_zero, contDiff_zero] at hw_x
    exact hw_x.comp (continuous_const.sub (continuous_id.const_smul (η⁻¹)⁻¹))
  have hint_shift : Integrable (fun y : Euc n ↦ φ.fn y • w (x - (η⁻¹)⁻¹ • y) t) := by
    simpa only [MultiIndex.partialDerivAlpha_zero, NonnegMollifier.toSmoothingKernel_fn] using
      kernel_smul_integrable φ.toSmoothingKernel 0 hcw
  have hdiff_eq : smoothOp φ.toSmoothingKernel η⁻¹ w x t - w x t =
      ∫ y : Euc n, φ.fn y • (w (x - η • y) t - w x t) := by
    rw [smoothOp_def, NonnegMollifier.toSmoothingKernel_fn]
    conv_lhs => rw [← hint_const, ← integral_sub hint_shift (hK_int0.smul_const (w x t))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [inv_inv, ← smul_sub]
  rw [hdiff_eq]
  have hint_sub : Integrable (fun y : Euc n ↦ φ.fn y • (w (x - η • y) t - w x t)) := by
    have hcongr := hint_shift.sub (hK_int0.smul_const (w x t))
    refine hcongr.congr (ae_of_all _ fun y ↦ ?_)
    dsimp; rw [inv_inv, ← smul_sub]
  have hint_bd : Integrable (fun y : Euc n ↦ φ.fn y * ((n : ℝ) * η * spatialNorm n T 1 w)) :=
    hK_int0.mul_const _
  calc
    ‖∫ y : Euc n, φ.fn y • (w (x - η • y) t - w x t)‖
      ≤ ∫ y : Euc n, ‖φ.fn y • (w (x - η • y) t - w x t)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y : Euc n, φ.fn y * ((n : ℝ) * η * spatialNorm n T 1 w) := by
          refine integral_mono hint_sub.norm hint_bd fun y ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg y)]
          by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
          · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg y)
            have hy1 : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
            have hmvt := hw.norm_partial_sub_le_mul_norm (MultiIndex.zero_mem_degreeLeFinset n 0)
              (x - η • y) x ht le_rfl
            have hsub_pt : (x - η • y) - x = -(η • y) := by abel
            simp only [spatialPartial_zero, zero_add] at hmvt
            rw [hsub_pt, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hmvt
            calc
              ‖w (x - η • y) t - w x t‖ ≤ (n : ℝ) * spatialNorm n T 1 w * (η * ‖y‖) := hmvt
              _ ≤ (n : ℝ) * spatialNorm n T 1 w * (η * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy1 hη.le)
                    (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _))
              _ = (n : ℝ) * η * spatialNorm n T 1 w := by ring
          · have h0 : φ.fn y = 0 := by
              by_contra hnz; exact hy (φ.support_subset (Function.mem_support.mpr hnz))
            simp only [h0, zero_mul, le_refl]
    _ = (n : ℝ) * η * spatialNorm n T 1 w := by
          rw [integral_mul_const, φ.integral_eq_one, one_mul]

end

end

end Papers.arxiv_2611_15678
