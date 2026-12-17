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

public import Papers.arxiv_2604_00681.StationaryComparison

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary Linearized Identity (`Section 3`, Step 2 / `\eqref{E6}`)

This module develops Step 2 of Theorem 1.9 (`\label{Th:uniq-stat}`) for Problem 1
(`\label{Sproblem}`) in:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `statLinForm`: the first-variation linearized form (`\eqref{E6}` LHS) at a strong solution
  `(m, u)` and weak solution `(m_t, u_t)`.
* `memLp_statDerivs_at_strongSol`, `integrable_statLinForm_integrand`: `L^{r'}` / `L^{γ'}`
  derivative bounds under `StatAssump212` and integrability of `statLinForm`.
* `stationary_linearized_identity`: vanishing of `statLinForm` along all
  `(η̄, v̄) ∈ C^2_per(𝕋^d) × C^2_per(𝕋^d)` via directional FTC along `[0, 1]`, Fubini, and
  `StatAssump210`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

section StationaryStep2

/-- First-variation linearized functional (`\eqref{E6}` LHS) at a strong solution `(m, u)`
and weak solution `(m_t, u_t)` tested against `(η̄, v̄) ∈ C^2_per(𝕋^d) × C^2_per(𝕋^d)`. -/
@[expose] def statLinForm {d : ℕ} (P : StationaryProblem d)
    (m u m_t u_t ηbar vbar : Euc d → ℝ) : ℝ :=
  ∫ x in unitCube d,
    ((m x - m_t x) * (-vbar x + P.a x * Δ vbar x -
        ⟪P.gradP x (periodicWeakGrad u x) (m x), ∇ vbar x⟫_ℝ -
        P.derivM x (periodicWeakGrad u x) (m x) * ηbar x) +
     (u x - u_t x) * ηbar x +
     ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
       ∇ (fun y ↦ P.a y * ηbar y) x +
         ηbar x • P.gradP x (periodicWeakGrad u x) (m x) +
         m x • P.hessPP x (periodicWeakGrad u x) (m x) (∇ vbar x) +
         (m x * ηbar x) • P.derivPM x (periodicWeakGrad u x) (m x)⟫_ℝ)

theorem eq_zero_of_abs_le {x : ℝ} (h : ∀ α > 0, |x| ≤ α) : x = 0 :=
  abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun α hα ↦ by simpa using h α hα) (abs_nonneg x))

private lemma periodicW1pNorm_const_mul {d : ℕ} {p : ℝ≥0∞} (c : ℝ)
    {f : Euc d → ℝ} (hf : MemPeriodicW1p p f) :
    periodicW1pNorm d p (fun x ↦ c * f x) = |c| * periodicW1pNorm d p f := by
  have hwg := periodicWeakGrad_smul_ae_eq c hf
  rw [periodicW1pNorm_def, periodicW1pNorm_def, eLpNorm_congr_ae hwg]
  change (eLpNorm (c • f) p (torusMeasure d)).toReal +
      (eLpNorm (c • periodicWeakGrad f) p (torusMeasure d)).toReal = _
  rw [eLpNorm_const_smul, eLpNorm_const_smul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c), Real.norm_eq_abs]
  ring

private lemma memLp_of_eLpNorm_le_ofReal {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Euc d → E} {p : ℝ≥0∞} {C : ℝ}
    (_hf : AEStronglyMeasurable f (torusMeasure d))
    (hbd : eLpNorm f p (torusMeasure d) ≤ ENNReal.ofReal C) :
    MemLp f p (torusMeasure d) :=
  memLp_iff.mpr (hbd.trans_lt ENNReal.ofReal_lt_top)

private lemma eLpNorm_toReal_le_of_mul_bound {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {M : ℝ}
    (hM : 0 ≤ M) {f : Euc d → E} {g : Euc d → F}
    (hf : AEStronglyMeasurable f (torusMeasure d))
    (hpt : ∀ x, ‖f x‖ ≤ M * ‖g x‖) (hbd : eLpNorm g p (torusMeasure d) < (∞ : ℝ≥0∞)) :
    MemLp f p (torusMeasure d) ∧
      (eLpNorm f p (torusMeasure d)).toReal ≤ M * (eLpNorm g p (torusMeasure d)).toReal := by
  have hle : eLpNorm f p (torusMeasure d) ≤ ENNReal.ofReal M * eLpNorm g p (torusMeasure d) := by
    calc eLpNorm f p (torusMeasure d)
        ≤ eLpNorm (M • g) p (torusMeasure d) := by
          refine eLpNorm_mono hf fun x ↦ ?_
          rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
          exact hpt x
      _ = ENNReal.ofReal M * eLpNorm g p (torusMeasure d) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]
  have hm : MemLp f p (torusMeasure d) :=
    memLp_iff.mpr (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbd))
  refine ⟨hm, ?_⟩
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbd.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr

private lemma memLp_bounded_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {c : Euc d → ℝ} {f : Euc d → E} {M : ℝ} (hM : 0 ≤ M)
    (hc : Continuous c) (hbd : ∀ x, ‖c x‖ ≤ M) (hf : MemLp f p (torusMeasure d)) :
    MemLp (fun x ↦ c x • f x) p (torusMeasure d) ∧
      (eLpNorm (fun x ↦ c x • f x) p (torusMeasure d)).toReal ≤
        M * (eLpNorm f p (torusMeasure d)).toReal :=
  eLpNorm_toReal_le_of_mul_bound hM (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (fun x ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _))
    hf.eLpNorm_lt_top

private lemma memLp_bounded_clm_apply {d : ℕ}
    {p : ℝ≥0∞} {T : Euc d → (Euc d →L[ℝ] Euc d)} {v : Euc d → Euc d} {M : ℝ} (hM : 0 ≤ M)
    (hv : Continuous v) (hbd : ∀ x, ‖v x‖ ≤ M) (hT : MemLp T p (torusMeasure d)) :
    MemLp (fun x ↦ T x (v x)) p (torusMeasure d) ∧
      (eLpNorm (fun x ↦ T x (v x)) p (torusMeasure d)).toReal ≤
        M * (eLpNorm T p (torusMeasure d)).toReal :=
  eLpNorm_toReal_le_of_mul_bound hM
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hT.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (fun x ↦ (T x).le_opNorm (v x) |>.trans (mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _))
      |>.trans_eq (mul_comm _ _))
    hT.eLpNorm_lt_top

private lemma continuousOn_gradP_pos {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2) (posPhaseDomain d) :=
  P.contDiffOn_gradP.continuousOn.mono (posPhaseDomain_subset P.E)

private lemma continuousOn_DH_pos {d : ℕ} (P : StationaryProblem d) {ηbar vbar : Euc d → ℝ}
    (hη : Continuous ηbar) (hDv : Continuous (∇ vbar)) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      ⟪P.gradP z.1 z.2.1 z.2.2, ∇ vbar z.1⟫_ℝ + P.derivM z.1 z.2.1 z.2.2 * ηbar z.1)
      (posPhaseDomain d) :=
  ((continuousOn_gradP_pos P).inner (hDv.comp continuous_fst).continuousOn).add
    ((continuousOn_derivM_pos P).mul (hη.comp continuous_fst).continuousOn)

private lemma continuousOn_DMG_pos {d : ℕ} (P : StationaryProblem d) {ηbar vbar : Euc d → ℝ}
    (hη : Continuous ηbar) (hDv : Continuous (∇ vbar)) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      ηbar z.1 • P.gradP z.1 z.2.1 z.2.2 +
        z.2.2 • P.hessPP z.1 z.2.1 z.2.2 (∇ vbar z.1) +
        (z.2.2 * ηbar z.1) • P.derivPM z.1 z.2.1 z.2.2)
      (posPhaseDomain d) :=
  (((hη.comp continuous_fst).continuousOn.smul (continuousOn_gradP_pos P)).add
    ((continuous_snd.comp continuous_snd).continuousOn.smul
      ((continuousOn_hessPP_pos P).clm_apply (hDv.comp continuous_fst).continuousOn))).add
    (((continuous_snd.comp continuous_snd).continuousOn.mul
      (hη.comp continuous_fst).continuousOn).smul (continuousOn_derivPM_pos P))

private lemma continuousOn_hess_apply_pos {d : ℕ} (P : StationaryProblem d)
    {vbar : Euc d → ℝ} (hDv : Continuous (∇ vbar)) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      z.2.2 • P.hessPP z.1 z.2.1 z.2.2 (∇ vbar z.1)) (posPhaseDomain d) :=
  (continuous_snd.comp continuous_snd).continuousOn.smul
    ((continuousOn_hessPP_pos P).clm_apply (hDv.comp continuous_fst).continuousOn)

private lemma continuousOn_mul_derivPM_pos {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      z.2.2 • P.derivPM z.1 z.2.1 z.2.2) (posPhaseDomain d) :=
  (continuous_snd.comp continuous_snd).continuousOn.smul (continuousOn_derivPM_pos P)

/-- Under `StatAssump212`, the first and second derivatives of `H` along `(Du, m)` belong to
`L^{r'}` and `L^{γ'}` as required by `\eqref{E6}`. -/
theorem memLp_statDerivs_at_strongSol {d : ℕ} {P : StationaryProblem d} {r γ : ℝ}
    {m u : Euc d → ℝ} (hr : 1 < r) (hγ : 1 < γ) (h12 : StatAssump212 P r γ m u)
    (hm_Lr : MemLp m (ENNReal.ofReal r) (torusMeasure d)) :
    MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ∧
      MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ∧
      MemLp (fun x ↦ P.derivM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ∧
      MemLp (fun x ↦ m x • P.hessPP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ∧
      MemLp (fun x ↦ m x • P.derivPM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hr'1 : 0 < Real.conjExponent r := zero_lt_one.trans hcr.symm.lt
  have hγ'1 : 0 < Real.conjExponent γ := zero_lt_one.trans hcγ.symm.lt
  have hq1_pos : 0 < statQ1 r γ := zero_lt_one.trans (statQ1_gt_one hr hγ h12.1.1)
  have hq2_pos : 0 < statQ2 r := zero_lt_one.trans (statQ2_gt_one (stat_r_gt_two hr hγ h12.1.1))
  have hq3_pos : 0 < statQ3 r γ := zero_lt_one.trans (statQ3_gt_one hr hγ h12.1.1)
  have hq4_pos : 0 < statQ4 r γ := zero_lt_one.trans (statQ4_gt_one hr hγ h12.1.2)
  have hr'_q1 : Real.conjExponent r ≤ statQ1 r γ := by
    have hinv : (statQ1 r γ)⁻¹ ≤ (Real.conjExponent r)⁻¹ := by
      rw [statQ1, inv_inv]; linarith [hcr.inv_add_inv_eq_one, inv_pos.mpr hγ0]
    exact (inv_le_inv₀ hq1_pos hr'1).mp hinv
  have hγ'_q1 : Real.conjExponent γ ≤ statQ1 r γ := by
    have hinv : (statQ1 r γ)⁻¹ ≤ (Real.conjExponent γ)⁻¹ := by
      rw [statQ1, inv_inv]; linarith [hcγ.inv_add_inv_eq_one, inv_pos.mpr hr0]
    exact (inv_le_inv₀ hq1_pos hγ'1).mp hinv
  have hr'_q2 : Real.conjExponent r ≤ statQ2 r := by
    have hinv : (statQ2 r)⁻¹ ≤ (Real.conjExponent r)⁻¹ := by
      rw [statQ2, inv_inv]; linarith [hcr.inv_add_inv_eq_one, inv_pos.mpr hr0]
    exact (inv_le_inv₀ hq2_pos hr'1).mp hinv
  let p_hess : ℝ := (1 - 2 * γ⁻¹)⁻¹
  have hp_hess_denom : 0 < 1 - 2 * γ⁻¹ := by
    have h1 := h12.1.2
    rw [div_eq_mul_inv 2 γ, one_div r] at h1
    linarith [inv_pos.mpr hr0]
  have hp_hess_pos : 0 < p_hess := inv_pos.mpr hp_hess_denom
  have htri_hess : r.HolderTriple (statQ4 r γ) p_hess := by
    refine holderTriple_of_inv_add hr0 hq4_pos ?_
    dsimp [statQ4, p_hess]; rw [inv_inv, inv_inv]; ring
  have hm_hess_Lp : MemLp (fun x ↦ m x • P.hessPP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal p_hess) (torusMeasure d) :=
    memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) htri_hess hm_Lr h12.2.2.2.1
  have hγ'_phess : Real.conjExponent γ ≤ p_hess := by
    have hinv : p_hess⁻¹ ≤ (Real.conjExponent γ)⁻¹ := by
      dsimp [p_hess]; rw [inv_inv]; linarith [hcγ.inv_add_inv_eq_one, inv_pos.mpr hγ0]
    exact (inv_le_inv₀ hp_hess_pos hγ'1).mp hinv
  have htri_dpm : r.HolderTriple (statQ3 r γ) (statQ1 r γ) := by
    refine holderTriple_of_inv_add hr0 hq3_pos ?_
    dsimp [statQ3, statQ1]; rw [inv_inv, inv_inv]; ring
  have hm_dpm_Lp : MemLp (fun x ↦ m x • P.derivPM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (statQ1 r γ)) (torusMeasure d) :=
    memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) htri_dpm hm_Lr h12.2.2.2.2
  refine ⟨h12.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hr'_q1),
    h12.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hγ'_q1),
    h12.2.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hr'_q2),
    hm_hess_Lp.mono_exponent (ENNReal.ofReal_le_ofReal hγ'_phess),
    hm_dpm_Lp.mono_exponent (ENNReal.ofReal_le_ofReal hγ'_q1)⟩

private lemma prod_integrable_of_aestronglyMeasurable_of_slice_bound
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {G : ℝ × Euc d → E} {C : ℝ}
    (hG : AEStronglyMeasurable G ((volume.restrict (Set.Ioc 0 1)).prod (torusMeasure d)))
    (hslice : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun x ↦ G (t, x)) (torusMeasure d))
    (hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∫ x, ‖G (t, x)‖ ∂torusMeasure d ≤ C) :
    Integrable G ((volume.restrict (Set.Ioc 0 1)).prod (torusMeasure d)) := by
  rw [integrable_prod_iff hG]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hslice t ht
  · refine (integrable_const C).mono' hG.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hbd t ht

private lemma ae_Ioc_prod_of_ae_torus {d : ℕ} {P : Euc d → Prop}
    (hP : ∀ᵐ x ∂torusMeasure d, P x) :
    ∀ᵐ p : ℝ × Euc d ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (torusMeasure d)),
      p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ P p.2 := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let μ₂ : Measure (Euc d) := torusMeasure d
  have h1 : μ₁ (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by simp [μ₁, Measure.restrict_apply]
  obtain ⟨N, hNP, _, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let B : Set (ℝ × Euc d) :=
    ((Set.Ioc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ N)
  have hB0 : (μ₁.prod μ₂) B = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, h1, zero_mul]
    · rw [Measure.prod_prod, hN0, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hB0
  by_contra hpB
  simp only [B, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true,
    true_and, not_or, not_not] at hpB
  exact hp ⟨hpB.1, by_contra fun hPx ↦ hpB.2 (hNP hPx)⟩

private lemma prod_aemeasurable_line {d : ℕ} {m : Euc d → ℝ} {Du : Euc d → Euc d}
    {ηbar vbar : Euc d → ℝ} (hm : AEMeasurable m (torusMeasure d))
    (hDu : AEMeasurable Du (torusMeasure d))
    (hη : Continuous ηbar) (hDv : Continuous (∇ vbar)) (ε : ℝ) :
    AEMeasurable (fun p : ℝ × Euc d ↦
      (p.2, Du p.2 + (p.1 * ε) • ∇ vbar p.2, m p.2 + (p.1 * ε) * ηbar p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (torusMeasure d)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let μ₂ : Measure (Euc d) := torusMeasure d
  let m0 := hm.mk m
  let Du0 := hDu.mk Du
  obtain ⟨N₁, hN₁_sub, _, hN₁0⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  obtain ⟨N₂, hN₂_sub, _, hN₂0⟩ := exists_measurable_superset_of_null (ae_iff.mp hDu.ae_eq_mk)
  let g0 : ℝ × Euc d → Euc d × Euc d × ℝ := fun p ↦
    (p.2, Du0 p.2 + (p.1 * ε) • ∇ vbar p.2, m0 p.2 + (p.1 * ε) * ηbar p.2)
  have hg0_meas : Measurable g0 := by
    have ht : Measurable fun p : ℝ × Euc d ↦ p.1 * ε := measurable_fst.mul measurable_const
    have hD : Measurable fun p : ℝ × Euc d ↦ Du0 p.2 := hDu.measurable_mk.comp measurable_snd
    have hm' : Measurable fun p : ℝ × Euc d ↦ m0 p.2 := hm.measurable_mk.comp measurable_snd
    have hDv' : Measurable fun p : ℝ × Euc d ↦ (p.1 * ε) • ∇ vbar p.2 :=
      ht.smul (hDv.measurable.comp measurable_snd)
    have hη' : Measurable fun p : ℝ × Euc d ↦ (p.1 * ε) * ηbar p.2 :=
      ht.mul (hη.measurable.comp measurable_snd)
    exact measurable_snd.prodMk ((hD.add hDv').prodMk (hm'.add hη'))
  refine hg0_meas.aemeasurable.congr ?_
  have hB0 : (μ₁.prod μ₂) (Set.univ ×ˢ (N₁ ∪ N₂)) = 0 := by
    rw [Measure.prod_prod, measure_union_null hN₁0 hN₂0, mul_zero]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hB0
  by_contra hpB
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_union, true_and, not_or] at hpB
  have hm_eq : m0 p.2 = m p.2 := by_contra fun hne ↦ hpB.1 (hN₁_sub fun heq ↦ hne heq.symm)
  have hDu_eq : Du0 p.2 = Du p.2 := by_contra fun hne ↦ hpB.2 (hN₂_sub fun heq ↦ hne heq.symm)
  exact hp (by dsimp [g0]; rw [hm_eq, hDu_eq])

private lemma aemeasurable_torus_line {d : ℕ} {m : Euc d → ℝ} {Du : Euc d → Euc d}
    {ηbar vbar : Euc d → ℝ} (hm : AEMeasurable m (torusMeasure d))
    (hDu : AEMeasurable Du (torusMeasure d))
    (hη : Continuous ηbar) (hDv : Continuous (∇ vbar)) (s : ℝ) :
    AEMeasurable (fun x : Euc d ↦ (x, Du x + s • ∇ vbar x, m x + s * ηbar x))
      (torusMeasure d) :=
  measurable_id.aemeasurable.prodMk
    ((hDu.add (AEMeasurable.const_smul hDv.measurable.aemeasurable s)).prodMk
      (hm.add (AEMeasurable.const_mul hη.measurable.aemeasurable s)))

private lemma aestronglyMeasurable_prod_snd_torus {d : ℕ} {E : Type*} [TopologicalSpace E]
    {f : Euc d → E}
    (hf : AEStronglyMeasurable f (torusMeasure d)) :
    AEStronglyMeasurable (fun p : ℝ × Euc d ↦ f p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (torusMeasure d)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let μ₂ : Measure (Euc d) := torusMeasure d
  let f0 := hf.mk f
  obtain ⟨N, hN_sub, _, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  have hf0 : StronglyMeasurable (fun p : ℝ × Euc d ↦ f0 p.2) :=
    hf.stronglyMeasurable_mk.comp_measurable measurable_snd
  refine hf0.aestronglyMeasurable.congr ?_
  have hB0 : (μ₁.prod μ₂) (Set.univ ×ˢ N) = 0 := by rw [Measure.prod_prod, hN0, mul_zero]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hB0
  by_contra hpN
  simp only [Set.mem_prod, Set.mem_univ, true_and] at hpN
  exact hp (by_contra fun hne ↦ hpN (hN_sub fun heq ↦ hne heq.symm))

private lemma stat_line_slice_bounds {d : ℕ} {P : StationaryProblem d} {r γ : ℝ}
    {m u m_t u_t ηbar vbar : Euc d → ℝ}
    (hr : 1 < r) (hγ : 1 < γ)
    (hm_Lr : MemLp m (ENNReal.ofReal r) (torusMeasure d))
    (hm_t_Lr : MemLp m_t (ENNReal.ofReal r) (torusMeasure d))
    (hu_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) u)
    (hu_t_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) u_t)
    (hgp0 : MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d))
    (hgp0_γ : MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d))
    (hdm0 : MemLp (fun x ↦ P.derivM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d))
    (hhess0 : MemLp (fun x ↦ m x • P.hessPP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d))
    (hdpm0 : MemLp (fun x ↦ m x • P.derivPM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d))
    (hηbar : IsPeriodicContDiff 2 ηbar) (hvbar : IsPeriodicContDiff 2 vbar)
    {Mη Mv M_m M_Du δ_err ε : ℝ} (hMη : 0 ≤ Mη) (hMv : 0 ≤ Mv)
    (hη_bd : ∀ x, ‖ηbar x‖ ≤ Mη) (hDv_bd : ∀ x, ‖∇ vbar x‖ ≤ Mv)
    (hM_m : (eLpNorm (fun x ↦ m x + ε * ηbar x - m_t x) (ENNReal.ofReal r)
      (torusMeasure d)).toReal ≤ M_m)
    (hM_Du : (eLpNorm (fun x ↦ periodicWeakGrad u x + ε • ∇ vbar x - periodicWeakGrad u_t x)
      (ENNReal.ofReal γ) (torusMeasure d)).toReal ≤ M_Du)
    (hδ_err : 0 < δ_err)
    (hm_pos : ∀ s : ℝ, |s| ≤ |ε| → ∀ᵐ x ∂torusMeasure d, 0 < m x + s * ηbar x)
    (h10_bd : ∀ s : ℝ, |s| ≤ |ε| →
      eLpNorm (fun x ↦ P.gradP x (periodicWeakGrad u x + s • ∇ vbar x) (m x + s * ηbar x) -
          P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun x ↦ P.gradP x (periodicWeakGrad u x + s • ∇ vbar x) (m x + s * ηbar x) -
          P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun x ↦ P.derivM x (periodicWeakGrad u x + s • ∇ vbar x) (m x + s * ηbar x) -
          P.derivM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun x ↦ (m x + s * ηbar x) •
            P.hessPP x (periodicWeakGrad u x + s • ∇ vbar x) (m x + s * ηbar x) -
          m x • P.hessPP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun x ↦ (m x + s * ηbar x) •
            P.derivPM x (periodicWeakGrad u x + s • ∇ vbar x) (m x + s * ηbar x) -
          m x • P.derivPM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ≤ ENNReal.ofReal δ_err) :
    let Du := periodicWeakGrad u
    let Du_t := periodicWeakGrad u_t
    let DH : ℝ → Euc d → ℝ := fun s x ↦
      ⟪P.gradP x (Du x + s • ∇ vbar x) (m x + s * ηbar x), ∇ vbar x⟫_ℝ +
        P.derivM x (Du x + s • ∇ vbar x) (m x + s * ηbar x) * ηbar x
    let DMG : ℝ → Euc d → Euc d := fun s x ↦
      ηbar x • P.gradP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) +
        (m x + s * ηbar x) • P.hessPP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) (∇ vbar x) +
        ((m x + s * ηbar x) * ηbar x) •
          P.derivPM x (Du x + s • ∇ vbar x) (m x + s * ηbar x)
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (Integrable (fun x ↦ (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x))
          (torusMeasure d) ∧
        ∫ x, ‖(m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)‖ ∂torusMeasure d ≤
          M_m * ((Mv + Mη) * δ_err)) ∧
      (Integrable (fun x ↦ ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
          (torusMeasure d) ∧
        ∫ x, ‖⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ‖ ∂torusMeasure d ≤
          M_Du * ((Mη + Mv + Mη) * δ_err)) := by
  intro Du Du_t DH DMG t ht
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hr'1 : 1 ≤ ENNReal.ofReal (Real.conjExponent r) := by
    simpa using ENNReal.ofReal_le_ofReal (one_lt_conjExponent hr).le
  have hγ'1 : 1 ≤ ENNReal.ofReal (Real.conjExponent γ) := by
    simpa using ENNReal.ofReal_le_ofReal (one_lt_conjExponent hγ).le
  have hs_le : |t * ε| ≤ |ε| := by
    rw [abs_mul, abs_of_pos ht.1]
    exact mul_le_of_le_one_left (abs_nonneg ε) ht.2
  have hs_pos := hm_pos (t * ε) hs_le
  obtain ⟨b1, b2, b3, b4, b5⟩ := h10_bd (t * ε) hs_le
  have hηc : Continuous ηbar := (hηbar.of_le bot_le).1.continuous
  have hDvc : Continuous (∇ vbar) :=
    ((hvbar.of_le (by simp)).gradient_of_one.of_le bot_le).1.continuous
  have hg_am := aemeasurable_torus_line hm_Lr.aestronglyMeasurable.aemeasurable
    hu_W1γ.memLp_grad.aestronglyMeasurable.aemeasurable hηc hDvc (t * ε)
  have hg_mem : ∀ᵐ x ∂torusMeasure d,
      (x, Du x + (t * ε) • ∇ vbar x, m x + (t * ε) * ηbar x) ∈ posPhaseDomain d :=
    hs_pos.mono fun x hx ↦ ⟨trivial, trivial, hx⟩
  have hgp_asm : AEStronglyMeasurable
      (fun x ↦ P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x))
      (torusMeasure d) :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseDomain d)
      (continuousOn_gradP_pos P) hg_am hg_mem
  have hdm_asm : AEStronglyMeasurable
      (fun x ↦ P.derivM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x))
      (torusMeasure d) :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseDomain d)
      (continuousOn_derivM_pos P) hg_am hg_mem
  have hhess_asm : AEStronglyMeasurable
      (fun x ↦ (m x + (t * ε) * ηbar x) •
        P.hessPP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) (∇ vbar x))
      (torusMeasure d) :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseDomain d)
      (continuousOn_hess_apply_pos P hDvc) hg_am hg_mem
  have hdpm_asm : AEStronglyMeasurable
      (fun x ↦ (m x + (t * ε) * ηbar x) •
        P.derivPM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x))
      (torusMeasure d) :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseDomain d)
      (continuousOn_mul_derivPM_pos P) hg_am hg_mem
  have hgp_d_r' := memLp_of_eLpNorm_le_ofReal (hgp_asm.sub hgp0.aestronglyMeasurable) b1
  have hgp_d_γ' := memLp_of_eLpNorm_le_ofReal (hgp_asm.sub hgp0_γ.aestronglyMeasurable) b2
  have hdm_d_r' := memLp_of_eLpNorm_le_ofReal (hdm_asm.sub hdm0.aestronglyMeasurable) b3
  have hm_hess0_v : MemLp (fun x ↦ (m x • P.hessPP x (Du x) (m x)) (∇ vbar x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) :=
    (memLp_bounded_clm_apply hMv hDvc hDv_bd hhess0).1
  have h_DH1 : MemLp (fun x ↦ ⟪P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.gradP x (Du x) (m x), ∇ vbar x⟫_ℝ)
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ∧
      (eLpNorm (fun x ↦ ⟪P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.gradP x (Du x) (m x), ∇ vbar x⟫_ℝ) (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ Mv * δ_err := by
    have h1 := eLpNorm_toReal_le_of_mul_bound hMv
      (continuous_inner.comp_aestronglyMeasurable
        (hgp_d_r'.aestronglyMeasurable.prodMk hDvc.aestronglyMeasurable))
      (fun x ↦ by
        let dgp := P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
          P.gradP x (Du x) (m x)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm dgp (∇ vbar x)).trans
          ((mul_le_mul_of_nonneg_left (hDv_bd x) (norm_nonneg dgp)).trans_eq (mul_comm _ _)))
      hgp_d_r'.eLpNorm_lt_top
    refine ⟨h1.1, h1.2.trans ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b1
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact mul_le_mul_of_nonneg_left htr hMv
  have h_DH2 : MemLp (fun x ↦ (P.derivM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.derivM x (Du x) (m x)) * ηbar x)
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ∧
      (eLpNorm (fun x ↦ (P.derivM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.derivM x (Du x) (m x)) * ηbar x) (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ Mη * δ_err := by
    have h1 := memLp_bounded_smul hMη hηc hη_bd hdm_d_r'
    have heq : (fun x ↦ (P.derivM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.derivM x (Du x) (m x)) * ηbar x) =
        fun x ↦ ηbar x • (P.derivM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
          P.derivM x (Du x) (m x)) := funext fun _ ↦ mul_comm _ _
    rw [heq]
    refine ⟨h1.1, h1.2.trans ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b3
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact mul_le_mul_of_nonneg_left htr hMη
  have hDH_eq : (fun x ↦ DH (t * ε) x - DH 0 x) = fun x ↦
      ⟪P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.gradP x (Du x) (m x), ∇ vbar x⟫_ℝ +
      (P.derivM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.derivM x (Du x) (m x)) * ηbar x := by
    funext x; dsimp [DH]
    rw [zero_smul, add_zero, zero_mul, add_zero, inner_sub_left, sub_mul]
    ring
  have hDH_Lp : MemLp (fun x ↦ DH (t * ε) x - DH 0 x)
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
    rw [hDH_eq]; exact h_DH1.1.add h_DH2.1
  have hDH_norm : (eLpNorm (fun x ↦ DH (t * ε) x - DH 0 x)
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal ≤ (Mv + Mη) * δ_err := by
    rw [hDH_eq]
    calc (eLpNorm _ (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal
        ≤ (eLpNorm _ (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal +
          (eLpNorm _ (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal :=
          eLpNorm_toReal_add_le hr'1 h_DH1.1 h_DH2.1
      _ ≤ Mv * δ_err + Mη * δ_err := add_le_add h_DH1.2 h_DH2.2
      _ = (Mv + Mη) * δ_err := by ring
  have h_G1 : MemLp (fun x ↦ ηbar x •
        (P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) - P.gradP x (Du x) (m x)))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ∧
      (eLpNorm (fun x ↦ ηbar x •
        (P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) - P.gradP x (Du x) (m x)))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal ≤ Mη * δ_err := by
    have h1 := memLp_bounded_smul hMη hηc hη_bd hgp_d_γ'
    refine ⟨h1.1, h1.2.trans ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b2
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact mul_le_mul_of_nonneg_left htr hMη
  have h_G2 : MemLp (fun x ↦ ((m x + (t * ε) * ηbar x) •
          P.hessPP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.hessPP x (Du x) (m x)) (∇ vbar x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ∧
      (eLpNorm (fun x ↦ ((m x + (t * ε) * ηbar x) •
          P.hessPP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.hessPP x (Du x) (m x)) (∇ vbar x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal ≤ Mv * δ_err := by
    have hasm2 : AEStronglyMeasurable (fun x ↦ ((m x + (t * ε) * ηbar x) •
          P.hessPP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.hessPP x (Du x) (m x)) (∇ vbar x)) (torusMeasure d) := by
      refine (hhess_asm.sub hm_hess0_v.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.sub_apply, sub_apply, smul_apply]
    have h1 := eLpNorm_toReal_le_of_mul_bound hMv hasm2 (fun x ↦
      ((_ : Euc d →L[ℝ] Euc d).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hDv_bd x) (norm_nonneg _)) |>.trans_eq (mul_comm _ _))
      (b4.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨h1.1, h1.2.trans ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b4
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact mul_le_mul_of_nonneg_left htr hMv
  have h_G3 : MemLp (fun x ↦ ηbar x • ((m x + (t * ε) * ηbar x) •
          P.derivPM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.derivPM x (Du x) (m x)))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ∧
      (eLpNorm (fun x ↦ ηbar x • ((m x + (t * ε) * ηbar x) •
          P.derivPM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.derivPM x (Du x) (m x))) (ENNReal.ofReal (Real.conjExponent γ))
        (torusMeasure d)).toReal ≤ Mη * δ_err := by
    have hasm3 : AEStronglyMeasurable (fun x ↦ ηbar x • ((m x + (t * ε) * ηbar x) •
          P.derivPM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.derivPM x (Du x) (m x))) (torusMeasure d) :=
      hηc.aestronglyMeasurable.smul (hdpm_asm.sub hdpm0.aestronglyMeasurable)
    have h1 := eLpNorm_toReal_le_of_mul_bound hMη hasm3
      (fun x ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hη_bd x) (norm_nonneg _))
      (b5.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨h1.1, h1.2.trans ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b5
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact mul_le_mul_of_nonneg_left htr hMη
  have hDMG_eq : (fun x ↦ DMG (t * ε) x - DMG 0 x) = fun x ↦
      (ηbar x • (P.gradP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        P.gradP x (Du x) (m x)) +
      ((m x + (t * ε) * ηbar x) •
          P.hessPP x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.hessPP x (Du x) (m x)) (∇ vbar x)) +
      ηbar x • ((m x + (t * ε) * ηbar x) •
          P.derivPM x (Du x + (t * ε) • ∇ vbar x) (m x + (t * ε) * ηbar x) -
        m x • P.derivPM x (Du x) (m x)) := by
    funext x; dsimp [DMG]
    rw [zero_smul, add_zero, zero_mul, add_zero]
    simp only [smul_sub, sub_apply, smul_apply, mul_smul]
    rw [smul_comm (ηbar x) (m x + (t * ε) * ηbar x), smul_comm (ηbar x) (m x)]
    abel
  have hDMG_Lp : MemLp (fun x ↦ DMG (t * ε) x - DMG 0 x)
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) := by
    rw [hDMG_eq]; exact (h_G1.1.add h_G2.1).add h_G3.1
  have hDMG_norm : (eLpNorm (fun x ↦ DMG (t * ε) x - DMG 0 x)
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal ≤
      (Mη + Mv + Mη) * δ_err := by
    rw [hDMG_eq]
    calc (eLpNorm _ (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal
        ≤ (eLpNorm _ (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal +
          (eLpNorm _ (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal :=
          eLpNorm_toReal_add_le hγ'1 (h_G1.1.add h_G2.1) h_G3.1
      _ ≤ ((eLpNorm _ (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal +
            (eLpNorm _ (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal) +
          (eLpNorm _ (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal := by
          gcongr; exact eLpNorm_toReal_add_le hγ'1 h_G1.1 h_G2.1
      _ ≤ (Mη * δ_err + Mv * δ_err) + Mη * δ_err := by
          exact add_le_add (add_le_add h_G1.2 h_G2.2) h_G3.2
      _ = (Mη + Mv + Mη) * δ_err := by ring
  have hmε_Lp : MemLp (fun x ↦ m x + ε * ηbar x - m_t x) (ENNReal.ofReal r) (torusMeasure d) :=
    (hm_Lr.add (((hηbar.of_le bot_le).memLp (ENNReal.ofReal r)).const_mul ε)).sub hm_t_Lr
  have hDuε_Lp : MemLp (fun x ↦ Du x + ε • ∇ vbar x - Du_t x) (ENNReal.ofReal γ)
      (torusMeasure d) :=
    (hu_W1γ.memLp_grad.add
      ((((hvbar.of_le (by simp)).gradient_of_one.of_le bot_le).memLp
        (ENNReal.ofReal γ)).const_smul ε)).sub hu_t_W1γ.memLp_grad
  refine ⟨⟨integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hmε_Lp hDH_Lp, ?_⟩,
    ⟨integrable_bilin_of_holder (innerSL ℝ) hcγ hDuε_Lp hDMG_Lp, ?_⟩⟩
  · calc ∫ x, ‖(m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)‖ ∂torusMeasure d
        = ∫ x in unitCube d, ‖(m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)‖ := rfl
      _ ≤ (eLpNorm (fun x ↦ m x + ε * ηbar x - m_t x) (ENNReal.ofReal r)
            (torusMeasure d)).toReal *
          (eLpNorm (fun x ↦ DH (t * ε) x - DH 0 x) (ENNReal.ofReal (Real.conjExponent r))
            (torusMeasure d)).toReal := integral_norm_mul_le_of_holder hcr hmε_Lp hDH_Lp
      _ ≤ M_m * ((Mv + Mη) * δ_err) :=
          mul_le_mul hM_m hDH_norm ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hM_m)
  · calc ∫ x, ‖⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ‖ ∂torusMeasure d
        = ∫ x in unitCube d, ‖⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ‖ := rfl
      _ ≤ (eLpNorm (fun x ↦ Du x + ε • ∇ vbar x - Du_t x) (ENNReal.ofReal γ)
            (torusMeasure d)).toReal *
          (eLpNorm (fun x ↦ DMG (t * ε) x - DMG 0 x) (ENNReal.ofReal (Real.conjExponent γ))
            (torusMeasure d)).toReal := integral_norm_inner_le_of_holder hcγ hDuε_Lp hDMG_Lp
      _ ≤ M_Du * ((Mη + Mv + Mη) * δ_err) :=
          mul_le_mul hM_Du hDMG_norm ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hM_Du)

theorem integrable_statLinForm_integrand {d : ℕ} {P : StationaryProblem d}
    {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) (h9 : Assump29 d r γ)
    {m u m_t u_t ηbar vbar : Euc d → ℝ}
    (hm_Lr : MemLp m (ENNReal.ofReal r) (torusMeasure d))
    (hm_t_Lr : MemLp m_t (ENNReal.ofReal r) (torusMeasure d))
    (hu_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) u)
    (hu_t_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) u_t)
    (hgp0_r' : MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d))
    (hgp0_γ' : MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d))
    (hdm0_r' : MemLp (fun x ↦ P.derivM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d))
    (hhess0_γ' : MemLp (fun x ↦ m x • P.hessPP x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d))
    (hdpm0_γ' : MemLp (fun x ↦ m x • P.derivPM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d))
    (hηbar : IsPeriodicContDiff 2 ηbar) (hvbar : IsPeriodicContDiff 2 vbar) :
    Integrable (fun x ↦
      (m x - m_t x) * (-vbar x + P.a x * Δ vbar x -
          ⟪P.gradP x (periodicWeakGrad u x) (m x), ∇ vbar x⟫_ℝ -
          P.derivM x (periodicWeakGrad u x) (m x) * ηbar x) +
       (u x - u_t x) * ηbar x +
       ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
         ∇ (fun y ↦ P.a y * ηbar y) x +
           ηbar x • P.gradP x (periodicWeakGrad u x) (m x) +
           m x • P.hessPP x (periodicWeakGrad u x) (m x) (∇ vbar x) +
           (m x * ηbar x) • P.derivPM x (periodicWeakGrad u x) (m x)⟫_ℝ)
      (torusMeasure d) := by
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hηc : Continuous ηbar := (hηbar.of_le bot_le).1.continuous
  have hDvcd : IsPeriodicContDiff 0 (∇ vbar) := (hvbar.of_le (by simp)).gradient_of_one.of_le bot_le
  have hDvc : Continuous (∇ vbar) := hDvcd.1.continuous
  obtain ⟨Mη, hMη_nn, hη_bd⟩ := (hηbar.of_le bot_le).bounded
  obtain ⟨Mv, hMv_nn, hDv_bd⟩ := hDvcd.bounded
  have hDH1 := (eLpNorm_toReal_le_of_mul_bound hMv_nn
    (continuous_inner.comp_aestronglyMeasurable
      (hgp0_r'.aestronglyMeasurable.prodMk hDvc.aestronglyMeasurable))
    (fun x ↦ by
      let gp := P.gradP x (periodicWeakGrad u x) (m x)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm gp (∇ vbar x)).trans
        ((mul_le_mul_of_nonneg_left (hDv_bd x) (norm_nonneg gp)).trans_eq (mul_comm _ _)))
    hgp0_r'.eLpNorm_lt_top).1
  have hDH2 : MemLp (fun x ↦ P.derivM x (periodicWeakGrad u x) (m x) * ηbar x)
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
    have h := (memLp_bounded_smul hMη_nn hηc hη_bd hdm0_r').1
    have heq : (fun x ↦ P.derivM x (periodicWeakGrad u x) (m x) * ηbar x) =
        fun x ↦ ηbar x • P.derivM x (periodicWeakGrad u x) (m x) := funext fun _ ↦ mul_comm _ _
    rwa [heq]
  have hlap_v : IsPeriodicContDiff 0 (Δ vbar) :=
    (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) vbar by simpa using hvbar).laplacian_periodic
  have hB0 : MemLp (fun x ↦ -vbar x + P.a x * Δ vbar x -
      ⟪P.gradP x (periodicWeakGrad u x) (m x), ∇ vbar x⟫_ℝ -
      P.derivM x (periodicWeakGrad u x) (m x) * ηbar x)
      (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
    ((((hvbar.of_le bot_le).neg.add ((P.ha.of_le bot_le).mul hlap_v)).memLp _).sub hDH1).sub hDH2
  obtain ⟨_, _, hCsob⟩ := exists_eLpNorm_conj_r_le_W1gamma hr hγ h9
  have hu_Lr' := (hCsob (fun x ↦ u x - u_t x) (hu_W1γ.sub hu_t_W1γ)).1
  have haη_cd : IsPeriodicContDiff 1 (∇ (fun y ↦ P.a y * ηbar y)) :=
    (show IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) _ by
      rw [one_add_one_eq_two]; exact P.ha.mul hηbar).gradient_periodic
  have hDMG3 : MemLp (fun x ↦ (m x * ηbar x) • P.derivPM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) := by
    have h := (memLp_bounded_smul hMη_nn hηc hη_bd hdpm0_γ').1
    have heq : (fun x ↦ (m x * ηbar x) • P.derivPM x (periodicWeakGrad u x) (m x)) =
        fun x ↦ ηbar x • (m x • P.derivPM x (periodicWeakGrad u x) (m x)) := by
      funext x; rw [mul_comm, mul_smul]
    rwa [heq]
  have hG0 : MemLp (fun x ↦ ∇ (fun y ↦ P.a y * ηbar y) x +
      ηbar x • P.gradP x (periodicWeakGrad u x) (m x) +
      m x • P.hessPP x (periodicWeakGrad u x) (m x) (∇ vbar x) +
      (m x * ηbar x) • P.derivPM x (periodicWeakGrad u x) (m x))
      (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) :=
    ((((haη_cd.of_le bot_le).memLp _).add
      (memLp_bounded_smul hMη_nn hηc hη_bd hgp0_γ').1).add
      (memLp_bounded_clm_apply hMv_nn hDvc hDv_bd hhess0_γ').1).add hDMG3
  exact ((integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr
      (hm_Lr.sub hm_t_Lr) hB0).add
    (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr.symm
      hu_Lr' ((hηbar.of_le bot_le).memLp _))).add
    (integrable_bilin_of_holder (innerSL ℝ) hcγ (hu_W1γ.memLp_grad.sub hu_t_W1γ.memLp_grad) hG0)

private lemma statLine_H_ftc {d : ℕ} (P : StationaryProblem d)
    (x : Euc d) (Du0 Dv0 : Euc d) (m0 η0 ε : ℝ)
    (hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m0 + (t * ε) * η0) :
    P.H x (Du0 + ε • Dv0) (m0 + ε * η0) - P.H x Du0 m0 =
      ε * ∫ t in (0 : ℝ)..1,
        (⟪P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
          P.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0) ∧
      IntervalIntegrable (fun t ↦
        ⟪P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
          P.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0) volume 0 1 := by
  have hline_cont : ContinuousOn (fun t : ℝ ↦
      ((x, Du0 + (t * ε) • Dv0, m0 + (t * ε) * η0) : Euc d × Euc d × ℝ))
      (Set.Icc 0 1) :=
    ((continuousOn_const).prodMk
      (((continuousOn_const).add ((continuous_id.mul continuous_const).smul
          continuous_const).continuousOn).prodMk
        ((continuousOn_const).add ((continuous_id.mul continuous_const).mul
          continuous_const).continuousOn)))
  have hmaps : Set.MapsTo (fun t : ℝ ↦
      ((x, Du0 + (t * ε) • Dv0, m0 + (t * ε) * η0) : Euc d × Euc d × ℝ))
      (Set.Icc 0 1) (posPhaseDomain d) :=
    fun t ht ↦ ⟨trivial, trivial, hm_x t ht⟩
  have hDH_cont : ContinuousOn (fun t : ℝ ↦
      ⟪P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
        P.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0) (Set.Icc 0 1) :=
    (((continuousOn_gradP_pos P).comp hline_cont hmaps).inner continuousOn_const).add
      (((continuousOn_derivM_pos P).comp hline_cont hmaps).mul continuousOn_const)
  have hDH_ii : IntervalIntegrable (fun t : ℝ ↦
      ⟪P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
        P.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0) volume 0 1 :=
    hDH_cont.intervalIntegrable_of_Icc zero_le_one
  have hftcH := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_H_along_line P x Du0 Dv0 m0 η0 hm_x t ht)
    (hDH_ii.const_mul ε)
  have h0 : Du0 + ((0 : ℝ) * ε) • Dv0 = Du0 ∧ m0 + ((0 : ℝ) * ε) * η0 = m0 := by simp
  have h1 : Du0 + ((1 : ℝ) * ε) • Dv0 = Du0 + ε • Dv0 ∧ m0 + ((1 : ℝ) * ε) * η0 = m0 + ε * η0 := by
    simp
  rw [h0.1, h0.2, h1.1, h1.2] at hftcH
  refine ⟨?_, hDH_ii⟩
  rw [← hftcH]
  exact intervalIntegral.integral_const_mul ε _

private lemma intervalIntegral_smul_eq_sub_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {ε : ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (ε • g t) t)
    (hg : IntervalIntegrable g volume 0 1) :
    f 1 - f 0 = ε • ∫ t in (0 : ℝ)..1, g t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ by rw [Set.uIcc_of_le zero_le_one] at ht; exact hderiv t ht) (hg.smul ε)
  rw [← hftc]
  exact intervalIntegral.integral_smul ε g

private lemma continuousOn_DMG_const_pos {d : ℕ} (P : StationaryProblem d)
    (Dv0 : Euc d) (η0 : ℝ) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      η0 • P.gradP z.1 z.2.1 z.2.2 +
        z.2.2 • P.hessPP z.1 z.2.1 z.2.2 Dv0 +
        (z.2.2 * η0) • P.derivPM z.1 z.2.1 z.2.2)
      (posPhaseDomain d) :=
  (((continuousOn_const (c := η0)).smul (continuousOn_gradP_pos P)).add
    ((continuous_snd.comp continuous_snd).continuousOn.smul
      ((continuousOn_hessPP_pos P).clm_apply (continuousOn_const (c := Dv0))))).add
    (((continuous_snd.comp continuous_snd).continuousOn.mul
      (continuousOn_const (c := η0))).smul (continuousOn_derivPM_pos P))

private lemma continuousOn_DMG_line {d : ℕ} (P : StationaryProblem d)
    (x Du0 Dv0 : Euc d) (m0 η0 ε : ℝ)
    (hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m0 + (t * ε) * η0) :
    ContinuousOn (fun t : ℝ ↦
      η0 • P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) +
        (m0 + (t * ε) * η0) • P.hessPP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) Dv0 +
        ((m0 + (t * ε) * η0) * η0) • P.derivPM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0))
      (Set.Icc 0 1) := by
  let line : ℝ → Euc d × Euc d × ℝ := fun t ↦ (x, Du0 + (t * ε) • Dv0, m0 + (t * ε) * η0)
  have hline_cont : ContinuousOn line (Set.Icc 0 1) :=
    (continuous_const.prodMk
      ((continuous_const.add ((continuous_id.mul continuous_const).smul
          continuous_const)).prodMk
        (continuous_const.add ((continuous_id.mul continuous_const).mul
          continuous_const)))).continuousOn
  have hcomp := (continuousOn_DMG_const_pos P Dv0 η0).comp hline_cont
    (fun t ht ↦ ⟨trivial, trivial, hm_x t ht⟩)
  exact hcomp.congr fun t _ ↦ rfl

private lemma statLine_MG_ftc {d : ℕ} (P : StationaryProblem d)
    (x : Euc d) (Du0 Dv0 : Euc d) (m0 η0 ε : ℝ)
    (hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m0 + (t * ε) * η0) :
    (m0 + ε * η0) • P.gradP x (Du0 + ε • Dv0) (m0 + ε * η0) - m0 • P.gradP x Du0 m0 =
      ε • ∫ t in (0 : ℝ)..1,
        (η0 • P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) +
          (m0 + (t * ε) * η0) • P.hessPP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) Dv0 +
          ((m0 + (t * ε) * η0) * η0) • P.derivPM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0)) ∧
      IntervalIntegrable (fun t ↦
        η0 • P.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) +
          (m0 + (t * ε) * η0) • P.hessPP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) Dv0 +
          ((m0 + (t * ε) * η0) * η0) • P.derivPM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0))
        volume 0 1 := by
  have hDMG_ii : IntervalIntegrable _ volume 0 1 :=
    (continuousOn_DMG_line P x Du0 Dv0 m0 η0 ε hm_x).intervalIntegrable_of_Icc zero_le_one
  have hftcG := intervalIntegral_smul_eq_sub_of_hasDerivAt
    (hasDerivAt_mul_gradP_along_line P x Du0 Dv0 m0 η0 hm_x) hDMG_ii
  have h0 : Du0 + ((0 : ℝ) * ε) • Dv0 = Du0 ∧ m0 + ((0 : ℝ) * ε) * η0 = m0 := by simp
  have h1 : Du0 + ((1 : ℝ) * ε) • Dv0 = Du0 + ε • Dv0 ∧ m0 + ((1 : ℝ) * ε) * η0 = m0 + ε * η0 := by
    simp
  rw [h0.1, h0.2, h1.1, h1.2] at hftcG
  exact ⟨hftcG, hDMG_ii⟩

private lemma algebra_statLine_pt {d : ℕ}
    {mx mt ux utx η v av ε H0 IH I1 a I2 : ℝ} {DuDut Dv Daη G0 IG : Euc d}
    (hI_H : (mx + ε * η - mt) * IH - (mx + ε * η - mt) * H0 = I1)
    (hI_G : ⟪DuDut + ε • Dv, IG⟫_ℝ - ⟪DuDut + ε • Dv, G0⟫_ℝ = I2) :
    (mx + ε * η - mt) * (ux - (ux + ε * v) + a * (ε * av) - ε * IH) +
        (ux + ε * v - utx) * (mx + ε * η - mx) +
        ⟪DuDut + ε • Dv, ε • Daη + ε • IG⟫_ℝ =
      ε * (((mx - mt) * (-v + a * av - H0) + (ux - utx) * η +
          ⟪DuDut, Daη + G0⟫_ℝ) +
        ε * (η * (-v + a * av - H0) + v * η + ⟪Dv, Daη + G0⟫_ℝ) - I1 + I2) := by
  rw [← hI_H, ← hI_G]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_left DuDut (ε • Dv) Daη, inner_add_left DuDut (ε • Dv) G0,
    inner_add_right DuDut Daη G0, inner_add_right Dv Daη G0,
    real_inner_smul_left, real_inner_smul_left]
  ring

/-- **Step 2 (`\eqref{E6}`)**: along a strong solution `(m, u)` and weak solution `(m_t, u_t)`,
the first-variation linearized form vanishes for every `(η̄, v̄) ∈ C^2_per(𝕋^d) × C^2_per(𝕋^d)`. -/
theorem stationary_linearized_identity {d : ℕ} {P : StationaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u m_t u_t ηbar vbar : Euc d → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : Assump2_2 m) (h4 : StatAssump24 P r γ r₁ γ₁ m u)
    (h10 : StatAssump210 P r γ m u) (h9 : Assump29 d r γ) (h12 : StatAssump212 P r γ m u)
    (hstrong : IsStationaryStrongSol P r₁ γ₁ m u) (hw : IsStationaryWeakSol P r γ m_t u_t)
    (hηbar : IsPeriodicContDiff 2 ηbar) (hvbar : IsPeriodicContDiff 2 vbar) :
    statLinForm P m u m_t u_t ηbar vbar = 0 := by
  have hr : 1 < r := h1.1.1
  have hr1 : r ≤ r₁ := h1.1.2
  have hγ : 1 < γ := h1.2.1
  have hγ1 : γ ≤ γ₁ := h1.2.2
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hr1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr.le
  have hγ1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := by simpa using ENNReal.ofReal_le_ofReal hγ.le
  have ⟨c₀, hc₀, hm_c₀⟩ := h2
  obtain ⟨hu_W2, _⟩ := stationary_strongSol_memPeriodicW2p h1 h2 h4 h9 hstrong
  have hm_Lr : MemLp m (ENNReal.ofReal r) (torusMeasure d) :=
    (hstrong.1.mono_exponent (ENNReal.ofReal_le_ofReal hr1)).memLp
  have hu_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) u :=
    hstrong.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hγ1)
  obtain ⟨hgp0_r', hgp0_γ', hdm0_r', hhess0_γ', hdpm0_γ'⟩ :=
    memLp_statDerivs_at_strongSol hr hγ h12 hm_Lr
  let Du := periodicWeakGrad u
  let Du_t := periodicWeakGrad u_t
  have hηc : Continuous ηbar := (hηbar.of_le bot_le).1.continuous
  have hvbar1 : IsPeriodicContDiff 1 vbar := hvbar.of_le (by simp)
  have hDvcd : IsPeriodicContDiff 0 (∇ vbar) := hvbar1.gradient_of_one.of_le bot_le
  have hDvc : Continuous (∇ vbar) := hDvcd.1.continuous
  have hlap_v : IsPeriodicContDiff 0 (Δ vbar) :=
    (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) vbar by simpa using hvbar).laplacian_periodic
  obtain ⟨Mη, hMη_nn, hη_bd⟩ := (hηbar.of_le bot_le).bounded
  obtain ⟨Mv, hMv_nn, hDv_bd⟩ := hDvcd.bounded
  let DH : ℝ → Euc d → ℝ := fun s x ↦
    ⟪P.gradP x (Du x + s • ∇ vbar x) (m x + s * ηbar x), ∇ vbar x⟫_ℝ +
      P.derivM x (Du x + s • ∇ vbar x) (m x + s * ηbar x) * ηbar x
  let DMG : ℝ → Euc d → Euc d := fun s x ↦
    ηbar x • P.gradP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) +
      (m x + s * ηbar x) • P.hessPP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) (∇ vbar x) +
      ((m x + s * ηbar x) * ηbar x) • P.derivPM x (Du x + s • ∇ vbar x) (m x + s * ηbar x)
  have hDH0_Lp : MemLp (DH 0) (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
    have h1 := (eLpNorm_toReal_le_of_mul_bound hMv_nn
      (continuous_inner.comp_aestronglyMeasurable
        (hgp0_r'.aestronglyMeasurable.prodMk hDvc.aestronglyMeasurable))
      (fun x ↦ by
        let gp := P.gradP x (Du x) (m x)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm gp (∇ vbar x)).trans
          ((mul_le_mul_of_nonneg_left (hDv_bd x) (norm_nonneg gp)).trans_eq (mul_comm _ _)))
      hgp0_r'.eLpNorm_lt_top).1
    have h2 := (memLp_bounded_smul hMη_nn hηc hη_bd hdm0_r').1
    have hfun : DH 0 = fun x ↦ ⟪P.gradP x (Du x) (m x), ∇ vbar x⟫_ℝ +
        ηbar x • P.derivM x (Du x) (m x) := by
      funext x; dsimp [DH]; simp only [zero_smul, add_zero, zero_mul]; ring
    rw [hfun]; exact h1.add h2
  have hDMG0_Lp : MemLp (DMG 0) (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) := by
    have h1 := (memLp_bounded_smul hMη_nn hηc hη_bd hgp0_γ').1
    have h2 := (memLp_bounded_clm_apply hMv_nn hDvc hDv_bd hhess0_γ').1
    have h3 := (memLp_bounded_smul hMη_nn hηc hη_bd hdpm0_γ').1
    have hfun : DMG 0 = fun x ↦ ηbar x • P.gradP x (Du x) (m x) +
        (m x • P.hessPP x (Du x) (m x)) (∇ vbar x) +
        ηbar x • (m x • P.derivPM x (Du x) (m x)) := by
      funext x; dsimp [DMG]
      rw [zero_smul, add_zero, zero_mul, add_zero, smul_apply, mul_smul,
        smul_comm (m x) (ηbar x)]
    rw [hfun]; exact (h1.add h2).add h3
  have hη_Lr : MemLp ηbar (ENNReal.ofReal r) (torusMeasure d) :=
    (hηbar.of_le bot_le).memLp (ENNReal.ofReal r)
  have hDv_Lγ : MemLp (∇ vbar) (ENNReal.ofReal γ) (torusMeasure d) := hDvcd.memLp (ENNReal.ofReal γ)
  have hlin_int : Integrable (fun x ↦
      (m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) +
      (u x - u_t x) * ηbar x +
      ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) (torusMeasure d) := by
    have h0 := integrable_statLinForm_integrand hr hγ h9 hm_Lr hw.1 hu_W1γ hw.2.1 hgp0_r' hgp0_γ'
      hdm0_r' hhess0_γ' hdpm0_γ' hηbar hvbar
    refine h0.congr (ae_of_all _ fun x ↦ ?_)
    dsimp [DH, DMG, Du, Du_t]
    simp only [zero_smul, add_zero, zero_mul, sub_sub, add_assoc]
  let Q_sq : Euc d → ℝ := fun x ↦
    ηbar x * (-vbar x + P.a x * Δ vbar x - DH 0 x) + vbar x * ηbar x +
      ⟪∇ vbar x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ
  have hQ_sq_int : Integrable Q_sq (torusMeasure d) := by
    have hB0 : MemLp (fun x ↦ -vbar x + P.a x * Δ vbar x - DH 0 x)
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
      (((hvbar.of_le bot_le).neg.add ((P.ha.of_le bot_le).mul hlap_v)).memLp _).sub hDH0_Lp
    have haη_cd : IsPeriodicContDiff 1 (∇ (fun y ↦ P.a y * ηbar y)) :=
      (show IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) _ by
        rw [one_add_one_eq_two]; exact P.ha.mul hηbar).gradient_periodic
    have hG0 : MemLp (fun x ↦ ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x)
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) :=
      ((haη_cd.of_le bot_le).memLp _).add hDMG0_Lp
    exact ((integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hη_Lr hB0).add
      (integrable_periodicContDiff_smul ((hvbar.of_le bot_le).mul (hηbar.of_le bot_le))
        (integrable_const 1) |>.congr (ae_of_all _ fun _ ↦ by ring))).add
      (integrable_bilin_of_holder (innerSL ℝ) hcγ hDv_Lγ hG0)
  let C_sq : ℝ := (∫ x in unitCube d, ‖Q_sq x‖) + 1
  have hC_sq : 0 < C_sq := by
    have : 0 ≤ ∫ x in unitCube d, ‖Q_sq x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  let M_m : ℝ := (eLpNorm (fun x ↦ m x - m_t x) (ENNReal.ofReal r) (torusMeasure d)).toReal +
    (eLpNorm ηbar (ENNReal.ofReal r) (torusMeasure d)).toReal + 1
  let M_Du : ℝ := (eLpNorm (fun x ↦ Du x - Du_t x) (ENNReal.ofReal γ) (torusMeasure d)).toReal +
    (eLpNorm (∇ vbar) (ENNReal.ofReal γ) (torusMeasure d)).toReal + 1
  have hM_m_pos : 0 < M_m := by positivity
  have hM_Du_pos : 0 < M_Du := by positivity
  refine eq_zero_of_abs_le fun α hα ↦ ?_
  let δ_err : ℝ := α / (4 * (M_m * (Mv + Mη + 1) + M_Du * (Mη + Mv + Mη + 1) + 1))
  have hδ_err : 0 < δ_err := by positivity
  obtain ⟨epsBar, hepsBar, _, h10_1, h10_2, h10_3, h10_4, h10_5⟩ := h10 ηbar vbar hηbar hvbar
  have hδ_pos := ENNReal.ofReal_pos.mpr hδ_err
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.eventually_nhds_iff.mp (h10_1.eventually (Iio_mem_nhds hδ_pos))
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.eventually_nhds_iff.mp (h10_2.eventually (Iio_mem_nhds hδ_pos))
  obtain ⟨δ3, hδ3, hb3⟩ := Metric.eventually_nhds_iff.mp (h10_3.eventually (Iio_mem_nhds hδ_pos))
  obtain ⟨δ4, hδ4, hb4⟩ := Metric.eventually_nhds_iff.mp (h10_4.eventually (Iio_mem_nhds hδ_pos))
  obtain ⟨δ5, hδ5, hb5⟩ := Metric.eventually_nhds_iff.mp (h10_5.eventually (Iio_mem_nhds hδ_pos))
  let δ_min : ℝ := min δ1 (min δ2 (min δ3 (min δ4 δ5)))
  have hδ_min : 0 < δ_min := lt_min hδ1 (lt_min hδ2 (lt_min hδ3 (lt_min hδ4 hδ5)))
  let ε₄ : ℝ := Classical.choose h4
  have hε₄ : 0 < ε₄ := (Classical.choose_spec h4).1
  let hηbar_W1 : MemPeriodicW1p (ENNReal.ofReal r₁) ηbar :=
    (hηbar.of_le (by simp)).memPeriodicW1p (ENNReal.ofReal r₁)
  let hvbar_W1 : MemPeriodicW1p (ENNReal.ofReal γ₁) vbar :=
    (hvbar.of_le (by simp)).memPeriodicW1p (ENNReal.ofReal γ₁)
  let C_w1 : ℝ := periodicW1pNorm d (ENNReal.ofReal r₁) ηbar +
    periodicW1pNorm d (ENNReal.ofReal γ₁) vbar + 1
  have hC_w1 : 0 < C_w1 := by
    have h1n := periodicW1pNorm_nonneg d (ENNReal.ofReal r₁) ηbar
    have h2n := periodicW1pNorm_nonneg d (ENNReal.ofReal γ₁) vbar
    linarith
  let eps_star : ℝ := min 1 (min (c₀ / (2 * (Mη + 1))) (min (ε₄ / C_w1)
    (min (epsBar / 2) (min (δ_min / 2) (α / (4 * C_sq))))))
  have heps_star : 0 < eps_star := by positivity
  have hkey : ∀ ε : ℝ, |ε| = eps_star →
      0 ≤ ε * statLinForm P m u m_t u_t ηbar vbar + |ε| * α := by
    intro ε hε_abs
    have hε_le1 : |ε| ≤ 1 := hε_abs.le.trans (min_le_left _ _)
    have hε_c0 : |ε| ≤ c₀ / (2 * (Mη + 1)) :=
      hε_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_w1 : |ε| ≤ ε₄ / C_w1 :=
      hε_abs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_δ : |ε| ≤ δ_min / 2 :=
      hε_abs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hε_sq : |ε| ≤ α / (4 * C_sq) :=
      hε_abs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hbound_c0 : (c₀ / (2 * (Mη + 1))) * Mη ≤ c₀ / 2 := by
      have hden : (0 : ℝ) < Mη + 1 := by linarith
      calc (c₀ / (2 * (Mη + 1))) * Mη = (c₀ / 2) * (Mη / (Mη + 1)) := by field_simp
        _ ≤ (c₀ / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hden).mpr (by linarith)) (by linarith)
        _ = c₀ / 2 := mul_one _
    have hm_line_pos : ∀ s : ℝ, |s| ≤ |ε| → ∀ᵐ x ∂torusMeasure d, c₀ / 2 ≤ m x + s * ηbar x := by
      intro s hs
      filter_upwards [hm_c₀] with x hx
      have hbd_s : |s * ηbar x| ≤ c₀ / 2 := by
        calc |s * ηbar x| = |s| * ‖ηbar x‖ := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ |ε| * Mη := mul_le_mul hs (hη_bd x) (norm_nonneg _) (abs_nonneg ε)
          _ ≤ (c₀ / (2 * (Mη + 1))) * Mη := mul_le_mul_of_nonneg_right hε_c0 hMη_nn
          _ ≤ c₀ / 2 := hbound_c0
      linarith [(abs_le.mp hbd_s).1]
    have hηε_W1 : MemPeriodicW1p (ENNReal.ofReal r₁) (fun x ↦ m x + ε * ηbar x) :=
      hstrong.1.add (hηbar_W1.smul ε)
    have hvε_W1 : MemPeriodicW1p (ENNReal.ofReal γ₁) (fun x ↦ u x + ε * vbar x) :=
      hstrong.2.1.add (hvbar_W1.smul ε)
    have hεc : IsPeriodicContDiff 2 (fun _ : Euc d ↦ ε) := ⟨contDiff_const, fun _ _ ↦ rfl⟩
    have hvε_W2 : MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r))
        (fun x ↦ u x + ε * vbar x) :=
      hu_W2.add (hεc.mul hvbar).memPeriodicW2p
    have hnear_ε : periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ m x - (m x + ε * ηbar x)) +
        periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ u x - (u x + ε * vbar x)) ≤ ε₄ := by
      have h1_eq : (fun x ↦ m x - (m x + ε * ηbar x)) = fun x ↦ (-ε) * ηbar x := by
        funext x; ring
      have h2_eq : (fun x ↦ u x - (u x + ε * vbar x)) = fun x ↦ (-ε) * vbar x := by
        funext x; ring
      rw [h1_eq, h2_eq, periodicW1pNorm_const_mul (-ε) hηbar_W1,
        periodicW1pNorm_const_mul (-ε) hvbar_W1, abs_neg]
      calc |ε| * periodicW1pNorm d (ENNReal.ofReal r₁) ηbar +
            |ε| * periodicW1pNorm d (ENNReal.ofReal γ₁) vbar
          ≤ |ε| * C_w1 := by
            have : |ε| * periodicW1pNorm d (ENNReal.ofReal r₁) ηbar +
                |ε| * periodicW1pNorm d (ENNReal.ofReal γ₁) vbar =
                |ε| * (periodicW1pNorm d (ENNReal.ofReal r₁) ηbar +
                  periodicW1pNorm d (ENNReal.ofReal γ₁) vbar) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (by dsimp [C_w1]; linarith) (abs_nonneg ε)
        _ ≤ (ε₄ / C_w1) * C_w1 := mul_le_mul_of_nonneg_right hε_w1 hC_w1.le
        _ = ε₄ := div_mul_cancel₀ _ hC_w1.ne'
    have hsub_ε := subtracted_var_ineq h1 h2 h4 h9 h12 hstrong hw hηε_W1 hvε_W1 hvε_W2
      ⟨c₀ / 2, half_pos hc₀, hm_line_pos ε le_rfl⟩ hnear_ε
    have hM_m_ε : (eLpNorm (fun x ↦ m x + ε * ηbar x - m_t x) (ENNReal.ofReal r)
        (torusMeasure d)).toReal ≤ M_m := by
      have heq : (fun x ↦ m x + ε * ηbar x - m_t x) = fun x ↦ (m x - m_t x) + ε * ηbar x := by
        funext x; ring
      rw [heq]
      calc (eLpNorm (fun x ↦ (m x - m_t x) + ε * ηbar x) (ENNReal.ofReal r)
            (torusMeasure d)).toReal
          ≤ (eLpNorm (fun x ↦ m x - m_t x) (ENNReal.ofReal r) (torusMeasure d)).toReal +
            (eLpNorm (fun x ↦ ε * ηbar x) (ENNReal.ofReal r) (torusMeasure d)).toReal :=
            eLpNorm_toReal_add_le hr1_le (hm_Lr.sub hw.1) (hη_Lr.const_mul ε)
        _ ≤ (eLpNorm (fun x ↦ m x - m_t x) (ENNReal.ofReal r) (torusMeasure d)).toReal +
            1 * (eLpNorm ηbar (ENNReal.ofReal r) (torusMeasure d)).toReal := by
            gcongr
            change (eLpNorm (ε • ηbar) (ENNReal.ofReal r) (torusMeasure d)).toReal ≤ _
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, Real.norm_eq_abs,
              ENNReal.toReal_ofReal (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right hε_le1 ENNReal.toReal_nonneg
        _ ≤ M_m := by dsimp [M_m]; linarith
    have hM_Du_ε : (eLpNorm (fun x ↦ Du x + ε • ∇ vbar x - Du_t x) (ENNReal.ofReal γ)
        (torusMeasure d)).toReal ≤ M_Du := by
      have heq : (fun x ↦ Du x + ε • ∇ vbar x - Du_t x) =
          fun x ↦ (Du x - Du_t x) + ε • ∇ vbar x := by
        funext x; abel
      rw [heq]
      calc (eLpNorm (fun x ↦ (Du x - Du_t x) + ε • ∇ vbar x) (ENNReal.ofReal γ)
            (torusMeasure d)).toReal
          ≤ (eLpNorm (fun x ↦ Du x - Du_t x) (ENNReal.ofReal γ) (torusMeasure d)).toReal +
            (eLpNorm (fun x ↦ ε • ∇ vbar x) (ENNReal.ofReal γ) (torusMeasure d)).toReal :=
            eLpNorm_toReal_add_le hγ1_le (hu_W1γ.memLp_grad.sub hw.2.1.memLp_grad)
              (hDv_Lγ.const_smul ε)
        _ ≤ (eLpNorm (fun x ↦ Du x - Du_t x) (ENNReal.ofReal γ) (torusMeasure d)).toReal +
            1 * (eLpNorm (∇ vbar) (ENNReal.ofReal γ) (torusMeasure d)).toReal := by
            gcongr
            change (eLpNorm (ε • ∇ vbar) (ENNReal.ofReal γ) (torusMeasure d)).toReal ≤ _
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, Real.norm_eq_abs,
              ENNReal.toReal_ofReal (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right hε_le1 ENNReal.toReal_nonneg
        _ ≤ M_Du := by dsimp [M_Du]; linarith
    have h10_s : ∀ s : ℝ, |s| ≤ |ε| →
        eLpNorm (fun x ↦ P.gradP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) -
            P.gradP x (Du x) (m x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun x ↦ P.gradP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) -
            P.gradP x (Du x) (m x))
          (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun x ↦ P.derivM x (Du x + s • ∇ vbar x) (m x + s * ηbar x) -
            P.derivM x (Du x) (m x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun x ↦ (m x + s * ηbar x) •
              P.hessPP x (Du x + s • ∇ vbar x) (m x + s * ηbar x) -
            m x • P.hessPP x (Du x) (m x))
          (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun x ↦ (m x + s * ηbar x) •
              P.derivPM x (Du x + s • ∇ vbar x) (m x + s * ηbar x) -
            m x • P.derivPM x (Du x) (m x))
          (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ≤ ENNReal.ofReal δ_err := by
      intro s hs
      have hds : dist s 0 < δ_min := by
        rw [Real.dist_eq, sub_zero]
        exact hs.trans_lt (hε_δ.trans_lt (half_lt_self hδ_min))
      refine ⟨(hb1 (hds.trans_le (min_le_left _ _))).le,
        (hb2 (hds.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le,
        (hb3 (hds.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))))).le,
        (hb4 (hds.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))).le,
        (hb5 (hds.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))).le⟩
    have hsl := stat_line_slice_bounds hr hγ hm_Lr hw.1 hu_W1γ hw.2.1 hgp0_r' hgp0_γ' hdm0_r'
      hhess0_γ' hdpm0_γ' hηbar hvbar hMη_nn hMv_nn hη_bd hDv_bd hM_m_ε hM_Du_ε hδ_err
      (fun s hs ↦ (hm_line_pos s hs).mono fun _ hx ↦ lt_of_lt_of_le (half_pos hc₀) hx) h10_s
    have hgrad_vε : periodicWeakGrad (fun x ↦ u x + ε * vbar x) =ᵐ[torusMeasure d]
        fun x ↦ Du x + ε • ∇ vbar x := by
      have ha2 := periodicWeakGrad_smul_ae_eq ε (hvbar1.memPeriodicW1p (ENNReal.ofReal γ))
      have ha3 := hvbar1.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq
      have hm1 : MemPeriodicW1p (ENNReal.ofReal γ) (fun x ↦ ε * vbar x) :=
        (hvbar1.memPeriodicW1p (ENNReal.ofReal γ)).smul ε
      have ha4 := periodicWeakGrad_add_ae_eq hu_W1γ hm1
      filter_upwards [ha4, ha2, ha3] with x hx4 hx2 hx3
      rw [hx4, hx2, hx3]
    have hlap_vε : periodicWeakLaplacian (fun x ↦ u x + ε * vbar x) - periodicWeakLaplacian u
        =ᵐ[torusMeasure d] fun x ↦ ε * Δ vbar x := by
      have hm2 : MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r)) (fun x ↦ ε * vbar x) :=
        (hεc.mul hvbar).memPeriodicW2p
      have ha1 := periodicWeakLaplacian_add_ae_eq hu_W2 hm2
      have ha2 := periodicWeakLaplacian_smul_ae_eq ε
        (hvbar.memPeriodicW2p : MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r)) vbar)
      have ha3 := isPeriodicContDiff_periodicWeakLaplacian_ae_eq hvbar
      filter_upwards [ha1, ha2, ha3] with x hx1 hx2 hx3
      simp only [Pi.sub_apply]
      rw [hx1, add_sub_cancel_left, hx2, hx3]
    have hgrad_amε : periodicWeakGrad (fun y ↦ P.a y * ((m y + ε * ηbar y) - m y))
        =ᵐ[torusMeasure d] fun x ↦ ε • ∇ (fun y ↦ P.a y * ηbar y) x := by
      have heq_am : (fun y ↦ P.a y * ((m y + ε * ηbar y) - m y)) =
          fun y ↦ ε * (P.a y * ηbar y) := funext fun y ↦ by ring
      have haη : IsPeriodicContDiff 1 (fun y ↦ P.a y * ηbar y) :=
        (P.ha.of_le (by simp)).mul (hηbar.of_le (by simp))
      have heq_wg : HasPeriodicWeakGrad (fun y ↦ ε * (P.a y * ηbar y))
          (fun x ↦ ε • ∇ (fun y ↦ P.a y * ηbar y) x) := haη.hasPeriodicWeakGrad.smul ε
      rw [heq_am]
      exact heq_wg.periodicWeakGrad_ae_eq
    have hftc : ∀ᵐ x ∂torusMeasure d,
        P.H x (Du x + ε • ∇ vbar x) (m x + ε * ηbar x) - P.H x (Du x) (m x) =
          ε * ∫ t in (0 : ℝ)..1, DH (t * ε) x ∧
        (m x + ε * ηbar x) • P.gradP x (Du x + ε • ∇ vbar x) (m x + ε * ηbar x) -
            m x • P.gradP x (Du x) (m x) =
          ε • ∫ t in (0 : ℝ)..1, DMG (t * ε) x ∧
        IntervalIntegrable (fun t ↦ DH (t * ε) x) volume 0 1 ∧
        IntervalIntegrable (fun t ↦ DMG (t * ε) x) volume 0 1 := by
      filter_upwards [hm_c₀] with x hx_c0
      have hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m x + (t * ε) * ηbar x := by
        intro t ht
        have hbd : |t * ε * ηbar x| ≤ c₀ / 2 := by
          rw [abs_mul, abs_mul, ← Real.norm_eq_abs (ηbar x), abs_of_nonneg ht.1]
          calc t * |ε| * ‖ηbar x‖ ≤ 1 * |ε| * Mη :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ε))
                (hη_bd x) (norm_nonneg _) (by positivity)
            _ = |ε| * Mη := by rw [one_mul]
            _ ≤ (c₀ / (2 * (Mη + 1))) * Mη := mul_le_mul_of_nonneg_right hε_c0 hMη_nn
            _ ≤ c₀ / 2 := hbound_c0
        linarith [(abs_le.mp hbd).1]
      have hH := statLine_H_ftc P x (Du x) (∇ vbar x) (m x) (ηbar x) ε hm_x
      have hMG := statLine_MG_ftc P x (Du x) (∇ vbar x) (m x) (ηbar x) ε hm_x
      exact ⟨hH.1, hMG.1, hH.2, hMG.2⟩
    have hpt_eq : ∀ᵐ x ∂torusMeasure d,
        ((m x + ε * ηbar x - m_t x) * (u x - (u x + ε * vbar x) +
            P.a x * (periodicWeakLaplacian (fun y ↦ u y + ε * vbar y) x -
              periodicWeakLaplacian u x) -
            (P.H x (periodicWeakGrad (fun y ↦ u y + ε * vbar y) x) (m x + ε * ηbar x) -
              P.H x (Du x) (m x))) +
          ((u x + ε * vbar x) - u_t x) * ((m x + ε * ηbar x) - m x) +
          ⟪periodicWeakGrad (fun y ↦ u y + ε * vbar y) x - Du_t x,
            periodicWeakGrad (fun y ↦ P.a y * ((m y + ε * ηbar y) - m y)) x +
              ((m x + ε * ηbar x) • P.gradP x (periodicWeakGrad (fun y ↦ u y + ε * vbar y) x)
                  (m x + ε * ηbar x) -
                m x • P.gradP x (Du x) (m x))⟫_ℝ) =
        ε * (((m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) + (u x - u_t x) * ηbar x +
            ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) +
          ε * Q_sq x -
          (∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)) +
          (∫ t in (0 : ℝ)..1, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)) := by
      filter_upwards [hgrad_vε, hlap_vε, hgrad_amε, hftc] with x hgv hlp hga
        ⟨hH, hMG, hDHii, hDMGii⟩
      have hlp' : periodicWeakLaplacian (fun y ↦ u y + ε * vbar y) x - periodicWeakLaplacian u x =
          ε * Δ vbar x := by simpa only [Pi.sub_apply] using hlp
      have hI_H : (m x + ε * ηbar x - m_t x) * (∫ t in (0 : ℝ)..1, DH (t * ε) x) -
          (m x + ε * ηbar x - m_t x) * DH 0 x =
          ∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x) := by
        have hsub_eq : (∫ t in (0 : ℝ)..1, DH (t * ε) x) - DH 0 x =
            ∫ t in (0 : ℝ)..1, (DH (t * ε) x - DH 0 x) := by
          rw [intervalIntegral.integral_sub hDHii intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
        rw [← mul_sub, hsub_eq, intervalIntegral.integral_const_mul]
      have hI_G : ⟪Du x + ε • ∇ vbar x - Du_t x, ∫ t in (0 : ℝ)..1, DMG (t * ε) x⟫_ℝ -
          ⟪Du x + ε • ∇ vbar x - Du_t x, DMG 0 x⟫_ℝ =
          ∫ t in (0 : ℝ)..1, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ := by
        rw [← inner_sub_right]
        have hsub_eq : (∫ t in (0 : ℝ)..1, DMG (t * ε) x) - DMG 0 x =
            ∫ t in (0 : ℝ)..1, (DMG (t * ε) x - DMG 0 x) := by
          rw [intervalIntegral.integral_sub hDMGii intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
        rw [hsub_eq, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact (((innerSL ℝ (E := Euc d)) (Du x + ε • ∇ vbar x - Du_t x)).integral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (hDMGii.sub intervalIntegrable_const))).symm
      have hDu_sub : Du x + ε • ∇ vbar x - Du_t x = (Du x - Du_t x) + ε • ∇ vbar x := by abel
      rw [hgv, hlp', hga, hH, hMG]
      rw [hDu_sub] at hI_G ⊢
      dsimp only [Q_sq]
      exact algebra_statLine_pt hI_H hI_G
    have hprod_meas := prod_aemeasurable_line hm_Lr.aestronglyMeasurable.aemeasurable
      hu_W1γ.memLp_grad.aestronglyMeasurable.aemeasurable hηc hDvc ε
    have hprod_mem : ∀ᵐ p ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (torusMeasure d)),
        (p.2, Du p.2 + (p.1 * ε) • ∇ vbar p.2, m p.2 + (p.1 * ε) * ηbar p.2) ∈
          posPhaseDomain d := by
      filter_upwards [ae_Ioc_prod_of_ae_torus hm_c₀] with p ⟨ht, hx_c0⟩
      refine ⟨trivial, trivial, ?_⟩
      have hbd : |p.1 * ε * ηbar p.2| ≤ c₀ / 2 := by
        rw [abs_mul, abs_mul, ← Real.norm_eq_abs (ηbar p.2), abs_of_nonneg ht.1.le]
        calc p.1 * |ε| * ‖ηbar p.2‖ ≤ 1 * |ε| * Mη :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ε))
              (hη_bd p.2) (norm_nonneg _) (by positivity)
          _ = |ε| * Mη := by rw [one_mul]
          _ ≤ (c₀ / (2 * (Mη + 1))) * Mη := mul_le_mul_of_nonneg_right hε_c0 hMη_nn
          _ ≤ c₀ / 2 := hbound_c0
      change 0 < m p.2 + (p.1 * ε) * ηbar p.2
      linarith [(abs_le.mp hbd).1, hx_c0, hc₀]
    have hG1_asm : AEStronglyMeasurable
        (fun p : ℝ × Euc d ↦ (m p.2 + ε * ηbar p.2 - m_t p.2) * (DH (p.1 * ε) p.2 - DH 0 p.2))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (torusMeasure d)) := by
      have hm_d := aestronglyMeasurable_prod_snd_torus
        ((hm_Lr.add (hη_Lr.const_mul ε)).sub hw.1).aestronglyMeasurable
      have hDH_s := aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseDomain d)
        (continuousOn_DH_pos P hηc hDvc) hprod_meas hprod_mem
      have hDH0_s := aestronglyMeasurable_prod_snd_torus hDH0_Lp.aestronglyMeasurable
      exact hm_d.mul (hDH_s.sub hDH0_s)
    have hG2_asm : AEStronglyMeasurable
        (fun p : ℝ × Euc d ↦ ⟪Du p.2 + ε • ∇ vbar p.2 - Du_t p.2,
          DMG (p.1 * ε) p.2 - DMG 0 p.2⟫_ℝ)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (torusMeasure d)) := by
      have hDu_d := aestronglyMeasurable_prod_snd_torus
        ((hu_W1γ.memLp_grad.add (hDv_Lγ.const_smul ε)).sub hw.2.1.memLp_grad).aestronglyMeasurable
      have hDMG_s := aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseDomain d)
        (continuousOn_DMG_pos P hηc hDvc) hprod_meas hprod_mem
      have hDMG0_s := aestronglyMeasurable_prod_snd_torus hDMG0_Lp.aestronglyMeasurable
      exact continuous_inner.comp_aestronglyMeasurable (hDu_d.prodMk (hDMG_s.sub hDMG0_s))
    have hG1_int : Integrable (Function.uncurry fun t x ↦
        (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (torusMeasure d)) := by
      rw [Set.uIoc_of_le zero_le_one]
      exact prod_integrable_of_aestronglyMeasurable_of_slice_bound hG1_asm
        (fun t ht ↦ (hsl t ht).1.1) (fun t ht ↦ (hsl t ht).1.2)
    have hG2_int : Integrable (Function.uncurry fun t x ↦
        ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (torusMeasure d)) := by
      rw [Set.uIoc_of_le zero_le_one]
      exact prod_integrable_of_aestronglyMeasurable_of_slice_bound hG2_asm
        (fun t ht ↦ (hsl t ht).2.1) (fun t ht ↦ (hsl t ht).2.2)
    have hI1_swap : ∫ x in unitCube d,
          (∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)) =
        ∫ t in (0 : ℝ)..1,
          ∫ x in unitCube d, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x) :=
      (MeasureTheory.intervalIntegral_integral_swap hG1_int).symm
    have hI2_swap : ∫ x in unitCube d,
          (∫ t in (0 : ℝ)..1, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ) =
        ∫ t in (0 : ℝ)..1,
          ∫ x in unitCube d, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ :=
      (MeasureTheory.intervalIntegral_integral_swap hG2_int).symm
    have hI1_int_x : Integrable (fun x ↦
        ∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x))
        (torusMeasure d) := by
      simpa [intervalIntegral.integral_of_le zero_le_one] using
        (show Integrable (Function.uncurry fun x t ↦
          (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x))
          ((torusMeasure d).prod (volume.restrict (Set.Ioc 0 1))) from by
          rw [Set.uIoc_of_le zero_le_one] at hG1_int; exact hG1_int.swap).integral_prod_left
    have hI2_int_x : Integrable (fun x ↦
        ∫ t in (0 : ℝ)..1, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
        (torusMeasure d) := by
      simpa [intervalIntegral.integral_of_le zero_le_one] using
        (show Integrable (Function.uncurry fun x t ↦
          ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
          ((torusMeasure d).prod (volume.restrict (Set.Ioc 0 1))) from by
          rw [Set.uIoc_of_le zero_le_one] at hG2_int; exact hG2_int.swap).integral_prod_left
    have hI1_bd : |∫ t in (0 : ℝ)..1,
        ∫ x in unitCube d, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)| ≤
        M_m * ((Mv + Mη) * δ_err) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi : Integrable (fun t ↦ ∫ x in unitCube d,
          (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x))
          (volume.restrict (Set.Ioc 0 1)) := by
        rw [Set.uIoc_of_le zero_le_one] at hG1_int
        exact hG1_int.integral_prod_left
      refine (integral_mono_ae hi.norm (integrable_const (M_m * ((Mv + Mη) * δ_err)))
          ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (norm_integral_le_integral_norm _).trans (hsl t ht).1.2
      · simp [Measure.real, Real.volume_Ioc]
    have hI2_bd : |∫ t in (0 : ℝ)..1,
        ∫ x in unitCube d, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ| ≤
        M_Du * ((Mη + Mv + Mη) * δ_err) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi : Integrable (fun t ↦ ∫ x in unitCube d,
          ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
          (volume.restrict (Set.Ioc 0 1)) := by
        rw [Set.uIoc_of_le zero_le_one] at hG2_int
        exact hG2_int.integral_prod_left
      refine (integral_mono_ae hi.norm (integrable_const (M_Du * ((Mη + Mv + Mη) * δ_err)))
          ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (norm_integral_le_integral_norm _).trans (hsl t ht).2.2
      · simp [Measure.real, Real.volume_Ioc]
    have hsq_bd : |ε * (∫ x in unitCube d, Q_sq x)| ≤ |ε| * C_sq := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
      have h1 : ‖∫ x, Q_sq x ∂torusMeasure d‖ ≤ ∫ x, ‖Q_sq x‖ ∂torusMeasure d :=
        norm_integral_le_integral_norm Q_sq
      rw [Real.norm_eq_abs] at h1
      change |∫ x in unitCube d, Q_sq x| ≤ ∫ x in unitCube d, ‖Q_sq x‖ at h1
      linarith [show C_sq = (∫ x in unitCube d, ‖Q_sq x‖) + 1 from rfl]
    have hlin_eq : statLinForm P m u m_t u_t ηbar vbar =
        ∫ x in unitCube d, ((m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) +
          (u x - u_t x) * ηbar x + ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [DH, DMG, Du, Du_t]
      simp only [zero_smul, add_zero, zero_mul, sub_sub, add_assoc]
    let R_val : ℝ := ε * (∫ x in unitCube d, Q_sq x) -
      (∫ t in (0 : ℝ)..1, ∫ x in unitCube d,
        (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)) +
      (∫ t in (0 : ℝ)..1, ∫ x in unitCube d,
        ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
    have hsplit_int : ∫ x in unitCube d,
          ε * (((m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) + (u x - u_t x) * ηbar x +
              ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) +
            ε * Q_sq x -
            (∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)) +
            (∫ t in (0 : ℝ)..1, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)) =
        ε * (statLinForm P m u m_t u_t ηbar vbar + R_val) := by
      change ∫ x, _ ∂torusMeasure d = _
      rw [integral_const_mul]
      congr 1
      have h12 : Integrable (fun x ↦ ((m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) +
          (u x - u_t x) * ηbar x + ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) +
          ε * Q_sq x) (torusMeasure d) := hlin_int.add (hQ_sq_int.const_mul ε)
      change (∫ x, ((((m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) +
          (u x - u_t x) * ηbar x + ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) +
          ε * Q_sq x) -
          (∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x))) +
          (∫ t in (0 : ℝ)..1, ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)
          ∂torusMeasure d) = _
      have h12sub : Integrable (fun x ↦ (((m x - m_t x) * (-vbar x + P.a x * Δ vbar x - DH 0 x) +
          (u x - u_t x) * ηbar x + ⟪Du x - Du_t x, ∇ (fun y ↦ P.a y * ηbar y) x + DMG 0 x⟫_ℝ) +
          ε * Q_sq x) -
          (∫ t in (0 : ℝ)..1, (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)))
          (torusMeasure d) := h12.sub hI1_int_x
      rw [integral_add h12sub hI2_int_x, integral_sub h12 hI1_int_x,
        integral_add hlin_int (hQ_sq_int.const_mul ε), integral_const_mul]
      dsimp only [R_val]
      change ((∫ x in unitCube d, _) + ε * (∫ x in unitCube d, Q_sq x) -
          (∫ x in unitCube d, (∫ t in (0 : ℝ)..1,
            (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)))) +
          (∫ x in unitCube d, (∫ t in (0 : ℝ)..1,
            ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ)) = _
      rw [hlin_eq, hI1_swap, hI2_swap]
      ring
    have hsub_ε' : 0 ≤ ε * (statLinForm P m u m_t u_t ηbar vbar + R_val) := by
      rw [← hsplit_int]
      exact hsub_ε.trans_eq (integral_congr_ae hpt_eq)
    have hR_bd : |R_val| ≤ α := by
      have h1_le : |ε| * C_sq ≤ α / 4 := by
        calc |ε| * C_sq ≤ (α / (4 * C_sq)) * C_sq := mul_le_mul_of_nonneg_right hε_sq hC_sq.le
          _ = α / 4 := by field_simp
      have h2_le : M_m * ((Mv + Mη) * δ_err) + M_Du * ((Mη + Mv + Mη) * δ_err) ≤ α / 4 := by
        have hden : (0 : ℝ) < M_m * (Mv + Mη + 1) + M_Du * (Mη + Mv + Mη + 1) + 1 := by positivity
        have hs1 : M_m * (Mv + Mη) ≤ M_m * (Mv + Mη + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_m_pos.le
        have hs2 : M_Du * (Mη + Mv + Mη) ≤ M_Du * (Mη + Mv + Mη + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_Du_pos.le
        calc M_m * ((Mv + Mη) * δ_err) + M_Du * ((Mη + Mv + Mη) * δ_err)
            = (M_m * (Mv + Mη) + M_Du * (Mη + Mv + Mη)) * δ_err := by ring
          _ ≤ (M_m * (Mv + Mη + 1) + M_Du * (Mη + Mv + Mη + 1) + 1) * δ_err :=
              mul_le_mul_of_nonneg_right (by linarith) hδ_err.le
          _ = α / 4 := by dsimp [δ_err]; field_simp
      have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
        calc |a - b + c| ≤ |a - b| + |c| := abs_add_le (a - b) c
          _ ≤ (|a| + |b|) + |c| := by gcongr; exact abs_sub a b
          _ = |a| + |b| + |c| := by ring
      have hR_tri : |R_val| ≤ |ε * (∫ x in unitCube d, Q_sq x)| +
          |∫ t in (0 : ℝ)..1, ∫ x in unitCube d,
            (m x + ε * ηbar x - m_t x) * (DH (t * ε) x - DH 0 x)| +
          |∫ t in (0 : ℝ)..1, ∫ x in unitCube d,
            ⟪Du x + ε • ∇ vbar x - Du_t x, DMG (t * ε) x - DMG 0 x⟫_ℝ| := htri _ _ _
      linarith [hsq_bd, hI1_bd, hI2_bd]
    have heq_rem : ε * (statLinForm P m u m_t u_t ηbar vbar + R_val) =
        ε * statLinForm P m u m_t u_t ηbar vbar + ε * R_val := by ring
    have hrem : ε * R_val ≤ |ε| * α :=
      (le_abs_self _).trans ((abs_mul ε R_val).le.trans (mul_le_mul_of_nonneg_left hR_bd
        (abs_nonneg ε)))
    linarith
  have hpos_test := hkey eps_star (abs_of_pos heps_star)
  have hneg_test := hkey (-eps_star) (by rw [abs_neg, abs_of_pos heps_star])
  rw [abs_of_pos heps_star] at hpos_test
  rw [abs_neg, abs_of_pos heps_star] at hneg_test
  have hL1 : -statLinForm P m u m_t u_t ηbar vbar ≤ α :=
    le_of_mul_le_mul_left (by linarith :
      eps_star * (-statLinForm P m u m_t u_t ηbar vbar) ≤ eps_star * α) heps_star
  have hL2 : statLinForm P m u m_t u_t ηbar vbar ≤ α :=
    le_of_mul_le_mul_left (by linarith :
      eps_star * statLinForm P m u m_t u_t ηbar vbar ≤ eps_star * α) heps_star
  exact abs_le.mpr ⟨by linarith, hL2⟩

end StationaryStep2

end Papers.arxiv_2604_00681
