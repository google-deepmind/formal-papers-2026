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

public import Papers.arxiv_2604_00681.StationaryStep2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Weak-Strong Uniqueness for Stationary Second-Order MFGs (`Theorem 1.9` / `\label{Th:uniq-stat}`)

This module completes the formalization of Theorem 1.9 (`\label{Th:uniq-stat}`) for Problem 1
(`\label{Sproblem}`) from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `theorem_1_9_stationary_weak_strong_uniqueness` (`\label{Th:uniq-stat}`): Under
  Assumptions 2.1, 2.2, 2.4, 2.10, 2.9, 2.12, and 2.13, any strong solution `(m, u)` and
  weak solution `(m_t, u_t)` to Problem 1 agree almost everywhere on `𝕋^d`.
* `theorem_1_9_stationary_weak_strong_uniqueness_v2`: `arXiv:2604.00681v2` variant using
  `StatAssump210V2`.
* `StationaryWitnessHelpers` (`StationaryWitness.lean` provides `witness_theorem_1_9_stationary`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Theorem 1.9 (`\label{Th:uniq-stat}`) -/

section Theorem1_9

/-- **Theorem 1.9 (`\label{Th:uniq-stat}`)**: Stationary weak-strong uniqueness for Problem 1
(`\label{Sproblem}`). Under Assumptions 2.1, 2.2, 2.4, 2.10, 2.9, 2.12, and 2.13, any strong
solution `(m, u)` and weak solution `(m_t, u_t)` agree almost everywhere on `𝕋^d`. -/
theorem theorem_1_9_stationary_weak_strong_uniqueness {d : ℕ} {P : StationaryProblem d}
    {r γ r₁ γ₁ : ℝ} {m u m_t u_t : Euc d → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : Assump2_2 m) (h4 : StatAssump24 P r γ r₁ γ₁ m u)
    (h10 : StatAssump210 P r γ m u) (h9 : Assump29 d r γ) (h12 : StatAssump212 P r γ m u)
    (h13 : StatAssump213 P m u)
    (hstrong : IsStationaryStrongSol P r₁ γ₁ m u) (hw : IsStationaryWeakSol P r γ m_t u_t) :
    m =ᵐ[torusMeasure d] m_t ∧ u =ᵐ[torusMeasure d] u_t := by
  have hr : 1 < r := h1.1.1
  have hr1 : r ≤ r₁ := h1.1.2
  have hγ : 1 < γ := h1.2.1
  have hγ1 : γ ≤ γ₁ := h1.2.2
  have hr_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr.le
  have hγ_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := by simpa using ENNReal.ofReal_le_ofReal hγ.le
  have hm_Lr : MemLp m (ENNReal.ofReal r) (torusMeasure d) :=
    (hstrong.1.mono_exponent (ENNReal.ofReal_le_ofReal hr1)).memLp
  have hu_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) u :=
    hstrong.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hγ1)
  obtain ⟨hgp0_r', hgp0_γ', hdm0_r', hhess0_γ', hdpm0_γ'⟩ :=
    memLp_statDerivs_at_strongSol hr hγ h12 hm_Lr
  let Du := periodicWeakGrad u
  let Du_t := periodicWeakGrad u_t
  let z : Euc d → ℝ := fun x ↦ m x - m_t x
  let w : Euc d → ℝ := fun x ↦ u x - u_t x
  have hz_Lr : MemLp z (ENNReal.ofReal r) (torusMeasure d) := hm_Lr.sub hw.1
  have hz_int : Integrable z (torusMeasure d) := hz_Lr.integrable hr_le
  have hw_W1γ : MemPeriodicW1p (ENNReal.ofReal γ) w := hu_W1γ.sub hw.2.1
  have hw_int : Integrable w (torusMeasure d) := hw_W1γ.hasPeriodicWeakGrad.integrable
  have hw_grad_eq : periodicWeakGrad w =ᵐ[torusMeasure d] fun x ↦ Du x - Du_t x :=
    periodicWeakGrad_sub_ae_eq hu_W1γ hw.2.1
  let Dw := periodicWeakGrad w
  obtain ⟨Csob, hCsob_nn, hCsob⟩ := exists_eLpNorm_conj_r_le_W1gamma hr hγ h9
  have hw_Lr' : MemLp w (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
    (hCsob w hw_W1γ).1
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hq1_pos : 0 < statQ1 r γ := zero_lt_one.trans (statQ1_gt_one hr hγ h12.1.1)
  have hq2_pos : 0 < statQ2 r := zero_lt_one.trans (statQ2_gt_one (stat_r_gt_two hr hγ h12.1.1))
  have hq3_pos : 0 < statQ3 r γ := zero_lt_one.trans (statQ3_gt_one hr hγ h12.1.1)
  have hq4_pos : 0 < statQ4 r γ := zero_lt_one.trans (statQ4_gt_one hr hγ h12.1.2)
  have hcr := holderConjugate_conjExponent hr
  have hsum_q1 : r⁻¹ + (statQ1 r γ)⁻¹ + γ⁻¹ = 1 := by dsimp [statQ1]; rw [inv_inv]; ring
  have hsum_q2 : r⁻¹ + (statQ2 r)⁻¹ + r⁻¹ = 1 := by dsimp [statQ2]; rw [inv_inv]; ring
  have hsum_q4 : r⁻¹ + (statQ4 r γ)⁻¹ + γ⁻¹ + γ⁻¹ = 1 := by dsimp [statQ4]; rw [inv_inv]; ring
  have hsum_q3 : r⁻¹ + r⁻¹ + (statQ3 r γ)⁻¹ + γ⁻¹ = 1 := by dsimp [statQ3]; rw [inv_inv]; ring
  let Q_lim : Euc d → ℝ := fun x ↦
    m x * ⟪P.hessPP x (Du x) (m x) (Dw x), Dw x⟫_ℝ +
      m x * ⟪P.derivPM x (Du x) (m x), Dw x⟫_ℝ * z x -
      P.derivM x (Du x) (m x) * z x ^ 2
  have hQ_lim_int : Integrable Q_lim (torusMeasure d) := by
    have h1i := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) hr0 hq2_pos hr0 hsum_q2 hz_Lr h12.2.2.1 hz_Lr
    have h2i := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)) (innerSL ℝ)
      hr0 hq4_pos hγ0 hγ0 hsum_q4 hm_Lr h12.2.2.2.1 hw_W1γ.memLp_grad hw_W1γ.memLp_grad
    have h3i := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hr0 hq3_pos hγ0 hsum_q3 hm_Lr hz_Lr h12.2.2.2.2 hw_W1γ.memLp_grad
    have heq : Q_lim = fun x ↦
        ⟪((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (m x • P.hessPP x (Du x) (m x))) (Dw x), Dw x⟫_ℝ +
        ⟪(m x • z x) • P.derivPM x (Du x) (m x), Dw x⟫_ℝ -
        (z x • P.derivM x (Du x) (m x)) * z x := by
      funext x; dsimp [Q_lim]
      simp only [smul_apply, real_inner_smul_left, mul_smul]
      ring
    rw [heq]
    exact (h2i.1.add h3i.1).sub h1i.1
  have hQ_int_zero : ∫ x in unitCube d, Q_lim x = 0 := by
    refine eq_zero_of_abs_le fun α hα ↦ ?_
    let Nz : ℝ := (eLpNorm z (ENNReal.ofReal r) (torusMeasure d)).toReal
    let Nw : ℝ := (eLpNorm w (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal
    let NDw : ℝ := (eLpNorm Dw (ENNReal.ofReal γ) (torusMeasure d)).toReal
    let Nm : ℝ := (eLpNorm m (ENNReal.ofReal r) (torusMeasure d)).toReal
    let Ngp : ℝ := (eLpNorm (fun x ↦ P.gradP x (Du x) (m x)) (ENNReal.ofReal (statQ1 r γ))
      (torusMeasure d)).toReal
    let Ndm : ℝ := (eLpNorm (fun x ↦ P.derivM x (Du x) (m x)) (ENNReal.ofReal (statQ2 r))
      (torusMeasure d)).toReal
    let Nhpp : ℝ := (eLpNorm (fun x ↦ P.hessPP x (Du x) (m x)) (ENNReal.ofReal (statQ4 r γ))
      (torusMeasure d)).toReal
    let Ndpm : ℝ := (eLpNorm (fun x ↦ P.derivPM x (Du x) (m x)) (ENNReal.ofReal (statQ3 r γ))
      (torusMeasure d)).toReal
    let M_eta : ℝ := Nw + Ngp * NDw + Nz * Ndm + Nm * Ndpm * NDw + 1
    let M_v : ℝ := Nz * Csob + Nz * Ngp + Nm * Nhpp * NDw + 1
    have hM_eta : 0 < M_eta := by positivity
    have hM_v : 0 < M_v := by positivity
    let ε_eta : ℝ := α / (2 * M_eta)
    let ε_v : ℝ := α / (2 * M_v)
    have hε_eta : 0 < ε_eta := by positivity
    have hε_v : 0 < ε_v := by positivity
    obtain ⟨δ1, hδ1, hb1⟩ := tendsto_adaptedEta_eLpNorm P.ha P.ha_pos hr_le ENNReal.ofReal_ne_top
      hz_Lr (ENNReal.ofReal ε_eta) (ENNReal.ofReal_pos.mpr hε_eta)
    obtain ⟨δ2, hδ2, hb2⟩ := tendsto_adaptedV_W1p hγ_le ENNReal.ofReal_ne_top hw_W1γ ε_v hε_v
    let δ : ℝ := min δ1 δ2 / 2
    have hδ : 0 < δ := half_pos (lt_min hδ1 hδ2)
    have hδ_1 : δ < δ1 := (half_lt_self (lt_min hδ1 hδ2)).trans_le (min_le_left _ _)
    have hδ_2 : δ < δ2 := (half_lt_self (lt_min hδ1 hδ2)).trans_le (min_le_right _ _)
    let ηδ := adaptedEta P.a δ hδ z
    let vδ := adaptedV δ hδ w
    have hηδ_cd : IsPeriodicContDiff 2 ηδ := isPeriodicContDiff_adaptedEta P.ha P.ha_pos hδ hz_int
    have hvδ_cd : IsPeriodicContDiff 2 vδ := (isPeriodicContDiff_adaptedV hδ hw_int).of_le (by simp)
    have hlin := stationary_linearized_identity h1 h2 h4 h10 h9 h12 hstrong hw hηδ_cd hvδ_cd
    have hcancel := lemma_2_6_adapted_mollification_cancel P.ha P.ha_pos hr_le ENNReal.ofReal_ne_top
      hγ_le ENNReal.ofReal_ne_top hz_Lr hw_W1γ hδ
    have hlin_int := integrable_statLinForm_integrand hr hγ h9 hm_Lr hw.1 hu_W1γ hw.2.1
      hgp0_r' hgp0_γ' hdm0_r' hhess0_γ' hdpm0_γ' hηδ_cd hvδ_cd
    have hvδ_lap : IsPeriodicContDiff 0 (Δ vδ) :=
      (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) vδ by simpa using hvδ_cd).laplacian_periodic
    have haη_cd : IsPeriodicContDiff 0 (∇ (fun y ↦ P.a y * ηδ y)) :=
      (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) _ by
        simpa using (P.ha.of_le (by simp)).mul (hηδ_cd.of_le (by simp))).gradient_periodic
    have hcancel_int : Integrable (fun x ↦ P.a x * z x * Δ vδ x +
        ⟪Dw x, ∇ (fun y ↦ P.a y * ηδ y) x⟫_ℝ) (torusMeasure d) :=
      (integrable_periodicContDiff_smul ((P.ha.of_le bot_le).mul hvδ_lap)
        hz_int |>.congr (ae_of_all _ fun _ ↦ by ring)).add
        (integrable_inner_periodicContDiff hw_W1γ.hasPeriodicWeakGrad.integrable_grad haη_cd)
    have hηδ_Lr : MemLp ηδ (ENNReal.ofReal r) (torusMeasure d) :=
      (hηδ_cd.of_le bot_le).memLp (ENNReal.ofReal r)
    have hDvδ_cd : IsPeriodicContDiff 0 (∇ vδ) :=
      (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) vδ by
        simpa using hvδ_cd.of_le (by simp)).gradient_periodic
    have hDvδ_Lγ : MemLp (∇ vδ) (ENNReal.ofReal γ) (torusMeasure d) :=
      hDvδ_cd.memLp (ENNReal.ofReal γ)
    have hη_diff_le : (eLpNorm (fun x ↦ ηδ x - z x) (ENNReal.ofReal r) (torusMeasure d)).toReal ≤
        ε_eta := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb1 δ hδ hδ_1)
      rwa [ENNReal.toReal_ofReal hε_eta.le] at h
    have hvδ_W1 : MemPeriodicW1p (ENNReal.ofReal γ) vδ :=
      (hvδ_cd.of_le (by simp)).memPeriodicW1p (ENNReal.ofReal γ)
    have h_vW1 : periodicW1pNorm d (ENNReal.ofReal γ) (vδ - w) ≤ ε_v := hb2 δ hδ hδ_2
    have hvw_grad_ae : (fun x ↦ ∇ vδ x - Dw x) =ᵐ[torusMeasure d] periodicWeakGrad (vδ - w) := by
      have hae1 :=
        (hvδ_W1.hasPeriodicWeakGrad.sub hw_W1γ.hasPeriodicWeakGrad).periodicWeakGrad_ae_eq
      have hae2 := (hvδ_cd.of_le (by simp)).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq
      filter_upwards [hae1, hae2] with x hx1 hx2
      change ∇ vδ x - Dw x = periodicWeakGrad (fun y ↦ vδ y - w y) x
      rw [hx1, hx2]
    have hDv_diff_le :
        (eLpNorm (fun x ↦ ∇ vδ x - Dw x) (ENNReal.ofReal γ) (torusMeasure d)).toReal ≤ ε_v := by
      rw [eLpNorm_congr_ae hvw_grad_ae]
      have hnon : 0 ≤ (eLpNorm (vδ - w) (ENNReal.ofReal γ) (torusMeasure d)).toReal :=
        ENNReal.toReal_nonneg
      rw [periodicW1pNorm_def] at h_vW1
      linarith
    have hv_diff_le : (eLpNorm (fun x ↦ vδ x - w x) (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ Csob * ε_v :=
      (hCsob (vδ - w) (hvδ_W1.sub hw_W1γ)).2.trans
        (mul_le_mul_of_nonneg_left h_vW1 hCsob_nn)
    let eη := fun x ↦ ηδ x - z x
    let ev := fun x ↦ vδ x - w x
    let eDv := fun x ↦ ∇ vδ x - Dw x
    have heη_Lp : MemLp eη (ENNReal.ofReal r) (torusMeasure d) := hηδ_Lr.sub hz_Lr
    have hev_Lp : MemLp ev (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
      (hCsob (vδ - w) (hvδ_W1.sub hw_W1γ)).1
    have heDv_Lp : MemLp eDv (ENNReal.ofReal γ) (torusMeasure d) := hDvδ_Lγ.sub hw_W1γ.memLp_grad
    have hE1 := integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hz_Lr hev_Lp
    have hE2 := integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr.symm hw_Lr' heη_Lp
    have hE3 := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hq1_pos hγ0 hsum_q1 hz_Lr h12.2.1 heDv_Lp
    have hE4 := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hq1_pos hγ0 hsum_q1 heη_Lp h12.2.1 hw_W1γ.memLp_grad
    have hE5 := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) hr0 hq2_pos hr0 hsum_q2 hz_Lr h12.2.2.1 heη_Lp
    have hE6 := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)) (innerSL ℝ)
      hr0 hq4_pos hγ0 hγ0 hsum_q4 hm_Lr h12.2.2.2.1 heDv_Lp hw_W1γ.memLp_grad
    have hE7 := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hr0 hq3_pos hγ0 hsum_q3 hm_Lr heη_Lp h12.2.2.2.2 hw_W1γ.memLp_grad
    have hdiff_eq : (statLinForm P m u m_t u_t ηδ vδ -
          (∫ x in unitCube d, (P.a x * z x * Δ vδ x +
            ⟪Dw x, ∇ (fun y ↦ P.a y * ηδ y) x⟫_ℝ))) -
          (∫ x in unitCube d, Q_lim x) =
        ∫ x in unitCube d, (-((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)) +
          ((ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x)) -
          innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x) (P.gradP x (Du x) (m x))) (eDv x) +
          innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη x) (P.gradP x (Du x) (m x))) (Dw x) -
          (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
            (P.derivM x (Du x) (m x)))) (eη x) +
          innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
            (ContinuousLinearMap.lsmul ℝ ℝ (m x) (P.hessPP x (Du x) (m x))) (eDv x)) (Dw x) +
          innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (m x) (eη x))
            (P.derivPM x (Du x) (m x))) (Dw x)) := by
      change ((∫ x, _ ∂torusMeasure d) - (∫ x, _ ∂torusMeasure d)) - (∫ x, _ ∂torusMeasure d) =
        ∫ x, _ ∂torusMeasure d
      have hlc : Integrable (fun x ↦
          ((m x - m_t x) * (-vδ x + P.a x * Δ vδ x -
              ⟪P.gradP x (periodicWeakGrad u x) (m x), ∇ vδ x⟫_ℝ -
              P.derivM x (periodicWeakGrad u x) (m x) * ηδ x) +
            (u x - u_t x) * ηδ x +
            ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
              ∇ (fun y ↦ P.a y * ηδ y) x +
                ηδ x • P.gradP x (periodicWeakGrad u x) (m x) +
                m x • P.hessPP x (periodicWeakGrad u x) (m x) (∇ vδ x) +
                (m x * ηδ x) • P.derivPM x (periodicWeakGrad u x) (m x)⟫_ℝ) -
          (P.a x * z x * Δ vδ x + ⟪Dw x, ∇ (fun y ↦ P.a y * ηδ y) x⟫_ℝ))
          (torusMeasure d) := hlin_int.sub hcancel_int
      rw [← integral_sub hlin_int hcancel_int, ← integral_sub hlc hQ_lim_int]
      refine integral_congr_ae ?_
      filter_upwards [hw_grad_eq] with x hx
      have hsub1 : ηδ x = z x + eη x := by dsimp [eη]; ring
      have hsub2 : vδ x = w x + ev x := by dsimp [ev]; ring
      have hsub3 : ∇ vδ x = Dw x + eDv x := by dsimp [eDv]; abel
      have hDu_diff : Du x - Du_t x = Dw x := hx.symm
      rw [hDu_diff]
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, mul_smul]
      rw [hsub1, hsub2, hsub3]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
        map_add, smul_apply, smul_add]
      rw [real_inner_comm (P.gradP x (periodicWeakGrad u x) (m x)) (Dw x),
        real_inner_comm (P.hessPP x (periodicWeakGrad u x) (m x) (Dw x)) (Dw x),
        real_inner_comm (P.hessPP x (periodicWeakGrad u x) (m x) (eDv x)) (Dw x),
        real_inner_comm (P.derivPM x (periodicWeakGrad u x) (m x)) (Dw x)]
      dsimp only [Du, z, w, Q_lim]
      ring
    have hbE1 : |∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)| ≤
        Nz * (eLpNorm ev (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      change ∫ x, ‖(ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)‖ ∂torusMeasure d ≤ _
      dsimp only [Nz]
      simpa only [ContinuousLinearMap.mul_apply'] using
        integral_norm_mul_le_of_holder hcr hz_Lr hev_Lp
    have hbE2 : |∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x)| ≤
        Nw * (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      change ∫ x, ‖(ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x)‖ ∂torusMeasure d ≤ _
      dsimp only [Nw]
      simpa only [ContinuousLinearMap.mul_apply'] using
        integral_norm_mul_le_of_holder hcr.symm hw_Lr' heη_Lp
    have he1 : |∫ x in unitCube d, -((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x))| ≤
        Nz * (Csob * ε_v) := by
      have : ∫ x in unitCube d, -((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)) =
          -(∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)) := by
        change ∫ x, _ ∂torusMeasure d = _; exact integral_neg _
      rw [this, abs_neg]
      exact hbE1.trans (mul_le_mul_of_nonneg_left hv_diff_le ENNReal.toReal_nonneg)
    have he2 : |∫ x in unitCube d, ((ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x))| ≤ Nw * ε_eta :=
      hbE2.trans (mul_le_mul_of_nonneg_left hη_diff_le ENNReal.toReal_nonneg)
    have he3 : |∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
        (P.gradP x (Du x) (m x))) (eDv x)| ≤ Nz * Ngp * ε_v := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE3.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d)‖ ≤ 1 := opNorm_lsmul_le (Euc d)
      calc _ ≤ 1 * 1 * Nz * Ngp * (eLpNorm eDv (ENNReal.ofReal γ) (torusMeasure d)).toReal := by
            gcongr
        _ = Nz * Ngp * (eLpNorm eDv (ENNReal.ofReal γ) (torusMeasure d)).toReal := by ring
        _ ≤ Nz * Ngp * ε_v := mul_le_mul_of_nonneg_left hDv_diff_le (by positivity)
    have he4 : |∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη x)
        (P.gradP x (Du x) (m x))) (Dw x)| ≤ ε_eta * Ngp * NDw := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE4.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d)‖ ≤ 1 := opNorm_lsmul_le (Euc d)
      calc _ ≤ 1 * 1 * (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal * Ngp * NDw := by
            gcongr
        _ = (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal * Ngp * NDw := by ring
        _ ≤ ε_eta * Ngp * NDw := by gcongr
    have he5 : |∫ x in unitCube d, (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ
        (z x) (P.derivM x (Du x) (m x)))) (eη x)| ≤ Nz * Ndm * ε_eta := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE5.2.trans ?_)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ ≤ 1 := opNorm_lsmul_le ℝ
      calc _ ≤ 1 * 1 * Nz * Ndm * (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal := by
            gcongr
        _ = Nz * Ndm * (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal := by ring
        _ ≤ Nz * Ndm * ε_eta := by gcongr
    have he6 : |∫ x in unitCube d, innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
        (ContinuousLinearMap.lsmul ℝ ℝ (m x) (P.hessPP x (Du x) (m x))) (eDv x)) (Dw x)| ≤
        Nm * Nhpp * ε_v * NDw := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE6.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      have h3_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d →L[ℝ] Euc d)‖ ≤ 1 :=
        opNorm_lsmul_le (Euc d →L[ℝ] Euc d)
      calc _ ≤ 1 * 1 * 1 * Nm * Nhpp *
              (eLpNorm eDv (ENNReal.ofReal γ) (torusMeasure d)).toReal * NDw := by gcongr
        _ = Nm * Nhpp * (eLpNorm eDv (ENNReal.ofReal γ) (torusMeasure d)).toReal * NDw := by ring
        _ ≤ Nm * Nhpp * ε_v * NDw := by gcongr
    have he7 : |∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
        (ContinuousLinearMap.lsmul ℝ ℝ (m x) (eη x)) (P.derivPM x (Du x) (m x))) (Dw x)| ≤
        Nm * ε_eta * Ndpm * NDw := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE7.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d)‖ ≤ 1 := opNorm_lsmul_le (Euc d)
      have h3_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ ≤ 1 := opNorm_lsmul_le ℝ
      calc _ ≤ 1 * 1 * 1 * Nm * (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal *
              Ndpm * NDw := by gcongr
        _ = Nm * (eLpNorm eη (ENNReal.ofReal r) (torusMeasure d)).toReal * Ndpm * NDw := by ring
        _ ≤ Nm * ε_eta * Ndpm * NDw := by gcongr
    have hsum_int : ∫ x in unitCube d, (-((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)) +
          ((ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x)) -
          innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x) (P.gradP x (Du x) (m x))) (eDv x) +
          innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη x) (P.gradP x (Du x) (m x))) (Dw x) -
          (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
            (P.derivM x (Du x) (m x)))) (eη x) +
          innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
            (ContinuousLinearMap.lsmul ℝ ℝ (m x) (P.hessPP x (Du x) (m x))) (eDv x)) (Dw x) +
          innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (m x) (eη x))
            (P.derivPM x (Du x) (m x))) (Dw x)) =
        (∫ x in unitCube d, -((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x))) +
        (∫ x in unitCube d, ((ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x))) -
        (∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
          (P.gradP x (Du x) (m x))) (eDv x)) +
        (∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη x)
          (P.gradP x (Du x) (m x))) (Dw x)) -
        (∫ x in unitCube d, (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
          (P.derivM x (Du x) (m x)))) (eη x)) +
        (∫ x in unitCube d, innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (ContinuousLinearMap.lsmul ℝ ℝ (m x) (P.hessPP x (Du x) (m x))) (eDv x)) (Dw x)) +
        (∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
          (ContinuousLinearMap.lsmul ℝ ℝ (m x) (eη x)) (P.derivPM x (Du x) (m x))) (Dw x)) := by
      change ∫ x, _ ∂torusMeasure d =
        (∫ x, -((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)) ∂torusMeasure d) +
        (∫ x, ((ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x)) ∂torusMeasure d) -
        (∫ x, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
          (P.gradP x (Du x) (m x))) (eDv x) ∂torusMeasure d) +
        (∫ x, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη x)
          (P.gradP x (Du x) (m x))) (Dw x) ∂torusMeasure d) -
        (∫ x, (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
          (P.derivM x (Du x) (m x)))) (eη x) ∂torusMeasure d) +
        (∫ x, innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (ContinuousLinearMap.lsmul ℝ ℝ (m x) (P.hessPP x (Du x) (m x))) (eDv x))
          (Dw x) ∂torusMeasure d) +
        (∫ x, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
          (ContinuousLinearMap.lsmul ℝ ℝ (m x) (eη x)) (P.derivPM x (Du x) (m x)))
          (Dw x) ∂torusMeasure d)
      dsimp only [Du, Dw]
      have hi1 := hE1.neg
      exact (integral_add (((((hi1.add hE2).sub hE3.1).add hE4.1).sub hE5.1).add hE6.1)
        hE7.1).trans (congrArg (· + _)
        ((integral_add ((((hi1.add hE2).sub hE3.1).add hE4.1).sub hE5.1) hE6.1).trans
        (congrArg (· + _) ((integral_sub (((hi1.add hE2).sub hE3.1).add hE4.1) hE5.1).trans
        (congrArg (· - _) ((integral_add ((hi1.add hE2).sub hE3.1) hE4.1).trans
        (congrArg (· + _) ((integral_sub (hi1.add hE2) hE3.1).trans
        (congrArg (· - _) (integral_add hi1 hE2))))))))))
    have hQ_abs : |∫ x in unitCube d, Q_lim x| ≤
        Nz * (Csob * ε_v) + Nw * ε_eta + Nz * Ngp * ε_v + ε_eta * Ngp * NDw +
          Nz * Ndm * ε_eta + Nm * Nhpp * ε_v * NDw + Nm * ε_eta * Ndpm * NDw := by
      have heqQ : |∫ x in unitCube d, Q_lim x| =
          |(statLinForm P m u m_t u_t ηδ vδ - (∫ x in unitCube d, (P.a x * z x * Δ vδ x +
            ⟪Dw x, ∇ (fun y ↦ P.a y * ηδ y) x⟫_ℝ))) - (∫ x in unitCube d, Q_lim x)| := by
        rw [hlin, hcancel, sub_zero, zero_sub, abs_neg]
      rw [heqQ, hdiff_eq, hsum_int]
      have h7 : ∀ a b c d e f g : ℝ, |a + b - c + d - e + f + g| ≤
          |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g ↦ by
        linarith only [abs_add_le (a + b - c + d - e + f) g,
          abs_add_le (a + b - c + d - e) f, abs_sub (a + b - c + d) e,
          abs_add_le (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
      have hsum_le := h7
        (∫ x in unitCube d, -((ContinuousLinearMap.mul ℝ ℝ) (z x) (ev x)))
        (∫ x in unitCube d, ((ContinuousLinearMap.mul ℝ ℝ) (w x) (eη x)))
        (∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
          (P.gradP x (Du x) (m x))) (eDv x))
        (∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη x)
          (P.gradP x (Du x) (m x))) (Dw x))
        (∫ x in unitCube d, (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z x)
          (P.derivM x (Du x) (m x)))) (eη x))
        (∫ x in unitCube d, innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (ContinuousLinearMap.lsmul ℝ ℝ (m x) (P.hessPP x (Du x) (m x))) (eDv x)) (Dw x))
        (∫ x in unitCube d, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
          (ContinuousLinearMap.lsmul ℝ ℝ (m x) (eη x)) (P.derivPM x (Du x) (m x))) (Dw x))
      linarith only [hsum_le, he1, he2, he3, he4, he5, he6, he7]
    have hs1 : Nw * ε_eta + ε_eta * Ngp * NDw + Nz * Ndm * ε_eta + Nm * ε_eta * Ndpm * NDw ≤
        M_eta * ε_eta := by
      have hfac : Nw * ε_eta + ε_eta * Ngp * NDw + Nz * Ndm * ε_eta + Nm * ε_eta * Ndpm * NDw =
          (Nw + Ngp * NDw + Nz * Ndm + Nm * Ndpm * NDw) * ε_eta := by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ hε_eta.le
      dsimp [M_eta]; linarith
    have hs2 : Nz * (Csob * ε_v) + Nz * Ngp * ε_v + Nm * Nhpp * ε_v * NDw ≤ M_v * ε_v := by
      have hfac : Nz * (Csob * ε_v) + Nz * Ngp * ε_v + Nm * Nhpp * ε_v * NDw =
          (Nz * Csob + Nz * Ngp + Nm * Nhpp * NDw) * ε_v := by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ hε_v.le
      dsimp [M_v]; linarith
    have hM_eta_eq : M_eta * ε_eta = α / 2 := by dsimp [ε_eta]; field_simp
    have hM_v_eq : M_v * ε_v = α / 2 := by dsimp [ε_v]; field_simp
    have hM_eq : Nz * (Csob * ε_v) + Nw * ε_eta + Nz * Ngp * ε_v + ε_eta * Ngp * NDw +
        Nz * Ndm * ε_eta + Nm * Nhpp * ε_v * NDw + Nm * ε_eta * Ndpm * NDw ≤ α := by
      linarith only [hM_eta_eq, hM_v_eq, hs1, hs2]
    exact hQ_abs.trans hM_eq
  obtain ⟨wt, hwt_meas, hwt_pos, hwt_quad⟩ := h13
  have hquad_ae : ∀ᵐ x ∂torusMeasure d,
      0 ≤ wt x * (‖Dw x‖ ^ 2 + z x ^ 2) ∧ wt x * (‖Dw x‖ ^ 2 + z x ^ 2) ≤ Q_lim x := by
    filter_upwards [hwt_pos, hwt_quad] with x hx_pos hx_q
    exact ⟨mul_nonneg hx_pos.le (by positivity), hx_q (Dw x) (z x)⟩
  have hwt_int : Integrable (fun x ↦ wt x * (‖Dw x‖ ^ 2 + z x ^ 2)) (torusMeasure d) := by
    have hasm : AEStronglyMeasurable (fun x ↦ wt x * (‖Dw x‖ ^ 2 + z x ^ 2)) (torusMeasure d) :=
      hwt_meas.aestronglyMeasurable.mul
        ((hw_W1γ.memLp_grad.aestronglyMeasurable.norm.pow 2).add
          (hz_Lr.aestronglyMeasurable.pow 2))
    refine hQ_lim_int.mono' hasm ?_
    filter_upwards [hquad_ae] with x ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hwt_zero : ∫ x in unitCube d, wt x * (‖Dw x‖ ^ 2 + z x ^ 2) = 0 := by
    have h0 : 0 ≤ ∫ x in unitCube d, wt x * (‖Dw x‖ ^ 2 + z x ^ 2) :=
      integral_nonneg_of_ae (hquad_ae.mono fun _ h ↦ h.1)
    have hle : ∫ x in unitCube d, wt x * (‖Dw x‖ ^ 2 + z x ^ 2) ≤ ∫ x in unitCube d, Q_lim x :=
      integral_mono_ae hwt_int hQ_lim_int (hquad_ae.mono fun _ h ↦ h.2)
    linarith only [h0, hle, hQ_int_zero]
  have hwt_ae0 : (fun x ↦ wt x * (‖Dw x‖ ^ 2 + z x ^ 2)) =ᵐ[torusMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hquad_ae.mono fun _ h ↦ h.1) hwt_int).mp hwt_zero
  have hm_eq : m =ᵐ[torusMeasure d] m_t := by
    filter_upwards [hwt_pos, hwt_ae0] with x hx_pos hx0
    have hsum0 : ‖Dw x‖ ^ 2 + z x ^ 2 = 0 := by
      rcases mul_eq_zero.mp hx0 with hwt0 | hs
      · exact False.elim (hx_pos.ne' hwt0)
      · exact hs
    have hle : z x ^ 2 ≤ ‖Dw x‖ ^ 2 + z x ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have hz0 : z x = 0 := sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hsum0) (sq_nonneg _))
    exact sub_eq_zero.mp hz0
  have hDw_ae0 : Dw =ᵐ[torusMeasure d] 0 := by
    filter_upwards [hwt_pos, hwt_ae0] with x hx_pos hx0
    have hsum0 : ‖Dw x‖ ^ 2 + z x ^ 2 = 0 := by
      rcases mul_eq_zero.mp hx0 with hwt0 | hs
      · exact False.elim (hx_pos.ne' hwt0)
      · exact hs
    have hle : ‖Dw x‖ ^ 2 ≤ ‖Dw x‖ ^ 2 + z x ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hn : ‖Dw x‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hsum0) (sq_nonneg _))
    exact norm_eq_zero.mp hn
  have hDu_eq : Du =ᵐ[torusMeasure d] Du_t := by
    filter_upwards [hw_grad_eq, hDw_ae0] with x hxg hx0
    exact sub_eq_zero.mp (hxg.symm.trans hx0)
  refine ⟨hm_eq, ?_⟩
  have hw_ae0 : w =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_two_eq_zero hw_int fun ηbar hηbar ↦ ?_
    have hv0 : IsPeriodicContDiff 2 (fun _ : Euc d ↦ (0 : ℝ)) := ⟨contDiff_const, fun _ _ ↦ rfl⟩
    have hlin0 := stationary_linearized_identity h1 h2 h4 h10 h9 h12 hstrong hw hηbar hv0
    have hcongr : ∫ x in unitCube d, ηbar x • w x =
        statLinForm P m u m_t u_t ηbar (fun _ ↦ 0) := by
      refine integral_congr_ae ?_
      filter_upwards [hm_eq, hDu_eq] with x hmx hDux
      have hmx' : m x - m_t x = 0 := sub_eq_zero.mpr hmx
      have hDux' : Du x - Du_t x = 0 := sub_eq_zero.mpr hDux
      change ηbar x * (u x - u_t x) = _
      rw [hmx', zero_mul, hDux', inner_zero_left]
      ring
    rw [hcongr, hlin0]
  filter_upwards [hw_ae0] with x hx
  exact sub_eq_zero.mp hx

/-- **`arXiv:2604.00681v2` Theorem 1.9 (`\label{Th:uniq-stat}`)**: weak-strong uniqueness for
Problem 1 using the explicit `arXiv:2604.00681v2` lower-bound formulation `StatAssump210V2`. -/
theorem theorem_1_9_stationary_weak_strong_uniqueness_v2 {d : ℕ} {P : StationaryProblem d}
    {r γ r₁ γ₁ c₀ ε₀ : ℝ} {m u m_t u_t : Euc d → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (hc₀ : 0 < c₀)
    (h2 : ∀ᵐ x ∂torusMeasure d, c₀ ≤ m x) (hε₀ : 0 < ε₀)
    (h4 : StatAssump24 P r γ r₁ γ₁ m u) (h10 : StatAssump210V2 P r γ c₀ ε₀ m u)
    (h9 : Assump29 d r γ) (h12 : StatAssump212 P r γ m u) (h13 : StatAssump213 P m u)
    (hstrong : IsStationaryStrongSol P r₁ γ₁ m u) (hw : IsStationaryWeakSol P r γ m_t u_t) :
    m =ᵐ[torusMeasure d] m_t ∧ u =ᵐ[torusMeasure d] u_t :=
  theorem_1_9_stationary_weak_strong_uniqueness h1 ⟨c₀, hc₀, h2⟩ h4
    ((statAssump210_iff_v2 hc₀ h2 hε₀).mpr h10) h9 h12 h13 hstrong hw

end Theorem1_9

/-! ### 2. Periodic Mollification Witness Helpers -/

section StationaryWitnessHelpers

private def eucProjCLM {d : ℕ} (i : Fin d) : Euc d →L[ℝ] ℝ :=
  EuclideanSpace.proj i

lemma periodicMollify_norm_le_of_eLpNorm_top {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : Euc d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Integrable f (torusMeasure d))
    (hbd : eLpNorm f (∞ : ℝ≥0∞) (torusMeasure d) ≤ ENNReal.ofReal C) (x : Euc d) :
    |periodicMollify δ hδ f x| ≤ C := by
  have hmem : MemLp f (∞ : ℝ≥0∞) (torusMeasure d) :=
    memLp_iff.mpr (hbd.trans_lt ENNReal.ofReal_lt_top)
  have hm_top := (eLpNorm_periodicMollify_le (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) hδ hmem).trans hbd
  have hcd := isPeriodicContDiff_periodicMollify hδ hf
  have hc : Continuous (periodicMollify δ hδ f) := hcd.1.continuous
  have hp : IsUnitPeriodic (periodicMollify δ hδ f) := hcd.2
  have hae : ∀ᵐ y ∂torusMeasure d, |periodicMollify δ hδ f y| ≤ C := by
    have hae_ess : ∀ᵐ y ∂torusMeasure d,
        ‖periodicMollify δ hδ f y‖ₑ ≤ eLpNormEssSup (periodicMollify δ hδ f) (torusMeasure d) :=
      ae_le_eLpNormEssSup
    rw [← eLpNorm_exponent_top hc.aestronglyMeasurable] at hae_ess
    filter_upwards [hae_ess] with y hy
    have h1 := hy.trans hm_top
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC, Real.norm_eq_abs] at h1
    exact h1
  by_contra hlt
  push Not at hlt
  let g := periodicMollify δ hδ f
  let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  let x₀ : Euc d := x + intVec (-k)
  have hx₀_eq : g x₀ = g x := hp x (-k)
  have hU_open : IsOpen {y : Euc d | C < |g y|} :=
    isOpen_lt continuous_const hc.abs
  have hx₀_mem : x₀ ∈ {y : Euc d | C < |g y|} := by
    change C < |g x₀|; rw [hx₀_eq]; exact hlt
  have hx₀_cl : x₀ ∈ closure (unitCube d) := by
    rw [closure_unitCube]
    intro i
    change x i + (-k i : ℤ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    have hfl := Int.floor_le (x i + 1 / 2)
    have hltf := Int.lt_floor_add_one (x i + 1 / 2)
    push_cast [k]
    constructor <;> linarith
  obtain ⟨y, hyU, hyQ⟩ := mem_closure_iff.mp hx₀_cl _ hU_open hx₀_mem
  have hpos : 0 < volume ({y : Euc d | C < |g y|} ∩ unitCube d) :=
    (hU_open.inter (isOpen_unitCube d)).measure_pos volume ⟨y, hyU, hyQ⟩
  have hzero : volume ({y : Euc d | C < |g y|} ∩ unitCube d) = 0 := by
    have hae' : ∀ᵐ z ∂(volume.restrict (unitCube d)), ¬ (C < |g z|) := by
      rw [← torusMeasure_eq]
      filter_upwards [hae] with z hz
      exact not_lt.mpr hz
    rw [ae_restrict_iff' (measurableSet_unitCube d)] at hae'
    have hsub : {y : Euc d | C < |g y|} ∩ unitCube d ⊆
        {z : Euc d | ¬ (z ∈ unitCube d → ¬ (C < |g z|))} := by
      intro z hz hzn; exact hzn hz.2 hz.1
    exact measure_mono_null hsub hae'
  exact hpos.ne' hzero

lemma hasPeriodicWeakHessian_sub {d : ℕ} {u₁ u₂ : Euc d → ℝ}
    {g₁ g₂ : Euc d → Euc d} {H₁ H₂ : Euc d → Fin d → Fin d → ℝ}
    (h₁ : HasPeriodicWeakHessian u₁ g₁ H₁) (h₂ : HasPeriodicWeakHessian u₂ g₂ H₂) :
    HasPeriodicWeakHessian (u₁ - u₂) (g₁ - g₂) (H₁ - H₂) := by
  refine hasPeriodicWeakHessian_mk (h₁.hasPeriodicWeakGrad.sub h₂.hasPeriodicWeakGrad)
    (h₁.integrable.sub h₂.integrable) fun φ hφ i j ↦ ?_
  have hi1 := h₁.hasPeriodicWeakGrad.integrable_grad
  have hi2 := h₂.hasPeriodicWeakGrad.integrable_grad
  have hL1 : Integrable (fun x ↦ g₁ x i * partialDeriv j φ x) (torusMeasure d) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_periodicContDiff_smul (hφ.partialDeriv_periodic j) (integrable_euc_proj hi1 i)
  have hL2 : Integrable (fun x ↦ g₂ x i * partialDeriv j φ x) (torusMeasure d) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_periodicContDiff_smul (hφ.partialDeriv_periodic j) (integrable_euc_proj hi2 i)
  have hR1 : Integrable (fun x ↦ φ x * H₁ x i j) (torusMeasure d) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_periodicContDiff_smul (hφ.of_le bot_le)
        (integrable_hess_entry h₁.integrable i j)
  have hR2 : Integrable (fun x ↦ φ x * H₂ x i j) (torusMeasure d) := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_periodicContDiff_smul (hφ.of_le bot_le)
        (integrable_hess_entry h₂.integrable i j)
  have heqL : (fun x ↦ (g₁ - g₂) x i * partialDeriv j φ x) =
      fun x ↦ g₁ x i * partialDeriv j φ x - g₂ x i * partialDeriv j φ x := by
    funext x; simp [Pi.sub_apply]; ring
  have heqR : (fun x ↦ φ x * (H₁ - H₂) x i j) =
      fun x ↦ φ x * H₁ x i j - φ x * H₂ x i j := by
    funext x; simp [Pi.sub_apply]; ring
  change ∫ x, (g₁ - g₂) x i * partialDeriv j φ x ∂torusMeasure d =
    - ∫ x, φ x * (H₁ - H₂) x i j ∂torusMeasure d
  rw [heqL, heqR, integral_sub hL1 hL2, integral_sub hR1 hR2]
  have e1 := h₁.integral_mul_partialDeriv hφ i j
  have e2 := h₂.integral_mul_partialDeriv hφ i j
  change ∫ x, g₁ x i * partialDeriv j φ x ∂torusMeasure d =
    - ∫ x, φ x * H₁ x i j ∂torusMeasure d at e1
  change ∫ x, g₂ x i * partialDeriv j φ x ∂torusMeasure d =
    - ∫ x, φ x * H₂ x i j ∂torusMeasure d at e2
  rw [e1, e2]; ring

lemma periodicWeakHessian_periodicMollify_ae_eq {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {δ : ℝ} (hδ : 0 < δ) {v : Euc d → ℝ} (hv : MemPeriodicW2p p v) :
    periodicWeakHessian (periodicMollify δ hδ v) =ᵐ[torusMeasure d]
      periodicMollify δ hδ (periodicWeakHessian v) := by
  let vδ := periodicMollify δ hδ v
  let g := periodicWeakGrad v
  let H := periodicWeakHessian v
  let gδ := periodicMollify δ hδ g
  let Hδ := periodicMollify δ hδ H
  have hv_int : Integrable v (torusMeasure d) :=
    memLp_one_iff_integrable.mp (hv.memLp.mono_exponent hp)
  have hvδ_cd : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) vδ :=
    isPeriodicContDiff_periodicMollify hδ hv_int
  have hvδ_W2 : MemPeriodicW2p p vδ :=
    (hvδ_cd.of_le (WithTop.coe_le_coe.mpr (by simp))).memPeriodicW2p
  have hg_grad : HasPeriodicWeakGrad vδ gδ := by
    dsimp only [gδ, g]
    rw [← gradient_periodicMollify_eq hδ hv.memPeriodicW1p.hasPeriodicWeakGrad]
    exact (hvδ_cd.of_le (WithTop.coe_le_coe.mpr (by simp))).hasPeriodicWeakGrad
  have hH_mem1 : MemLp H 1 (torusMeasure d) :=
    memLp_one_iff_integrable.mpr (hv.memLp_hessian.integrable hp)
  have hH_int1 : Integrable H (torusMeasure d) := hv.memLp_hessian.integrable hp
  have hHδ_int : Integrable Hδ (torusMeasure d) :=
    memLp_one_iff_integrable.mp (memLp_periodicMollify le_rfl hδ hH_mem1)
  have hHess : HasPeriodicWeakHessian vδ gδ Hδ := by
    refine hasPeriodicWeakHessian_mk hg_grad hHδ_int fun φ hφ i j ↦ ?_
    have hgi_eq : (fun x ↦ gδ x i) = periodicMollify δ hδ (fun y ↦ g y i) := by
      funext x
      exact continuousLinearMap_comp_periodicMollify (eucProjCLM i) hδ
        hv.memPeriodicW1p.hasPeriodicWeakGrad.integrable_grad x
    have hHij_eq : (fun x ↦ Hδ x i j) = periodicMollify δ hδ (fun y ↦ H y i j) := by
      funext x
      exact continuousLinearMap_comp_periodicMollify (hessEntryCLM i j) hδ hH_int1 x
    have hφ_top := isPeriodicContDiff_periodicMollify hδ (hφ.of_le bot_le).integrable
    have hsym1 := integral_mul_periodicMollify_eq hδ
      (integrable_euc_proj hv.memPeriodicW1p.hasPeriodicWeakGrad.integrable_grad i)
      (hφ.partialDeriv_of_one j).integrable
    have hpd : periodicMollify δ hδ (partialDeriv j φ) = partialDeriv j (periodicMollify δ hδ φ) :=
      (partialDeriv_periodicMollify_of_contDiff hδ hφ j).symm
    have hweak := hv.hasPeriodicWeakHessian.integral_mul_partialDeriv
      (hφ_top.of_le (WithTop.coe_le_coe.mpr (by simp))) i j
    have hsym2 := integral_mul_periodicMollify_eq hδ
      (integrable_hess_entry hH_int1 i j) ((hφ.of_le bot_le).integrable)
    have hLHS : ∫ x in unitCube d, gδ x i * partialDeriv j φ x =
        ∫ x in unitCube d, partialDeriv j φ x * periodicMollify δ hδ (fun y ↦ g y i) x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [congrFun hgi_eq x, mul_comm]
    have hRHS : ∫ x in unitCube d, φ x * Hδ x i j =
        ∫ x in unitCube d, φ x * periodicMollify δ hδ (fun y ↦ H y i j) x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [congrFun hHij_eq x]
    rw [hLHS, hsym1]
    have hsym1' : ∫ x in unitCube d, periodicMollify δ hδ (partialDeriv j φ) x * g x i =
        ∫ x in unitCube d, g x i * partialDeriv j (periodicMollify δ hδ φ) x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hpd, mul_comm]
    rw [hsym1', hweak, hRHS, hsym2]
  exact hvδ_W2.hasPeriodicWeakHessian.ae_eq hHess

lemma tendsto_inv_add_two_periodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {f : Euc d → F} (hf : MemLp f p (torusMeasure d)) :
    Tendsto (fun k : ℕ ↦
      (eLpNorm (fun x ↦ periodicMollify (1 / ((k : ℝ) + 2)) (by positivity) f x - f x)
        p (torusMeasure d)).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbd⟩ := tendsto_periodicMollify_eLpNorm hp hp_top hf
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ₀
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt : 1 / ((k : ℝ) + 2) < δ₀ := by
    have hk_le : (K : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : K + 1 ≤ k + 2)
    exact (one_div_le_one_div_of_le (by positivity) hk_le).trans_lt hK
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hbd (1 / ((k : ℝ) + 2)) (by positivity) hlt)
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hle.trans_lt (half_lt_self hε)

lemma tendsto_periodicMollify_W2p {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {v : Euc d → ℝ} (hv : MemPeriodicW2p p v) :
    Tendsto (fun k : ℕ ↦
      periodicW2pNorm d p (fun x ↦ periodicMollify (1 / ((k : ℝ) + 2)) (by positivity) v x - v x))
      atTop (𝓝 0) := by
  have h0 := tendsto_inv_add_two_periodicMollify hp hp_top hv.memLp
  have h1 := tendsto_inv_add_two_periodicMollify hp hp_top hv.memLp_grad
  have h2 := tendsto_inv_add_two_periodicMollify hp hp_top hv.memLp_hessian
  have hsum := (h0.add h1).add h2
  rw [zero_add, zero_add] at hsum
  refine squeeze_zero (fun k ↦ periodicW2pNorm_nonneg d p _) (fun k ↦ ?_) hsum
  let δ := 1 / ((k : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  let vk := periodicMollify δ hδ v
  have hv_int : Integrable v (torusMeasure d) :=
    memLp_one_iff_integrable.mp (hv.memLp.mono_exponent hp)
  have hvk_cd : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) vk :=
    isPeriodicContDiff_periodicMollify hδ hv_int
  have hvk_W2 : MemPeriodicW2p p vk :=
    (hvk_cd.of_le (WithTop.coe_le_coe.mpr (by simp))).memPeriodicW2p
  have hwg_eq : periodicWeakGrad (fun x ↦ vk x - v x) =ᵐ[torusMeasure d]
      fun x ↦ periodicMollify δ hδ (periodicWeakGrad v) x - periodicWeakGrad v x := by
    have hsub := periodicWeakGrad_sub_ae_eq hvk_W2.memPeriodicW1p hv.memPeriodicW1p
    have hcm :=
      (hvk_cd.of_le (WithTop.coe_le_coe.mpr (by simp))).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq
    have hgm := gradient_periodicMollify_eq hδ hv.memPeriodicW1p.hasPeriodicWeakGrad
    filter_upwards [hsub, hcm] with x hxs hxc
    change periodicWeakGrad (fun y ↦ vk y - v y) x = _
    rw [hxs, hxc, hgm]
  have hwh_eq : periodicWeakHessian (fun x ↦ vk x - v x) =ᵐ[torusMeasure d]
      fun x ↦ periodicMollify δ hδ (periodicWeakHessian v) x - periodicWeakHessian v x := by
    have hh_sub :=
      hasPeriodicWeakHessian_sub hvk_W2.hasPeriodicWeakHessian hv.hasPeriodicWeakHessian
    have hh_lhs := (hvk_W2.sub hv).hasPeriodicWeakHessian
    have heq1 := hh_lhs.ae_eq hh_sub
    have heq2 := periodicWeakHessian_periodicMollify_ae_eq hp hδ hv
    filter_upwards [heq1, heq2] with x hx1 hx2
    change periodicWeakHessian (fun y ↦ vk y - v y) x = _
    rw [hx1, Pi.sub_apply, hx2]
  rw [periodicW2pNorm_def, periodicW1pNorm_def, eLpNorm_congr_ae hwg_eq, eLpNorm_congr_ae hwh_eq]

lemma eLpNorm_bilin_ennreal_le {d : ℕ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {p q s : ℝ} (hpqs : p.HolderTriple q s) {f : Euc d → E} {g : Euc d → F}
    (hf : MemLp f (ENNReal.ofReal p) (torusMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (torusMeasure d)) :
    eLpNorm (fun x ↦ B (f x) (g x)) (ENNReal.ofReal s) (torusMeasure d) ≤
      ENNReal.ofReal ‖B‖ * eLpNorm f (ENNReal.ofReal p) (torusMeasure d) *
        eLpNorm g (ENNReal.ofReal q) (torusMeasure d) := by
  have hmem := memLp_bilin_of_holder B hpqs hf hg
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (eLpNorm_bilin_le_of_holder B hpqs hf hg)

end StationaryWitnessHelpers

end Papers.arxiv_2604_00681
