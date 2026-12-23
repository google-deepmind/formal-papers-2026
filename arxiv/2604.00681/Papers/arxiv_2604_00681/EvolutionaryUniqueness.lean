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

public import Papers.arxiv_2604_00681.EvolutionaryStep2
public import Papers.arxiv_2604_00681.EvolutionaryWitness

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Weak-Strong Uniqueness for Time-Dependent Second-Order MFGs (`Theorem 1.10`)

This module completes the formalization of Theorem 1.10 (`\label{Th:uniq-time}`) for Problem 2
(`\label{Tproblem}`) in:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `theorem_1_10_evolutionary_weak_strong_uniqueness` (`\label{Th:uniq-time}`): Under
  Assumptions 2.1, 2.2, 2.4, 2.10, 2.9, 2.12, and 2.13, any strong solution `(m, u)` and
  weak solution `(m_t, u_t)` to Problem 2 agree almost everywhere on `𝕋^d × (0, T)`.
* `theorem_1_10_evolutionary_weak_strong_uniqueness_v2`: `arXiv:2604.00681v2` variant using
  `EvolAssump210V2`.
* `witness_theorem_1_10_evolutionary`: Unconditional non-degenerate joint-hypothesis witness
  satisfying every assumption of Theorem 1.10 simultaneously (`d = 1`, `r = γ = r₁ = γ₁ = 4`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Theorem 1.10 (`\label{Th:uniq-time}`) -/

section Theorem1_10

private lemma memLp_and_toReal_mono_cyl {d : ℕ} {T p q : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (hpq : p ≤ q) {E : Type*} [NormedAddCommGroup E] {f : Euc d × ℝ → E}
    (hf : MemLp f (ENNReal.ofReal q) (cylinderMeasure d T)) :
    MemLp f (ENNReal.ofReal p) (cylinderMeasure d T) ∧
      (eLpNorm f (ENNReal.ofReal p) (cylinderMeasure d T)).toReal ≤
        (ENNReal.ofReal T ^ (p⁻¹ - q⁻¹)).toReal *
          (eLpNorm f (ENNReal.ofReal q) (cylinderMeasure d T)).toReal := by
  let μ := cylinderMeasure d T
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have hpq_e : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
  have hmono := eLpNorm_mono_exponent_cylinderMeasure hT.le hpq_e hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le] at hmono
  have hm : MemLp f (ENNReal.ofReal p) μ := hf.mono_exponent hpq_e
  have hT_ne : ENNReal.ofReal T ^ (p⁻¹ - q⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (inv_anti₀ hp_pos hpq)) ENNReal.ofReal_ne_top
  refine ⟨hm, ?_⟩
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hT_ne hf.eLpNorm_lt_top.ne) hmono
  rwa [ENNReal.toReal_mul] at hto

private lemma ennreal_toReal_le_of_le_ofReal {α E : Type*} {m0 : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {p : ℝ≥0∞} {ε : ℝ}
    (hε : 0 ≤ ε) (h : eLpNorm f p μ ≤ ENNReal.ofReal ε) :
    (eLpNorm f p μ).toReal ≤ ε := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hε] at h1

private lemma sum_seven_abs_le {a b c d e f g : ℝ} :
    |a + b - c + d - e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  linarith only [abs_add_le (a + b - c + d - e + f) g, abs_add_le (a + b - c + d - e) f,
    abs_sub (a + b - c + d) e, abs_add_le (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]

/-- **Theorem 1.10 (`\label{Th:uniq-time}`)**: Evolutionary weak-strong uniqueness for Problem 2
(`\label{Tproblem}`). Under Assumptions 2.1, 2.2, 2.4, 2.10, 2.9, 2.12, and 2.13, any strong
solution `(m, u)` and weak solution `(m_t, u_t)` agree almost everywhere on `𝕋^d × (0, T)`. -/
theorem theorem_1_10_evolutionary_weak_strong_uniqueness {d : ℕ} {P : EvolutionaryProblem d}
    {r γ r₁ γ₁ : ℝ} {m u m_t u_t : Euc d × ℝ → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : EvolAssump2_2 P m) (h4 : EvolAssump24 P r γ r₁ γ₁ m u)
    (h10 : EvolAssump210 P r γ m u) (_h9 : Assump29 d r γ) (h12 : EvolAssump212 P r γ m u)
    (h13 : EvolAssump213 P m u)
    (hstrong : IsEvolutionaryStrongSol P r₁ γ₁ m u) (hw : IsEvolutionaryWeakSol P r γ m_t u_t) :
    m =ᵐ[cylinderMeasure d P.T] m_t ∧ u =ᵐ[cylinderMeasure d P.T] u_t := by
  let μ := cylinderMeasure d P.T
  let S := P.toStationary
  have hr : 1 < r := h1.1.1
  have hr1 : r ≤ r₁ := h1.1.2
  have hγ : 1 < γ := h1.2.1
  have hγ1 : γ ≤ γ₁ := h1.2.2
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hr_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr.le
  have hγ_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := ENNReal.one_le_ofReal.mpr hγ.le
  have hr'_1 : 1 < Real.conjExponent r := one_lt_conjExponent hr
  have hγ'_1 : 1 < Real.conjExponent γ := one_lt_conjExponent hγ
  have hr'_lt_γ : Real.conjExponent r < γ := stat_conj_r_lt_gamma hr hγ h12.1.2
  have hγ'_lt_r : Real.conjExponent γ < r := stat_conj_gamma_lt_r hr hγ h12.1.1
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hm_Lr : MemLp m (ENNReal.ofReal r) μ :=
    (hstrong.1.memCylinderSpaceW1p.memLp.mono_exponent (ENNReal.ofReal_le_ofReal hr1))
  have hu_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u :=
    hstrong.2.1.memCylinderSpaceW1p.mono_exponent (ENNReal.ofReal_le_ofReal hγ1)
  obtain ⟨hgp0_r', hgp0_γ', hdm0_r', hhess0_γ', hdpm0_γ'⟩ :=
    memLp_evolDerivs_at_strongSol hr hγ h12 hm_Lr
  let Du := cylWeakGrad P.T u
  let Du_t := cylWeakGrad P.T u_t
  let z : Euc d × ℝ → ℝ := fun q ↦ m q - m_t q
  let w : Euc d × ℝ → ℝ := fun q ↦ u q - u_t q
  have hz_Lr : MemLp z (ENNReal.ofReal r) μ := hm_Lr.sub hw.1
  have hz_int : Integrable z μ := hz_Lr.integrable hr_le
  have hw_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) w := hu_W1γ.sub hw.2.1
  have hw_int : Integrable w μ := hw_W1γ.1.integrable hγ_le
  have hw_grad_eq : cylWeakGrad P.T w =ᵐ[μ] fun q ↦ Du q - Du_t q :=
    cylWeakGrad_sub_ae_eq P.hT hu_W1γ hw.2.1
  let Dw := cylWeakGrad P.T w
  have hq1_pos : 0 < statQ1 r γ := zero_lt_one.trans (statQ1_gt_one hr hγ h12.1.1)
  have hq2_pos : 0 < statQ2 r := zero_lt_one.trans (statQ2_gt_one (stat_r_gt_two hr hγ h12.1.1))
  have hq3_pos : 0 < statQ3 r γ := zero_lt_one.trans (statQ3_gt_one hr hγ h12.1.1)
  have hq4_pos : 0 < statQ4 r γ := zero_lt_one.trans (statQ4_gt_one hr hγ h12.1.2)
  have hsum_q1 : r⁻¹ + (statQ1 r γ)⁻¹ + γ⁻¹ = 1 := by dsimp [statQ1]; rw [inv_inv]; ring
  have hsum_q2 : r⁻¹ + (statQ2 r)⁻¹ + r⁻¹ = 1 := by dsimp [statQ2]; rw [inv_inv]; ring
  have hsum_q4 : r⁻¹ + (statQ4 r γ)⁻¹ + γ⁻¹ + γ⁻¹ = 1 := by dsimp [statQ4]; rw [inv_inv]; ring
  have hsum_q3 : r⁻¹ + r⁻¹ + (statQ3 r γ)⁻¹ + γ⁻¹ = 1 := by dsimp [statQ3]; rw [inv_inv]; ring
  have hinv_rγ : (ENNReal.ofReal r).toReal⁻¹ + (ENNReal.ofReal γ).toReal⁻¹ ≤ 1 := by
    rw [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hγ0.le]
    exact (stat_inv_add_inv_lt_one hr h12.1.1).le
  let Q_lim : Euc d × ℝ → ℝ := fun q ↦
    m q * ⟪S.hessPP q.1 (Du q) (m q) (Dw q), Dw q⟫_ℝ +
      m q * ⟪S.derivPM q.1 (Du q) (m q), Dw q⟫_ℝ * z q -
      S.derivM q.1 (Du q) (m q) * z q ^ 2
  have hQ_lim_int : Integrable Q_lim μ := by
    have h1i := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) hr0 hq2_pos hr0 hsum_q2 hz_Lr h12.2.2.1 hz_Lr
    have h2i := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)) (innerSL ℝ)
      hr0 hq4_pos hγ0 hγ0 hsum_q4 hm_Lr h12.2.2.2.1 (hw_W1γ.memLp_grad P.hT)
      (hw_W1γ.memLp_grad P.hT)
    have h3i := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hr0 hq3_pos hγ0 hsum_q3 hm_Lr hz_Lr h12.2.2.2.2 (hw_W1γ.memLp_grad P.hT)
    have heq : Q_lim = fun q ↦
        ⟪((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (m q • S.hessPP q.1 (Du q) (m q))) (Dw q), Dw q⟫_ℝ +
        ⟪(m q • z q) • S.derivPM q.1 (Du q) (m q), Dw q⟫_ℝ -
        (z q • S.derivM q.1 (Du q) (m q)) * z q := by
      funext q; dsimp [Q_lim]
      simp only [smul_apply, real_inner_smul_left, mul_smul]
      ring
    rw [heq]
    exact (h2i.1.add h3i.1).sub h1i.1
  have hQ_int_zero : ∫ q in cylinderSet d P.T, Q_lim q = 0 := by
    refine eq_zero_of_abs_le_evol fun α hα ↦ ?_
    let C_r'γ : ℝ := (ENNReal.ofReal P.T ^ ((Real.conjExponent r)⁻¹ - γ⁻¹)).toReal
    let C_γ'r : ℝ := (ENNReal.ofReal P.T ^ ((Real.conjExponent γ)⁻¹ - r⁻¹)).toReal
    let Nz : ℝ := (eLpNorm z (ENNReal.ofReal r) μ).toReal
    let Nw : ℝ := (eLpNorm w (ENNReal.ofReal γ) μ).toReal
    let NDw : ℝ := (eLpNorm Dw (ENNReal.ofReal γ) μ).toReal
    let Nm : ℝ := (eLpNorm m (ENNReal.ofReal r) μ).toReal
    let Ngp : ℝ := (eLpNorm (fun q ↦ S.gradP q.1 (Du q) (m q))
      (ENNReal.ofReal (statQ1 r γ)) μ).toReal
    let Ndm : ℝ := (eLpNorm (fun q ↦ S.derivM q.1 (Du q) (m q))
      (ENNReal.ofReal (statQ2 r)) μ).toReal
    let Nhpp : ℝ := (eLpNorm (fun q ↦ S.hessPP q.1 (Du q) (m q))
      (ENNReal.ofReal (statQ4 r γ)) μ).toReal
    let Ndpm : ℝ := (eLpNorm (fun q ↦ S.derivPM q.1 (Du q) (m q))
      (ENNReal.ofReal (statQ3 r γ)) μ).toReal
    let M_η : ℝ := Ngp * NDw + Nz * Ndm + Nm * Ndpm * NDw + 1
    let M_v : ℝ := Nz * Ngp + Nm * Nhpp * NDw + 1
    let M_dtv : ℝ := Nz * C_r'γ + 1
    let M_dtη : ℝ := Nw * C_γ'r + 1
    have hM_η : 0 < M_η := by positivity
    have hM_v : 0 < M_v := by positivity
    have hM_dtv : 0 < M_dtv := by positivity
    have hM_dtη : 0 < M_dtη := by positivity
    let ε_η : ℝ := α / (4 * M_η)
    let ε_v : ℝ := α / (4 * M_v)
    let ε_dtv : ℝ := α / (4 * M_dtv)
    let ε_dtη : ℝ := α / (4 * M_dtη)
    have hε_η : 0 < ε_η := by positivity
    have hε_v : 0 < ε_v := by positivity
    have hε_dtv : 0 < ε_dtv := by positivity
    have hε_dtη : 0 < ε_dtη := by positivity
    obtain ⟨ρ1, hρ1, hbρ1⟩ := tendsto_cylEtaRho_eLpNorm hr_le ENNReal.ofReal_ne_top
      hz_Lr.aestronglyMeasurable hz_Lr (ENNReal.ofReal (ε_η / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε_η))
    obtain ⟨ρ2, hρ2, hbρ2⟩ := tendsto_cylGradVRho_eLpNorm P.hT hγ_le ENNReal.ofReal_ne_top
      hw_W1γ (ENNReal.ofReal (ε_v / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε_v))
    let ρ : ℝ := min ρ1 ρ2 / 2
    have hρ : 0 < ρ := half_pos (lt_min hρ1 hρ2)
    have hρ_1 : ρ < ρ1 := (half_lt_self (lt_min hρ1 hρ2)).trans_le (min_le_left _ _)
    have hρ_2 : ρ < ρ2 := (half_lt_self (lt_min hρ1 hρ2)).trans_le (min_le_right _ _)
    obtain ⟨δ1, hδ1, hbδ1⟩ := tendsto_cylEtaRhoDelta_eLpNorm hρ P.ha P.ha_pos hr_le
      ENNReal.ofReal_ne_top hz_Lr (ENNReal.ofReal (ε_η / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε_η))
    obtain ⟨δ2, hδ2, hbδ2⟩ := tendsto_cylGrad_cylVRhoDelta_eLpNorm P.hT hρ hγ_le
      ENNReal.ofReal_ne_top hw_W1γ (ENNReal.ofReal (ε_v / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε_v))
    obtain ⟨δ3, hδ3, hbδ3⟩ := tendsto_cylTimeDeriv_cylVRhoDelta_eLpNorm hρ hγ_le
      ENNReal.ofReal_ne_top hw_W1γ.1 (ENNReal.ofReal ε_dtv) (ENNReal.ofReal_pos.mpr hε_dtv)
    obtain ⟨δ4, hδ4, hbδ4⟩ := tendsto_cylTimeDeriv_cylEtaRhoDelta_eLpNorm hρ P.ha P.ha_pos hr_le
      ENNReal.ofReal_ne_top hz_Lr (ENNReal.ofReal ε_dtη) (ENNReal.ofReal_pos.mpr hε_dtη)
    let δ : ℝ := min (min δ1 δ2) (min δ3 δ4) / 2
    have hδ_min : 0 < min (min δ1 δ2) (min δ3 δ4) := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)
    have hδ : 0 < δ := half_pos hδ_min
    have hδ_1 : δ < δ1 :=
      (half_lt_self hδ_min).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_2 : δ < δ2 :=
      (half_lt_self hδ_min).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hδ_3 : δ < δ3 :=
      (half_lt_self hδ_min).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_4 : δ < δ4 :=
      (half_lt_self hδ_min).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let η_δ := cylEtaRhoDelta P.T P.a ρ δ hδ z
    let v_δ := cylVRhoDelta P.T ρ δ hδ w
    have hηδ_cd : IsCylinderContDiff P.T 2 η_δ :=
      isCylinderContDiff_cylEtaRhoDelta P.ha P.ha_pos hρ hδ hz_int
    have hvδ_cd : IsCylinderContDiff P.T 2 v_δ :=
      (isCylinderContDiff_cylVRhoDelta hρ hδ hw_int).of_le (WithTop.coe_le_coe.mpr le_top)
    have hηδ_0 : ∀ x : Euc d, η_δ (x, 0) = 0 := fun x ↦
      cylEtaRhoDelta_eq_zero_of_le_zero P.ha P.ha_pos hρ hδ hz_int x le_rfl
    have hvδ_T : ∀ x : Euc d, v_δ (x, P.T) = 0 := fun x ↦
      cylVRhoDelta_eq_zero_of_ge hρ hδ hw_int x le_rfl
    have hlin := evolutionary_linearized_identity h1 h2 h4 h10 h12 hstrong hw
      hηδ_cd hηδ_0 hvδ_cd hvδ_T
    have hcancel_sp : ∫ q in cylinderSet d P.T, (P.a q.1 * z q * cylLaplacian v_δ q +
        ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ) = 0 := by
      rw [setIntegral_cylinderSet_eq_cylinder]
      exact lemma_evol_adapted_cancel P.hT hρ hδ P.ha P.ha_pos hr_le ENNReal.ofReal_ne_top hγ_le
        ENNReal.ofReal_ne_top hz_Lr hw_W1γ
    have hcancel_tm : ∫ q in cylinderSet d P.T,
        (z q * cylDtVRho P.T ρ w q + w q * cylDtEtaRho P.T ρ z q) = 0 := by
      rw [setIntegral_cylinderSet_eq_cylinder]
      exact lemma_evol_time_ibp_cancel P.hT hρ hr_le ENNReal.ofReal_ne_top hγ_le
        ENNReal.ofReal_ne_top hinv_rγ hz_Lr hw_W1γ.1
    have hlin_int := integrable_evolLinForm_integrand hr hγ hm_Lr hw.1 hu_W1γ hw.2.1
      hgp0_r' hgp0_γ' hdm0_r' hhess0_γ' hdpm0_γ' hηδ_cd hvδ_cd
    have hvδ_lap : IsCylinderContDiff P.T 0 (cylLaplacian v_δ) :=
      (show IsCylinderContDiff P.T ((0 + 2 : ℕ) : WithTop ℕ∞) v_δ from hvδ_cd).laplacian
    have haη_cd : IsCylinderContDiff P.T 0 (cylGrad (fun p ↦ P.a p.1 * η_δ p)) := by
      have ha2 : IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) (fun p : Euc d × ℝ ↦ P.a p.1) :=
        ⟨P.ha.1.comp contDiff_fst, fun x t k ↦ P.ha.2 x k⟩
      exact (ha2.mul (show IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) η_δ from
        hηδ_cd)).grad.of_le bot_le
    have hcancel_sp_int : Integrable (fun q ↦ P.a q.1 * z q * cylLaplacian v_δ q +
        ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ) μ := by
      have ha0 : IsCylinderContDiff P.T 0 (fun p : Euc d × ℝ ↦ P.a p.1) :=
        ⟨(P.ha.1.of_le bot_le).comp contDiff_fst, fun x t k ↦ P.ha.2 x k⟩
      have ha_lap : IsCylinderContDiff P.T 0 (fun p ↦ P.a p.1 * cylLaplacian v_δ p) :=
        ha0.mul hvδ_lap
      have hi1 : Integrable (fun q ↦ P.a q.1 * z q * cylLaplacian v_δ q) μ :=
        (integrable_smul_cylinderContDiff hz_int ha_lap).congr (ae_of_all _ fun _ ↦ by
          simp only [smul_eq_mul]; ring)
      have hi2 : Integrable (fun q ↦ ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ) μ :=
        integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hcγ
          (hw_W1γ.memLp_grad P.hT) (haη_cd.memLp _)
      exact hi1.add hi2
    have hdtv_ρ_Lγ : MemLp (cylDtVRho P.T ρ w) (ENNReal.ofReal γ) μ :=
      (memLp_cylDtVRho hρ hγ_le ENNReal.ofReal_ne_top hw_W1γ.1.aestronglyMeasurable hw_W1γ.1).1
    have hdtn_ρ_Lr : MemLp (cylDtEtaRho P.T ρ z) (ENNReal.ofReal r) μ :=
      (memLp_cylDtEtaRho hρ hr_le ENNReal.ofReal_ne_top hz_Lr.aestronglyMeasurable hz_Lr).1
    have hdtv_ρ_r' : MemLp (cylDtVRho P.T ρ w) (ENNReal.ofReal (Real.conjExponent r)) μ :=
      (memLp_and_toReal_mono_cyl P.hT hr'_1.le hr'_lt_γ.le hdtv_ρ_Lγ).1
    have hdtn_ρ_γ' : MemLp (cylDtEtaRho P.T ρ z) (ENNReal.ofReal (Real.conjExponent γ)) μ :=
      (memLp_and_toReal_mono_cyl P.hT hγ'_1.le hγ'_lt_r.le hdtn_ρ_Lr).1
    have hcancel_tm_int : Integrable
        (fun q ↦ z q * cylDtVRho P.T ρ w q + w q * cylDtEtaRho P.T ρ z q) μ :=
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hz_Lr hdtv_ρ_r').add
        (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcγ hw_W1γ.1 hdtn_ρ_γ')
    let eη : Euc d × ℝ → ℝ := fun q ↦ η_δ q - z q
    let eDv : Euc d × ℝ → Euc d := fun q ↦ cylGrad v_δ q - Dw q
    let edtv : Euc d × ℝ → ℝ := fun q ↦ cylTimeDeriv v_δ q - cylDtVRho P.T ρ w q
    let edtη : Euc d × ℝ → ℝ := fun q ↦ cylTimeDeriv η_δ q - cylDtEtaRho P.T ρ z q
    have heη_Lr : MemLp eη (ENNReal.ofReal r) μ :=
      ((hηδ_cd.of_le bot_le).memLp (ENNReal.ofReal r)).sub hz_Lr
    have hDvδ_cd : IsCylinderContDiff P.T 0 (cylGrad v_δ) :=
      (show IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) v_δ from hvδ_cd).grad.of_le bot_le
    have heDv_Lγ : MemLp eDv (ENNReal.ofReal γ) μ :=
      (hDvδ_cd.memLp (ENNReal.ofReal γ)).sub (hw_W1γ.memLp_grad P.hT)
    have hdtvδ_cd : IsCylinderContDiff P.T 0 (cylTimeDeriv v_δ) :=
      (show IsCylinderContDiff P.T ((0 + 1 : ℕ) : WithTop ℕ∞) v_δ from
        hvδ_cd.of_le (by simp)).timeDeriv
    have hedtv_Lγ : MemLp edtv (ENNReal.ofReal γ) μ :=
      (hdtvδ_cd.memLp (ENNReal.ofReal γ)).sub hdtv_ρ_Lγ
    have hedtn_Lr : MemLp edtη (ENNReal.ofReal r) μ :=
      (((hηδ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).timeDeriv).memLp (ENNReal.ofReal r)).sub
        hdtn_ρ_Lr
    obtain ⟨hedtv_r', hedtv_r'_le⟩ :=
      memLp_and_toReal_mono_cyl P.hT hr'_1.le hr'_lt_γ.le hedtv_Lγ
    obtain ⟨hedtn_γ', hedtn_γ'_le⟩ :=
      memLp_and_toReal_mono_cyl P.hT hγ'_1.le hγ'_lt_r.le hedtn_Lr
    have hη_ρ := (memLp_cylEtaRho hρ hr_le ENNReal.ofReal_ne_top hz_Lr.aestronglyMeasurable
      hz_Lr).1
    have hDv_ρ := (memLp_cylGradVRho P.hT hρ hγ_le ENNReal.ofReal_ne_top hw_W1γ).1
    have hη_diff_le : (eLpNorm eη (ENNReal.ofReal r) μ).toReal ≤ ε_η := by
      have htri : eLpNorm eη (ENNReal.ofReal r) μ ≤
          eLpNorm (η_δ - cylEtaRho P.T ρ z) (ENNReal.ofReal r) μ +
            eLpNorm (cylEtaRho P.T ρ z - z) (ENNReal.ofReal r) μ := by
        have heq1 : eη = (η_δ - cylEtaRho P.T ρ z) + (cylEtaRho P.T ρ z - z) :=
          funext fun q ↦ by simp only [Pi.add_apply, Pi.sub_apply, eη]; ring
        rw [heq1]
        exact eLpNorm_add_le (p := ENNReal.ofReal r) (μ := μ)
          (f := η_δ - cylEtaRho P.T ρ z) (g := cylEtaRho P.T ρ z - z) hr_le
      have hm1 : MemLp (η_δ - cylEtaRho P.T ρ z) (ENNReal.ofReal r) μ :=
        ((hηδ_cd.of_le bot_le).memLp _).sub hη_ρ
      have hm2 : MemLp (cylEtaRho P.T ρ z - z) (ENNReal.ofReal r) μ := hη_ρ.sub hz_Lr
      have h1_le := ennreal_toReal_le_of_le_ofReal (half_pos hε_η).le (hbδ1 δ hδ hδ_1)
      have h2_le := ennreal_toReal_le_of_le_ofReal (half_pos hε_η).le (hbρ1 ρ hρ hρ_1)
      have hadd_to := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_lt_top.ne, hm2.eLpNorm_lt_top.ne⟩) htri
      rw [ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne] at hadd_to
      linarith
    have hDv_diff_le : (eLpNorm eDv (ENNReal.ofReal γ) μ).toReal ≤ ε_v := by
      have htri : eLpNorm eDv (ENNReal.ofReal γ) μ ≤
          eLpNorm (cylGrad v_δ - cylGradVRho P.T ρ w) (ENNReal.ofReal γ) μ +
            eLpNorm (cylGradVRho P.T ρ w - Dw) (ENNReal.ofReal γ) μ := by
        have heq2 : eDv =
            (cylGrad v_δ - cylGradVRho P.T ρ w) + (cylGradVRho P.T ρ w - Dw) :=
          funext fun q ↦ by simp only [Pi.add_apply, Pi.sub_apply, eDv]; abel
        rw [heq2]
        exact eLpNorm_add_le (p := ENNReal.ofReal γ) (μ := μ)
          (f := cylGrad v_δ - cylGradVRho P.T ρ w) (g := cylGradVRho P.T ρ w - Dw) hγ_le
      have hm1 : MemLp (cylGrad v_δ - cylGradVRho P.T ρ w) (ENNReal.ofReal γ) μ :=
        (hDvδ_cd.memLp _).sub hDv_ρ
      have hm2 : MemLp (cylGradVRho P.T ρ w - Dw) (ENNReal.ofReal γ) μ :=
        hDv_ρ.sub (hw_W1γ.memLp_grad P.hT)
      have h1_le := ennreal_toReal_le_of_le_ofReal (half_pos hε_v).le (hbδ2 δ hδ hδ_2)
      have h2_le := ennreal_toReal_le_of_le_ofReal (half_pos hε_v).le (hbρ2 ρ hρ hρ_2)
      have hadd_to := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_lt_top.ne, hm2.eLpNorm_lt_top.ne⟩) htri
      rw [ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne] at hadd_to
      linarith
    have hdtv_diff_le : (eLpNorm edtv (ENNReal.ofReal (Real.conjExponent r)) μ).toReal ≤
        C_r'γ * ε_dtv :=
      hedtv_r'_le.trans (mul_le_mul_of_nonneg_left
        (ennreal_toReal_le_of_le_ofReal hε_dtv.le (hbδ3 δ hδ hδ_3)) ENNReal.toReal_nonneg)
    have hdtn_diff_le : (eLpNorm edtη (ENNReal.ofReal (Real.conjExponent γ)) μ).toReal ≤
        C_γ'r * ε_dtη :=
      hedtn_γ'_le.trans (mul_le_mul_of_nonneg_left
        (ennreal_toReal_le_of_le_ofReal hε_dtη.le (hbδ4 δ hδ hδ_4)) ENNReal.toReal_nonneg)
    have hE1 := integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hz_Lr hedtv_r'
    have hE2 := integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcγ hw_W1γ.1 hedtn_γ'
    have hE3 := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hq1_pos hγ0 hsum_q1 hz_Lr h12.2.1 heDv_Lγ
    have hE4 := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hq1_pos hγ0 hsum_q1 heη_Lr h12.2.1 (hw_W1γ.memLp_grad P.hT)
    have hE5 := integrable_triple_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) hr0 hq2_pos hr0 hsum_q2 hz_Lr h12.2.2.1 heη_Lr
    have hE6 := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)) (innerSL ℝ)
      hr0 hq4_pos hγ0 hγ0 hsum_q4 hm_Lr h12.2.2.2.1 heDv_Lγ (hw_W1γ.memLp_grad P.hT)
    have hE7 := integrable_quad_of_holder (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (innerSL ℝ)
      hr0 hr0 hq3_pos hγ0 hsum_q3 hm_Lr heη_Lr h12.2.2.2.2 (hw_W1γ.memLp_grad P.hT)
    have hdiff_eq : ((evolLinForm P m u m_t u_t η_δ v_δ -
          ∫ q in cylinderSet d P.T, (P.a q.1 * z q * cylLaplacian v_δ q +
            ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ)) -
          ∫ q in cylinderSet d P.T,
            (z q * cylDtVRho P.T ρ w q + w q * cylDtEtaRho P.T ρ z q)) -
          ∫ q in cylinderSet d P.T, Q_lim q =
        ∫ q in cylinderSet d P.T,
          (((ContinuousLinearMap.mul ℝ ℝ) (z q) (edtv q) +
            (ContinuousLinearMap.mul ℝ ℝ) (w q) (edtη q)) -
            innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z q) (S.gradP q.1 (Du q) (m q))) (eDv q) +
            innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη q) (S.gradP q.1 (Du q) (m q))) (Dw q) -
            (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z q)
              (S.derivM q.1 (Du q) (m q)))) (eη q) +
            innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
              (ContinuousLinearMap.lsmul ℝ ℝ (m q) (S.hessPP q.1 (Du q) (m q))) (eDv q)) (Dw q) +
            innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
              (ContinuousLinearMap.lsmul ℝ ℝ (m q) (eη q)) (S.derivPM q.1 (Du q) (m q)))
              (Dw q)) := by
      simp only [setIntegral_cylinderSet_eq_cylinder, evolLinForm]
      have h12i : Integrable (fun q ↦
          ((m q - m_t q) * (cylTimeDeriv v_δ q + P.a q.1 * cylLaplacian v_δ q -
              ⟪P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad v_δ q⟫_ℝ -
              P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q) * η_δ q) +
            (u q - u_t q) * cylTimeDeriv η_δ q +
            ⟪cylWeakGrad P.T u q - cylWeakGrad P.T u_t q,
              cylGrad (fun p ↦ P.a p.1 * η_δ p) q +
                η_δ q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q) +
                m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad v_δ q) +
                (m q * η_δ q) • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ) -
          (P.a q.1 * z q * cylLaplacian v_δ q +
            ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ)) μ := hlin_int.sub hcancel_sp_int
      have h123i : Integrable (fun q ↦
          (((m q - m_t q) * (cylTimeDeriv v_δ q + P.a q.1 * cylLaplacian v_δ q -
              ⟪P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad v_δ q⟫_ℝ -
              P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q) * η_δ q) +
            (u q - u_t q) * cylTimeDeriv η_δ q +
            ⟪cylWeakGrad P.T u q - cylWeakGrad P.T u_t q,
              cylGrad (fun p ↦ P.a p.1 * η_δ p) q +
                η_δ q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q) +
                m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad v_δ q) +
                (m q * η_δ q) • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ) -
          (P.a q.1 * z q * cylLaplacian v_δ q +
            ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ)) -
          (z q * cylDtVRho P.T ρ w q + w q * cylDtEtaRho P.T ρ z q)) μ := h12i.sub hcancel_tm_int
      rw [← integral_sub hlin_int hcancel_sp_int, ← integral_sub h12i hcancel_tm_int,
        ← integral_sub h123i hQ_lim_int]
      refine integral_congr_ae ?_
      filter_upwards [hw_grad_eq] with q hq
      have hsub1 : η_δ q = z q + eη q := by dsimp [eη]; ring
      have hsub2 : cylGrad v_δ q = Dw q + eDv q := by dsimp [eDv]; abel
      have hsub3 : cylTimeDeriv v_δ q = cylDtVRho P.T ρ w q + edtv q := by dsimp [edtv]; ring
      have hsub4 : cylTimeDeriv η_δ q = cylDtEtaRho P.T ρ z q + edtη q := by dsimp [edtη]; ring
      have hDu_diff : Du q - Du_t q = Dw q := hq.symm
      rw [hDu_diff]
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, mul_smul]
      rw [hsub1, hsub2, hsub3, hsub4]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
        map_add, smul_apply, smul_add]
      rw [real_inner_comm (S.gradP q.1 (Du q) (m q)) (Dw q),
        real_inner_comm (S.hessPP q.1 (Du q) (m q) (Dw q)) (Dw q),
        real_inner_comm (S.hessPP q.1 (Du q) (m q) (eDv q)) (Dw q),
        real_inner_comm (S.derivPM q.1 (Du q) (m q)) (Dw q)]
      dsimp only [Du, z, w, Q_lim, S]
      ring
    have he1 : |∫ q in cylinderSet d P.T, (ContinuousLinearMap.mul ℝ ℝ) (z q) (edtv q)| ≤
        Nz * (C_r'γ * ε_dtv) := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      dsimp only [Nz]
      have hle := integral_norm_mul_le_of_holder hcr hz_Lr hedtv_r'
      simp only [ContinuousLinearMap.mul_apply']
      exact hle.trans (mul_le_mul_of_nonneg_left hdtv_diff_le ENNReal.toReal_nonneg)
    have he2 : |∫ q in cylinderSet d P.T, (ContinuousLinearMap.mul ℝ ℝ) (w q) (edtη q)| ≤
        Nw * (C_γ'r * ε_dtη) := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      dsimp only [Nw]
      have hle := integral_norm_mul_le_of_holder hcγ hw_W1γ.1 hedtn_γ'
      simp only [ContinuousLinearMap.mul_apply']
      exact hle.trans (mul_le_mul_of_nonneg_left hdtn_diff_le ENNReal.toReal_nonneg)
    have he3 : |∫ q in cylinderSet d P.T, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z q)
        (S.gradP q.1 (Du q) (m q))) (eDv q)| ≤ Nz * Ngp * ε_v := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE3.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d)‖ ≤ 1 := opNorm_lsmul_le (Euc d)
      calc _ ≤ 1 * 1 * Nz * Ngp * (eLpNorm eDv (ENNReal.ofReal γ) μ).toReal := by gcongr
        _ = Nz * Ngp * (eLpNorm eDv (ENNReal.ofReal γ) μ).toReal := by ring
        _ ≤ Nz * Ngp * ε_v := mul_le_mul_of_nonneg_left hDv_diff_le (by positivity)
    have he4 : |∫ q in cylinderSet d P.T, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη q)
        (S.gradP q.1 (Du q) (m q))) (Dw q)| ≤ ε_η * Ngp * NDw := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE4.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d)‖ ≤ 1 := opNorm_lsmul_le (Euc d)
      calc _ ≤ 1 * 1 * (eLpNorm eη (ENNReal.ofReal r) μ).toReal * Ngp * NDw := by gcongr
        _ = (eLpNorm eη (ENNReal.ofReal r) μ).toReal * Ngp * NDw := by ring
        _ ≤ ε_η * Ngp * NDw := by gcongr
    have he5 : |∫ q in cylinderSet d P.T, (ContinuousLinearMap.lsmul ℝ ℝ
        (ContinuousLinearMap.lsmul ℝ ℝ (z q) (S.derivM q.1 (Du q) (m q)))) (eη q)| ≤
        Nz * Ndm * ε_η := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE5.2.trans ?_)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ ≤ 1 := opNorm_lsmul_le ℝ
      calc _ ≤ 1 * 1 * Nz * Ndm * (eLpNorm eη (ENNReal.ofReal r) μ).toReal := by gcongr
        _ = Nz * Ndm * (eLpNorm eη (ENNReal.ofReal r) μ).toReal := by ring
        _ ≤ Nz * Ndm * ε_η := by gcongr
    have he6 : |∫ q in cylinderSet d P.T, innerSL ℝ
        ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (ContinuousLinearMap.lsmul ℝ ℝ (m q) (S.hessPP q.1 (Du q) (m q))) (eDv q))
        (Dw q)| ≤ Nm * Nhpp * ε_v * NDw := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE6.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      have h3_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d →L[ℝ] Euc d)‖ ≤ 1 :=
        opNorm_lsmul_le (Euc d →L[ℝ] Euc d)
      calc _ ≤ 1 * 1 * 1 * Nm * Nhpp * (eLpNorm eDv (ENNReal.ofReal γ) μ).toReal * NDw := by gcongr
        _ = Nm * Nhpp * (eLpNorm eDv (ENNReal.ofReal γ) μ).toReal * NDw := by ring
        _ ≤ Nm * Nhpp * ε_v * NDw := by gcongr
    have he7 : |∫ q in cylinderSet d P.T, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
        (ContinuousLinearMap.lsmul ℝ ℝ (m q) (eη q)) (S.derivPM q.1 (Du q) (m q))) (Dw q)| ≤
        Nm * ε_η * Ndpm * NDw := by
      rw [setIntegral_cylinderSet_eq_cylinder, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (hE7.2.trans ?_)
      have h1_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
      have h2_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc d)‖ ≤ 1 := opNorm_lsmul_le (Euc d)
      have h3_le : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ ≤ 1 := opNorm_lsmul_le ℝ
      calc _ ≤ 1 * 1 * 1 * Nm * (eLpNorm eη (ENNReal.ofReal r) μ).toReal * Ndpm * NDw := by
            gcongr
        _ = Nm * (eLpNorm eη (ENNReal.ofReal r) μ).toReal * Ndpm * NDw := by ring
        _ ≤ Nm * ε_η * Ndpm * NDw := by gcongr
    have hsum_int : ∫ q in cylinderSet d P.T,
          (((ContinuousLinearMap.mul ℝ ℝ) (z q) (edtv q) +
            (ContinuousLinearMap.mul ℝ ℝ) (w q) (edtη q)) -
            innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z q) (S.gradP q.1 (Du q) (m q))) (eDv q) +
            innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη q) (S.gradP q.1 (Du q) (m q))) (Dw q) -
            (ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z q)
              (S.derivM q.1 (Du q) (m q)))) (eη q) +
            innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
              (ContinuousLinearMap.lsmul ℝ ℝ (m q) (S.hessPP q.1 (Du q) (m q))) (eDv q)) (Dw q) +
            innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
              (ContinuousLinearMap.lsmul ℝ ℝ (m q) (eη q)) (S.derivPM q.1 (Du q) (m q)))
              (Dw q)) =
        (∫ q in cylinderSet d P.T, (ContinuousLinearMap.mul ℝ ℝ) (z q) (edtv q)) +
        (∫ q in cylinderSet d P.T, (ContinuousLinearMap.mul ℝ ℝ) (w q) (edtη q)) -
        (∫ q in cylinderSet d P.T, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (z q)
          (S.gradP q.1 (Du q) (m q))) (eDv q)) +
        (∫ q in cylinderSet d P.T, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ (eη q)
          (S.gradP q.1 (Du q) (m q))) (Dw q)) -
        (∫ q in cylinderSet d P.T, (ContinuousLinearMap.lsmul ℝ ℝ
          (ContinuousLinearMap.lsmul ℝ ℝ (z q) (S.derivM q.1 (Du q) (m q)))) (eη q)) +
        (∫ q in cylinderSet d P.T, innerSL ℝ ((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d))
          (ContinuousLinearMap.lsmul ℝ ℝ (m q) (S.hessPP q.1 (Du q) (m q))) (eDv q)) (Dw q)) +
        (∫ q in cylinderSet d P.T, innerSL ℝ (ContinuousLinearMap.lsmul ℝ ℝ
          (ContinuousLinearMap.lsmul ℝ ℝ (m q) (eη q)) (S.derivPM q.1 (Du q) (m q)))
          (Dw q)) := by
      simp only [setIntegral_cylinderSet_eq_cylinder]
      dsimp only [Du, Dw, S]
      exact (integral_add (((((hE1.add hE2).sub hE3.1).add hE4.1).sub hE5.1).add hE6.1)
        hE7.1).trans (congrArg (· + _)
        ((integral_add ((((hE1.add hE2).sub hE3.1).add hE4.1).sub hE5.1) hE6.1).trans
        (congrArg (· + _) ((integral_sub (((hE1.add hE2).sub hE3.1).add hE4.1) hE5.1).trans
        (congrArg (· - _) ((integral_add ((hE1.add hE2).sub hE3.1) hE4.1).trans
        (congrArg (· + _) ((integral_sub (hE1.add hE2) hE3.1).trans
        (congrArg (· - _) (integral_add hE1 hE2))))))))))
    have heqQ : |∫ q in cylinderSet d P.T, Q_lim q| =
        |((evolLinForm P m u m_t u_t η_δ v_δ -
            ∫ q in cylinderSet d P.T, (P.a q.1 * z q * cylLaplacian v_δ q +
              ⟪Dw q, cylGrad (fun p ↦ P.a p.1 * η_δ p) q⟫_ℝ)) -
            ∫ q in cylinderSet d P.T,
              (z q * cylDtVRho P.T ρ w q + w q * cylDtEtaRho P.T ρ z q)) -
            ∫ q in cylinderSet d P.T, Q_lim q| := by
      rw [hlin, hcancel_sp, hcancel_tm, sub_zero, sub_zero, zero_sub, abs_neg]
    have hQ_abs : |∫ q in cylinderSet d P.T, Q_lim q| ≤
        Nz * (C_r'γ * ε_dtv) + Nw * (C_γ'r * ε_dtη) +
          (Nz * Ngp * ε_v + Nm * Nhpp * ε_v * NDw) +
          (ε_η * Ngp * NDw + Nz * Ndm * ε_η + Nm * ε_η * Ndpm * NDw) := by
      rw [heqQ, hdiff_eq, hsum_int]
      refine (sum_seven_abs_le).trans ?_
      linarith only [he1, he2, he3, he4, he5, he6, he7]
    have hs_η : ε_η * Ngp * NDw + Nz * Ndm * ε_η + Nm * ε_η * Ndpm * NDw ≤ M_η * ε_η := by
      have hfac : ε_η * Ngp * NDw + Nz * Ndm * ε_η + Nm * ε_η * Ndpm * NDw =
          (Ngp * NDw + Nz * Ndm + Nm * Ndpm * NDw) * ε_η := by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ hε_η.le
      dsimp [M_η]; linarith
    have hs_v : Nz * Ngp * ε_v + Nm * Nhpp * ε_v * NDw ≤ M_v * ε_v := by
      have hfac : Nz * Ngp * ε_v + Nm * Nhpp * ε_v * NDw =
          (Nz * Ngp + Nm * Nhpp * NDw) * ε_v := by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ hε_v.le
      dsimp [M_v]; linarith
    have hs_dtv : Nz * (C_r'γ * ε_dtv) ≤ M_dtv * ε_dtv := by
      have hfac : Nz * (C_r'γ * ε_dtv) = (Nz * C_r'γ) * ε_dtv := by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ hε_dtv.le
      dsimp [M_dtv]; linarith
    have hs_dtη : Nw * (C_γ'r * ε_dtη) ≤ M_dtη * ε_dtη := by
      have hfac : Nw * (C_γ'r * ε_dtη) = (Nw * C_γ'r) * ε_dtη := by ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ hε_dtη.le
      dsimp [M_dtη]; linarith
    have hM_η_eq : M_η * ε_η = α / 4 := by dsimp [ε_η]; field_simp
    have hM_v_eq : M_v * ε_v = α / 4 := by dsimp [ε_v]; field_simp
    have hM_dtv_eq : M_dtv * ε_dtv = α / 4 := by dsimp [ε_dtv]; field_simp
    have hM_dtη_eq : M_dtη * ε_dtη = α / 4 := by dsimp [ε_dtη]; field_simp
    linarith only [hQ_abs, hs_η, hs_v, hs_dtv, hs_dtη, hM_η_eq, hM_v_eq, hM_dtv_eq, hM_dtη_eq]
  obtain ⟨wt, hwt_meas, hwt_pos, hwt_quad⟩ := h13
  have hquad_ae : ∀ᵐ q ∂μ,
      0 ≤ wt q * (‖Dw q‖ ^ 2 + z q ^ 2) ∧ wt q * (‖Dw q‖ ^ 2 + z q ^ 2) ≤ Q_lim q := by
    filter_upwards [hwt_pos, hwt_quad] with q hq_pos hq_q
    exact ⟨mul_nonneg hq_pos.le (by positivity), hq_q (Dw q) (z q)⟩
  have hwt_int : Integrable (fun q ↦ wt q * (‖Dw q‖ ^ 2 + z q ^ 2)) μ := by
    have hasm : AEStronglyMeasurable (fun q ↦ wt q * (‖Dw q‖ ^ 2 + z q ^ 2)) μ :=
      hwt_meas.aestronglyMeasurable.mul
        (((hw_W1γ.memLp_grad P.hT).aestronglyMeasurable.norm.pow 2).add
          (hz_Lr.aestronglyMeasurable.pow 2))
    refine hQ_lim_int.mono' hasm ?_
    filter_upwards [hquad_ae] with q ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hwt_zero : ∫ q in cylinderSet d P.T, wt q * (‖Dw q‖ ^ 2 + z q ^ 2) = 0 := by
    have h0 : 0 ≤ ∫ q in cylinderSet d P.T, wt q * (‖Dw q‖ ^ 2 + z q ^ 2) := by
      rw [setIntegral_cylinderSet_eq_cylinder]
      exact integral_nonneg_of_ae (hquad_ae.mono fun _ h ↦ h.1)
    have hle : ∫ q in cylinderSet d P.T, wt q * (‖Dw q‖ ^ 2 + z q ^ 2) ≤
        ∫ q in cylinderSet d P.T, Q_lim q := by
      rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder]
      exact integral_mono_ae hwt_int hQ_lim_int (hquad_ae.mono fun _ h ↦ h.2)
    linarith only [h0, hle, hQ_int_zero]
  have hwt_ae0 : (fun q ↦ wt q * (‖Dw q‖ ^ 2 + z q ^ 2)) =ᵐ[μ] 0 := by
    rw [setIntegral_cylinderSet_eq_cylinder] at hwt_zero
    exact (integral_eq_zero_iff_of_nonneg_ae (hquad_ae.mono fun _ h ↦ h.1) hwt_int).mp hwt_zero
  have hm_eq : m =ᵐ[μ] m_t := by
    filter_upwards [hwt_pos, hwt_ae0] with q hq_pos hq0
    have hsum0 : ‖Dw q‖ ^ 2 + z q ^ 2 = 0 := (mul_eq_zero.mp hq0).resolve_left hq_pos.ne'
    have hle : z q ^ 2 ≤ ‖Dw q‖ ^ 2 + z q ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hsum0) (sq_nonneg _)))
  have hDw_ae0 : Dw =ᵐ[μ] 0 := by
    filter_upwards [hwt_pos, hwt_ae0] with q hq_pos hq0
    have hsum0 : ‖Dw q‖ ^ 2 + z q ^ 2 = 0 := (mul_eq_zero.mp hq0).resolve_left hq_pos.ne'
    have hle : ‖Dw q‖ ^ 2 ≤ ‖Dw q‖ ^ 2 + z q ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hsum0) (sq_nonneg _)))
  have hDu_eq : Du =ᵐ[μ] Du_t := by
    filter_upwards [hw_grad_eq, hDw_ae0] with q hqg hq0
    exact sub_eq_zero.mp (hqg.symm.trans hq0)
  refine ⟨hm_eq, ?_⟩
  have hw_ae0 : w =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_cylTimeDeriv_mul_eq_zero P.hT hw_int fun φ hφ hφ0 ↦ ?_
    have hv0 : IsCylinderContDiff P.T 2 (fun _ : Euc d × ℝ ↦ (0 : ℝ)) :=
      ⟨contDiff_const, fun _ _ _ ↦ rfl⟩
    have hφ2 : IsCylinderContDiff P.T 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hlin0 := evolutionary_linearized_identity h1 h2 h4 h10 h12 hstrong hw hφ2 hφ0 hv0
      fun _ ↦ rfl
    have hcongr : ∫ q in cylinderSet d P.T, w q * cylTimeDeriv φ q =
        evolLinForm P m u m_t u_t φ (fun _ ↦ 0) := by
      simp only [setIntegral_cylinderSet_eq_cylinder, evolLinForm]
      refine integral_congr_ae ?_
      filter_upwards [hm_eq, hDu_eq] with q hmq hDuq
      have hmq' : m q - m_t q = 0 := sub_eq_zero.mpr hmq
      have hDuq' : Du q - Du_t q = 0 := sub_eq_zero.mpr hDuq
      dsimp only [Du, Du_t, w] at hDuq' ⊢
      rw [hmq', zero_mul, hDuq', inner_zero_left]
      ring
    rw [hcongr, hlin0]
  filter_upwards [hw_ae0] with q hq
  exact sub_eq_zero.mp hq

/-- **`arXiv:2604.00681v2` Theorem 1.10 (`\label{Th:uniq-time}`)**: weak-strong uniqueness for
Problem 2 using the explicit `arXiv:2604.00681v2` lower-bound formulation `EvolAssump210V2`. -/
theorem theorem_1_10_evolutionary_weak_strong_uniqueness_v2 {d : ℕ} {P : EvolutionaryProblem d}
    {r γ r₁ γ₁ c₀ ε₀ : ℝ} {m u m_t u_t : Euc d × ℝ → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (hc₀ : 0 < c₀)
    (h2 : ∀ᵐ q ∂cylinderMeasure d P.T, c₀ ≤ m q) (hε₀ : 0 < ε₀)
    (h4 : EvolAssump24 P r γ r₁ γ₁ m u) (h10 : EvolAssump210V2 P r γ c₀ ε₀ m u)
    (h9 : Assump29 d r γ) (h12 : EvolAssump212 P r γ m u) (h13 : EvolAssump213 P m u)
    (hstrong : IsEvolutionaryStrongSol P r₁ γ₁ m u)
    (hw : IsEvolutionaryWeakSol P r γ m_t u_t) :
    m =ᵐ[cylinderMeasure d P.T] m_t ∧ u =ᵐ[cylinderMeasure d P.T] u_t :=
  theorem_1_10_evolutionary_weak_strong_uniqueness h1 ⟨c₀, hc₀, h2⟩ h4
    ((evolAssump210_iff_v2 hc₀ h2 hε₀).mpr h10) h9 h12 h13 hstrong hw

end Theorem1_10

/-! ### 2. Unconditional Non-Degenerate Witness (`Theorem 1.10`) -/

section Witness

private lemma witEvol_wg_zero :
    cylWeakGrad 1 witEvolU =ᵐ[cylinderMeasure 1 1] 0 := by
  have hu_cd1 : IsCylinderContDiff 1 1 witEvolU :=
    witEvolU_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  filter_upwards [hu_cd1.hasCylinderWeakGrad.cylWeakGrad_ae_eq zero_lt_one] with q hq
  rw [hq, cylGrad_witEvolU]; rfl

private lemma witEvol_assump2_10 :
    EvolAssump210 witEvolProb 4 4 (fun _ ↦ 1) witEvolU := by
  let P := witEvolProb
  let m : Euc 1 × ℝ → ℝ := fun _ ↦ 1
  let u : Euc 1 × ℝ → ℝ := witEvolU
  intro ηbar vbar hη _ hv _
  have hmeas : cylinderMeasure 1 1 ≠ 0 := fun h ↦ by
    have hu := cylinderMeasure_univ (d := 1) zero_le_one
    simp [h] at hu
  obtain ⟨Mη, hMη0, hMη⟩ := (hη.of_le bot_le).bounded_on_Icc
  have hv1 : IsCylinderContDiff 1 1 vbar :=
    hv.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ 2))
  have hDv : IsCylinderContDiff 1 0 (cylGrad vbar) :=
    IsCylinderContDiff.grad (m := 0) hv1
  obtain ⟨M, hM0, hM⟩ := hDv.bounded_on_Icc
  have hgp_lim : Tendsto (fun ε : ℝ ↦ eLpNorm (fun q ↦
        P.toStationary.gradP q.1 (cylWeakGrad P.T u q + ε • cylGrad vbar q)
          (m q + ε * ηbar q) -
        P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T)) (𝓝 0) (𝓝 0) := by
    have heq_f : ∀ ε : ℝ,
        (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q + ε • cylGrad vbar q)
            (m q + ε * ηbar q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)) =
        fun q ↦ ε • cylGrad vbar q := fun ε ↦ by
      funext q; dsimp only [P]; simp [witEvol_gradP]
    simp_rw [heq_f]
    have hbound : ∀ ε : ℝ, eLpNorm (fun q ↦ ε • cylGrad vbar q)
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T) ≤
        ENNReal.ofReal (|ε| * M) := fun ε ↦ by
      have hcon : (eLpNorm (fun _ : Euc 1 × ℝ ↦ |ε| * M)
          (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T)) =
          ENNReal.ofReal (|ε| * M) := by
        dsimp only [P, witEvolProb]
        rw [eLpNorm_const _ (by rw [Real.conjExponent]; norm_num) hmeas,
          cylinderMeasure_univ zero_le_one, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
          ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hM0)]
      rw [← hcon]
      refine eLpNorm_mono_ae (hDv.1.continuous.const_smul ε).aestronglyMeasurable ?_
      filter_upwards [ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with q hq
      calc ‖ε • cylGrad vbar q‖
          = |ε| * ‖cylGrad vbar q‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |ε| * M := mul_le_mul_of_nonneg_left (hM q.1 q.2 ⟨hq.1.le, hq.2.le⟩) (abs_nonneg _)
        _ = ‖|ε| * M‖ := (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hM0)).symm
    have hlim0 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (|ε| * M)) (𝓝 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hc : Continuous fun ε : ℝ ↦ |ε| * M := continuous_abs.mul continuous_const
      simpa using hc.tendsto 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ ↦ bot_le) hbound
  have hdm_lim : Tendsto (fun ε : ℝ ↦ eLpNorm (fun q ↦
        P.toStationary.derivM q.1 (cylWeakGrad P.T u q + ε • cylGrad vbar q)
          (m q + ε * ηbar q) -
        P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T)) (𝓝 0) (𝓝 0) := by
    have heq0 : ∀ ε : ℝ,
        (fun q ↦ P.toStationary.derivM q.1 (cylWeakGrad P.T u q + ε • cylGrad vbar q)
            (m q + ε * ηbar q) -
          P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q)) = 0 := fun ε ↦ by
      funext q; dsimp only [P]; rw [witEvol_derivM, witEvol_derivM, sub_self]; rfl
    simp_rw [heq0, eLpNorm_zero]; exact tendsto_const_nhds
  have hhpp_lim : Tendsto (fun ε : ℝ ↦ eLpNorm (fun q ↦
        (m q + ε * ηbar q) • P.toStationary.hessPP q.1
          (cylWeakGrad P.T u q + ε • cylGrad vbar q) (m q + ε * ηbar q) -
        m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T)) (𝓝 0) (𝓝 0) := by
    have heqh : ∀ ε : ℝ,
        (fun q ↦ (m q + ε * ηbar q) • P.toStationary.hessPP q.1
            (cylWeakGrad P.T u q + ε • cylGrad vbar q) (m q + ε * ηbar q) -
          m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q)) =
        fun q ↦ (ε * ηbar q) • ContinuousLinearMap.id ℝ (Euc 1) := fun ε ↦ by
      funext q; dsimp only [P, m]; rw [witEvol_hessPP, witEvol_hessPP, add_smul, one_smul]; abel
    simp_rw [heqh]
    have hbound : ∀ ε : ℝ, eLpNorm (fun q ↦ (ε * ηbar q) • ContinuousLinearMap.id ℝ (Euc 1))
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T) ≤
        ENNReal.ofReal (|ε| * Mη) := fun ε ↦ by
      have hcon : (eLpNorm (fun _ : Euc 1 × ℝ ↦ |ε| * Mη)
          (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T)) =
          ENNReal.ofReal (|ε| * Mη) := by
        dsimp only [P, witEvolProb]
        rw [eLpNorm_const _ (by rw [Real.conjExponent]; norm_num) hmeas,
          cylinderMeasure_univ zero_le_one, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
          ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hMη0)]
      rw [← hcon]
      refine eLpNorm_mono_ae (((hη.of_le bot_le).1.continuous.const_mul ε).smul
        (continuous_const : Continuous fun _ : Euc 1 × ℝ ↦
          ContinuousLinearMap.id ℝ (Euc 1))).aestronglyMeasurable ?_
      filter_upwards [ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with q hq
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |ε| * |ηbar q| * ‖ContinuousLinearMap.id ℝ (Euc 1)‖
          ≤ |ε| * Mη * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using hMη q.1 q.2 ⟨hq.1.le, hq.2.le⟩) (abs_nonneg _))
              (ContinuousLinearMap.norm_id_le) (norm_nonneg _) (by positivity)
        _ = |ε| * Mη := mul_one _
        _ = ‖|ε| * Mη‖ := (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hMη0)).symm
    have hlim0 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (|ε| * Mη)) (𝓝 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hc : Continuous fun ε : ℝ ↦ |ε| * Mη := continuous_abs.mul continuous_const
      simpa using hc.tendsto 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ ↦ bot_le) hbound
  have hdpm_lim : Tendsto (fun ε : ℝ ↦ eLpNorm (fun q ↦
        (m q + ε * ηbar q) • P.toStationary.derivPM q.1
          (cylWeakGrad P.T u q + ε • cylGrad vbar q) (m q + ε * ηbar q) -
        m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 P.T)) (𝓝 0) (𝓝 0) := by
    have heq0 : ∀ ε : ℝ,
        (fun q ↦ (m q + ε * ηbar q) • P.toStationary.derivPM q.1
            (cylWeakGrad P.T u q + ε • cylGrad vbar q) (m q + ε * ηbar q) -
          m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q)) = 0 := fun ε ↦ by
      funext q; dsimp only [P]; simp only [witEvol_derivPM, smul_zero, sub_self]; rfl
    simp_rw [heq0, eLpNorm_zero]; exact tendsto_const_nhds
  refine ⟨1 / (2 * (Mη + 1)), by positivity, ?_, hgp_lim, hgp_lim, hdm_lim, hhpp_lim, hdpm_lim⟩
  intro ε hε
  filter_upwards [ae_prod_of_ae_snd (ae_restrict_mem measurableSet_Ioo)] with q hq
  have hbd : |ηbar q| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη q.1 q.2 ⟨hq.1.le, hq.2.le⟩
  have hmul : |ε * ηbar q| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |ε| * |ηbar q| ≤ (1 / (2 * (Mη + 1))) * Mη := mul_le_mul hε hbd (abs_nonneg _)
          (by positivity)
      _ ≤ (1 / (2 * (Mη + 1))) * (Mη + 1) := mul_le_mul_of_nonneg_left (by linarith)
          (by positivity)
      _ = 1 / 2 := by field_simp
  linarith [(abs_le.mp hmul).1]

private lemma witEvol_strongSol :
    IsEvolutionaryStrongSol witEvolProb 4 4 (fun _ ↦ 1) witEvolU := by
  let P := witEvolProb
  let m : Euc 1 × ℝ → ℝ := fun _ ↦ 1
  let u : Euc 1 × ℝ → ℝ := witEvolU
  have h1_cd : IsCylinderContDiff 1 1 m :=
    one_cyl_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hu_cd1 : IsCylinderContDiff 1 1 u :=
    witEvolU_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hu_wg : cylWeakGrad 1 u =ᵐ[cylinderMeasure 1 1] 0 := witEvol_wg_zero
  have hm_w1 : MemCylinderW1p P.T (ENNReal.ofReal 4) m :=
    h1_cd.memCylinderW1p zero_lt_one _
  have hu_w1 : MemCylinderW1p P.T (ENNReal.ofReal 4) u :=
    hu_cd1.memCylinderW1p zero_lt_one _
  refine ⟨hm_w1, hu_w1, ae_of_all _ fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (integrable_const (-1 : ℝ)).congr ?_
    filter_upwards [hu_wg] with q hq
    have hH : witEvolProb.H q.1 (cylWeakGrad 1 u q) (m q) =
        ‖cylWeakGrad 1 u q‖ ^ 2 / 2 - m q := rfl
    change (-1 : ℝ) = witEvolProb.H q.1 (cylWeakGrad 1 u q) (m q)
    rw [hH, hq]; norm_num [m]
  · refine (integrable_zero (Euc 1 × ℝ) (Euc 1) (cylinderMeasure 1 P.T)).congr ?_
    filter_upwards [hu_wg] with q hq
    change (0 : Euc 1) = m q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 u q) (m q)
    rw [witEvol_gradP, hq]; simp
  · exact h1_cd.hasInitialTrace zero_lt_one
  · have ht := hu_cd1.hasTerminalTrace zero_lt_one
    dsimp only [P, witEvolProb]; simpa [u, witEvolU] using ht
  · intro φ hφ
    obtain ⟨hφ_cd, ε, hε, hsupp⟩ := hφ
    have hT : P.T = 1 := rfl
    rw [hT] at hφ_cd hsupp ⊢
    have hφ0 : IsCylinderContDiff 1 0 φ := hφ_cd.of_le bot_le
    have hφ1 : IsCylinderContDiff 1 1 φ := hφ_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
    have hφ2 : IsCylinderContDiff 1 2 φ := hφ_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
    have hcon : ∫ q in cylinderSet 1 1, (-u q * cylTimeDeriv φ q +
          u q * cylLaplacian (fun p ↦ P.a p.1 * φ p) q -
          P.H q.1 (cylWeakGrad 1 u q) (m q) * φ q) =
        ∫ q in cylinderSet 1 1, (-(u q * cylTimeDeriv φ q + cylTimeDeriv u q * φ q) +
          u q * cylLaplacian φ q) := by
      have ha : (fun p ↦ P.a p.1 * φ p) = φ := by funext p; change 1 * φ p = φ p; ring
      have hH : ∀ q, P.H q.1 (cylWeakGrad 1 u q) (m q) =
          ‖cylWeakGrad 1 u q‖ ^ 2 / 2 - 1 := fun _ ↦ rfl
      rw [ha]
      simp_rw [setIntegral_cylinderSet_eq_cylinder]
      refine integral_congr_ae ?_
      filter_upwards [hu_wg] with q hq
      rw [hH q, hq, cylTimeDeriv_witEvolU]
      simp [one_mul]; ring
    rw [hcon]
    have hi1 : Integrable (fun q ↦ -(u q * cylTimeDeriv φ q + cylTimeDeriv u q * φ q))
        (cylinderMeasure 1 1) :=
      (((witEvolU_cd.of_le bot_le).mul (IsCylinderContDiff.timeDeriv (m := 0) hφ1)).add
        ((witEvolU_cd.timeDeriv_of_top.of_le bot_le).mul hφ0)).integrable.neg
    have hi2 : Integrable (fun q ↦ u q * cylLaplacian φ q) (cylinderMeasure 1 1) :=
      ((witEvolU_cd.of_le bot_le).mul (IsCylinderContDiff.laplacian (m := 0) hφ2)).integrable
    rw [setIntegral_cylinderSet_eq_cylinder, integral_add hi1 hi2, integral_neg,
      ← setIntegral_cylinderSet_eq_cylinder, ← setIntegral_cylinderSet_eq_cylinder]
    have hibp := integral_cylinderSet_mul_cylTimeDeriv_eq zero_le_one hu_cd1 hφ1
    have hbd0 : (∫ x in unitCube 1, u (x, 1) * φ (x, 1)) -
        ∫ x in unitCube 1, u (x, 0) * φ (x, 0) = 0 := by
      have h00 : ∀ x, φ (x, 0) = 0 := fun x ↦ hsupp x 0 (Or.inl hε.le)
      have h01 : ∀ x, φ (x, 1) = 0 := fun x ↦ hsupp x 1 (Or.inr (by linarith))
      simp [h00, h01]
    rw [hbd0] at hibp
    have hlap0 : ∫ q in cylinderSet 1 1, u q * cylLaplacian φ q = 0 := by
      rw [integral_cylinderSet_eq hi2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      change ∫ x in unitCube 1, (1 - t) • Δ (fun y ↦ φ (y, t)) x = 0
      rw [← torusMeasure_eq, integral_smul, torusMeasure_eq,
        integral_laplacian_unitCube_eq_zero (hφ2.slice t), smul_zero]
    rw [hibp, hlap0, neg_zero, add_zero]
  · intro ψ hψ
    obtain ⟨hψ_cd, ε, hε, hsupp⟩ := hψ
    have hT : P.T = 1 := rfl
    rw [hT] at hψ_cd hsupp ⊢
    have hψ1 : IsCylinderContDiff 1 1 ψ := hψ_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
    have hψ2 : IsCylinderContDiff 1 2 ψ := hψ_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
    have hcon : ∫ q in cylinderSet 1 1, (-m q * cylTimeDeriv ψ q -
          (P.a q.1 * m q) * cylLaplacian ψ q +
          ⟪m q • P.toStationary.gradP q.1 (cylWeakGrad 1 u q) (m q), cylGrad ψ q⟫_ℝ) =
        ∫ q in cylinderSet 1 1, (-cylTimeDeriv ψ q - cylLaplacian ψ q) := by
      have ha : ∀ x, P.a x = 1 := fun _ ↦ rfl
      have hgp : ∀ q, m q • P.toStationary.gradP q.1 (cylWeakGrad 1 u q) (m q) =
          cylWeakGrad 1 u q := fun q ↦ by
        change m q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 u q) (m q) = _
        rw [witEvol_gradP]; simp [m]
      simp_rw [setIntegral_cylinderSet_eq_cylinder]
      refine integral_congr_ae ?_
      filter_upwards [hu_wg] with q hq
      rw [ha, hgp, hq]; simp [m]
    rw [hcon]
    have hi1 : Integrable (fun q ↦ -cylTimeDeriv ψ q) (cylinderMeasure 1 1) :=
      (IsCylinderContDiff.timeDeriv (m := 0) hψ1).integrable.neg
    have hi2 : Integrable (fun q ↦ cylLaplacian ψ q) (cylinderMeasure 1 1) :=
      (IsCylinderContDiff.laplacian (m := 0) hψ2).integrable
    rw [setIntegral_cylinderSet_eq_cylinder, integral_sub hi1 hi2, integral_neg,
      ← setIntegral_cylinderSet_eq_cylinder, ← setIntegral_cylinderSet_eq_cylinder]
    have hibp := integral_cylinderSet_mul_cylTimeDeriv_eq zero_le_one h1_cd hψ1
    have ht1 : ∀ q, cylTimeDeriv (fun _ : Euc 1 × ℝ ↦ (1 : ℝ)) q = 0 := fun q ↦ by
      change deriv (fun _ : ℝ ↦ (1 : ℝ)) q.2 = 0; simp
    have hbd0 : (∫ x in unitCube 1, ψ (x, 1)) -
        ∫ x in unitCube 1, ψ (x, 0) = 0 := by
      have h00 : ∀ x, ψ (x, 0) = 0 := fun x ↦ hsupp x 0 (Or.inl hε.le)
      have h01 : ∀ x, ψ (x, 1) = 0 := fun x ↦ hsupp x 1 (Or.inr (by linarith))
      simp [h00, h01]
    dsimp only [m] at hibp
    simp_rw [one_mul, ht1, zero_mul, add_zero] at hibp
    rw [hbd0] at hibp
    have hlap0 : ∫ q in cylinderSet 1 1, cylLaplacian ψ q = 0 := by
      rw [integral_cylinderSet_eq hi2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      change ∫ x in unitCube 1, Δ (fun y ↦ ψ (y, t)) x = 0
      exact integral_laplacian_unitCube_eq_zero (hψ2.slice t)
    rw [hibp, hlap0, neg_zero, sub_zero]

/-- **Unconditional non-degenerate joint-hypothesis witness** for Theorem 1.10
(`theorem_1_10_evolutionary_weak_strong_uniqueness`) in dimension `d = 1` with `T = 1`,
`r = γ = r₁ = γ₁ = 4`, `H(x, p, m) = ‖p‖^2 / 2 - m`, and `(m, u) = (1, 1 - t)`. -/
theorem witness_theorem_1_10_evolutionary :
    ∃ (P : EvolutionaryProblem 1) (r γ r₁ γ₁ : ℝ) (m u m_t u_t : Euc 1 × ℝ → ℝ),
      Assump2_1 r γ r₁ γ₁ ∧ EvolAssump2_2 P m ∧ EvolAssump24 P r γ r₁ γ₁ m u ∧
      EvolAssump210 P r γ m u ∧ Assump29 1 r γ ∧ EvolAssump212 P r γ m u ∧
      EvolAssump213 P m u ∧ IsEvolutionaryStrongSol P r₁ γ₁ m u ∧
      IsEvolutionaryWeakSol P r γ m_t u_t ∧
      (m =ᵐ[cylinderMeasure 1 P.T] m_t ∧ u =ᵐ[cylinderMeasure 1 P.T] u_t) := by
  let P := witEvolProb
  let m : Euc 1 × ℝ → ℝ := fun _ ↦ 1
  let u : Euc 1 × ℝ → ℝ := witEvolU
  have hu_wg : cylWeakGrad 1 u =ᵐ[cylinderMeasure 1 1] 0 := witEvol_wg_zero
  have h1 : Assump2_1 4 4 4 4 := ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have h2 : EvolAssump2_2 P m := ⟨1, zero_lt_one, ae_of_all _ fun _ ↦ le_rfl⟩
  have h4 : EvolAssump24 P 4 4 4 4 m u := witEvol_assump2_4
  have h10 : EvolAssump210 P 4 4 m u := witEvol_assump2_10
  have h9 : Assump29 1 4 4 := fun h ↦ False.elim (by norm_num at h)
  have h12 : EvolAssump212 P 4 4 m u := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
    · have hgp0 : (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q)) =ᵐ[
          cylinderMeasure 1 P.T] 0 := by
        filter_upwards [hu_wg] with q hq
        change witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 u q) (m q) = 0
        rw [witEvol_gradP, hq]; rfl
      exact MemLp.zero.ae_eq hgp0.symm
    · dsimp only [P]; simp_rw [witEvol_derivM]; exact memLp_const (-1)
    · dsimp only [P]; simp_rw [witEvol_hessPP]; exact memLp_const (ContinuousLinearMap.id ℝ (Euc 1))
    · dsimp only [P]; simp_rw [witEvol_derivPM]; exact memLp_const (0 : Euc 1)
  have h13 : EvolAssump213 P m u := by
    refine ⟨fun _ ↦ 1, measurable_const, ae_of_all _ fun _ ↦ zero_lt_one,
      ae_of_all _ fun q p s ↦ ?_⟩
    dsimp only [P, m]
    rw [witEvol_hessPP, witEvol_derivPM, witEvol_derivM]
    simp
  have hstrong : IsEvolutionaryStrongSol P 4 4 m u := witEvol_strongSol
  have hw : IsEvolutionaryWeakSol P 4 4 m u := witEvol_weakSol
  exact ⟨P, 4, 4, 4, 4, m, u, m, u, h1, h2, h4, h10, h9, h12, h13, hstrong, hw,
    theorem_1_10_evolutionary_weak_strong_uniqueness h1 h2 h4 h10 h9 h12 h13 hstrong hw⟩

end Witness

end Papers.arxiv_2604_00681
