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

public import Papers.arxiv_2604_00681.QuadraticComparison

import Papers.arxiv_2604_00681.StationaryComparison

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic Weak-Strong Uniqueness (`Section 5`, Problem 3, Remark 5.1, Theorem 5.9)

This module completes the proof of Theorem 5.9 (`\label{Th:uniq-Q}`), formalizes Remark 5.1
(the Problem 3 to Problem 1 equivalence identities), and constructs an unconditional
non-degenerate joint-hypothesis witness for Problem 3 (`\label{Qproblem}`, `\eqref{QMFG}`) from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `gradient_mul_eq`: product rule for `∇ (f * g)`.
* `quad_adapted_identity` (`\eqref{eq:estinepsi3}`): cancellation of leading second-order terms for
  adapted mollified perturbations `(adaptedEta P.a δ z, adaptedV δ w)`.
* `theorem_5_9_quadratic_uniqueness` (`\label{Th:uniq-Q}`): if `(m_t, u_t) ∈ L^2 × W^{1,2}` is
  a weak solution, `(m, u) ∈ W^{1,∞} × W^{2,∞}` is a strong solution with `essinf m > 0`, and
  `D_m F(x, s) > 0` for `s > 0`, then `m =ᵐ m_t` and `u =ᵐ u_t`.
* `remark_5_1_quadratic_to_stationary` (`Remark 5.1`): pointwise PDE rewrite identities
  between Problem 3 (`\eqref{QMFG}`) and Problem 1 (`\eqref{SMFG2}`).
* `witness_theorem_5_9_quadratic_uniqueness`: unconditional non-degenerate joint-hypothesis
  witness on `𝕋¹`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Product Rule and Adapted-Mollification Identity (`\eqref{eq:estinepsi3}`) -/

section AdaptedIdentity

theorem gradient_mul_eq {d : ℕ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  have hmul : HasFDerivAt (fun y ↦ f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [gradient, hmul.fderiv, map_add, map_smul]

/-- **Adapted-mollification linearized identity (`\eqref{eq:estinepsi3}`)**: subtracting
`lemma_2_6_adapted_mollification_cancel` from `quad_linearized_identity` removes all second-order
derivatives of `v_δ = adaptedV δ w` and gradients of `η_δ = adaptedEta P.a δ z`. -/
theorem quad_adapted_identity {d : ℕ} {P : QuadraticProblem d}
    {m u m_t u_t : Euc d → ℝ}
    (hweak : IsQuadraticWeakSol P 2 2 m_t u_t)
    (hstrong : IsQuadraticStrongSol P ∞ ∞ m u) (hu_W2 : MemPeriodicW2p ∞ u)
    (hm_pos : Assump2_2 m) {δ : ℝ} (hδ : 0 < δ) :
    let z : Euc d → ℝ := fun x ↦ m x - m_t x
    let w : Euc d → ℝ := fun x ↦ u x - u_t x
    let Dw : Euc d → Euc d := periodicWeakGrad w
    let ηδ : Euc d → ℝ := adaptedEta P.a δ hδ z
    let vδ : Euc d → ℝ := adaptedV δ hδ w
    ∫ x in unitCube d,
      ((-z x) * vδ x +
        (z x * P.derivM x (m x) + w x +
          ⟪Dw x, -∇ P.a x + periodicWeakGrad u x + P.b x⟫_ℝ) * ηδ x +
        ⟪z x • (∇ P.a x - P.b x - periodicWeakGrad u x) + m x • Dw x, ∇ vδ x⟫_ℝ) = 0 := by
  intro z w Dw ηδ vδ
  obtain ⟨c₀, hc₀, hc₀_ae⟩ := hm_pos
  have hc₀_half : 0 < c₀ / 2 := half_pos hc₀
  let Mm : ℝ := max c₀ (eLpNorm m ∞ (torusMeasure d)).toReal
  have hm_top : MemLp m ∞ (torusMeasure d) := hstrong.1.memLp
  have hm_Icc : ∀ᵐ x ∂torusMeasure d, m x ∈ Icc c₀ Mm := by
    filter_upwards [hc₀_ae, ae_norm_le_eLpNorm_top hm_top] with x hx1 hx2
    exact ⟨hx1, ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hx2)).trans (le_max_right _ _)⟩
  have hm2 : MemPeriodicW1p 2 m := hstrong.1.mono_exponent le_top
  have hu2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hu_W2
  have hm_t2 : MemLp m_t 2 (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.1
  have hu_tW12 : MemPeriodicW1p 2 u_t := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.2.1
  have hz2 : MemLp z 2 (torusMeasure d) := hm2.memLp.sub hm_t2
  have hw_W12 : MemPeriodicW1p 2 w := hu2.memPeriodicW1p.sub hu_tW12
  have hz_int : Integrable z (torusMeasure d) := hz2.integrable one_le_two
  have hw_int : Integrable w (torusMeasure d) := hw_W12.memLp.integrable one_le_two
  have hηδ_cd : IsPeriodicContDiff 2 ηδ :=
    isPeriodicContDiff_adaptedEta P.ha P.ha_pos hδ hz_int
  have hvδ_cd : IsPeriodicContDiff 2 vδ :=
    (isPeriodicContDiff_adaptedV hδ hw_int).of_le
      (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
  have hlin := quad_linearized_identity hweak hstrong hu_W2 ⟨c₀, hc₀, hc₀_ae⟩ hηδ_cd hvδ_cd
  have hcancel := lemma_2_6_adapted_mollification_cancel P.ha P.ha_pos
    (r := 2) (γ := 2) one_le_two ENNReal.coe_ne_top one_le_two ENNReal.coe_ne_top
    hz2 hw_W12 hδ
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hDa0 : IsPeriodicContDiff 0 (∇ P.a) := (P.ha.of_le (by simp)).gradient_of_one
  have hb0 : IsPeriodicContDiff 0 P.b := P.hb.of_le bot_le
  have hvδ0 : IsPeriodicContDiff 0 vδ := hvδ_cd.of_le bot_le
  have hηδ0 : IsPeriodicContDiff 0 ηδ := hηδ_cd.of_le bot_le
  have hDvδ0 : IsPeriodicContDiff 0 (∇ vδ) := (hvδ_cd.of_le (by simp)).gradient_of_one
  have hDηδ0 : IsPeriodicContDiff 0 (∇ ηδ) := (hηδ_cd.of_le (by simp)).gradient_of_one
  have hΔvδ0 : IsPeriodicContDiff 0 (Δ vδ) := isPer_laplacian_of_two hvδ_cd
  have hderiv_mem := memLp_of_le_top (p := 2) (memLp_derivM_of_mem_Icc P hc₀_half
    hm_top.aestronglyMeasurable.aemeasurable
    (hm_Icc.mono fun x hx ↦ ⟨(half_le_self hc₀.le).trans hx.1,
      hx.2.trans (le_add_of_nonneg_right hc₀_half.le)⟩))
  have hi_lin : Integrable (fun x ↦
      z x * (-vδ x + P.a x * Δ vδ x + ⟪∇ P.a x, ∇ vδ x⟫_ℝ - ⟪P.b x, ∇ vδ x⟫_ℝ -
          ⟪periodicWeakGrad u x, ∇ vδ x⟫_ℝ + ηδ x * P.derivM x (m x)) +
        (w x * ηδ x +
          ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
            P.a x • ∇ ηδ x + m x • ∇ vδ x + ηδ x • periodicWeakGrad u x +
              ηδ x • P.b x⟫_ℝ)) (torusMeasure d) := by
    have h1 : MemLp (fun x ↦ -vδ x + P.a x * Δ vδ x + ⟪∇ P.a x, ∇ vδ x⟫_ℝ -
        ⟪P.b x, ∇ vδ x⟫_ℝ - ⟪periodicWeakGrad u x, ∇ vδ x⟫_ℝ +
        ηδ x * P.derivM x (m x)) 2 (torusMeasure d) := by
      have p1 : MemLp (fun x ↦ -vδ x + P.a x * Δ vδ x + ⟪∇ P.a x, ∇ vδ x⟫_ℝ -
          ⟪P.b x, ∇ vδ x⟫_ℝ) 2 (torusMeasure d) :=
        ((hvδ0.neg.add (ha0.mul hΔvδ0)).add (hDa0.inner hDvδ0)).sub
          (hb0.inner hDvδ0) |>.memLp 2
      have p2 := memLp_inner_right_periodicContDiff hu2.memLp_grad hDvδ0
      have p3 := memLp_periodicContDiff_smul hηδ0 hderiv_mem
      exact (p1.sub p2).add p3
    have i1 := hz2.integrable_mul h1
    have i2 := hw_W12.memLp.integrable_mul (hηδ0.memLp 2)
    have hDu_mem : MemLp (fun x ↦ periodicWeakGrad u x - periodicWeakGrad u_t x)
        2 (torusMeasure d) := hu2.memLp_grad.sub hu_tW12.memLp_grad
    have hvec : MemLp (fun x ↦ P.a x • ∇ ηδ x + m x • ∇ vδ x +
        ηδ x • periodicWeakGrad u x + ηδ x • P.b x) 2 (torusMeasure d) := by
      have hp := (((isPer_smul_vec ha0 hDηδ0).memLp 2).add
        (memLp_smul_periodicContDiff hm2.memLp hDvδ0)).add
        ((memLp_periodicContDiff_smul hηδ0 hu2.memLp_grad).add
          ((isPer_smul_vec hηδ0 hb0).memLp 2))
      convert hp using 1
      funext x
      dsimp only [Pi.add_apply]
      abel
    exact i1.add (i2.add (integrable_inner_L2 hDu_mem hvec))
  have hi_can : Integrable (fun x ↦ P.a x * z x * Δ vδ x +
      ⟪Dw x, ∇ (fun y ↦ P.a y * ηδ y) x⟫_ℝ) (torusMeasure d) := by
    have i1 : Integrable (fun x ↦ P.a x * z x * Δ vδ x) (torusMeasure d) :=
      ((ha0.mul hΔvδ0).memLp 2).integrable_mul hz2 |>.congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    have haη0 : IsPeriodicContDiff 0 (∇ (fun y ↦ P.a y * ηδ y)) :=
      ((P.ha.of_le (by simp)).mul (hηδ_cd.of_le (by simp))).gradient_of_one
    have i2 := integrable_inner_L2 hw_W12.memLp_grad (haη0.memLp 2)
    exact i1.add i2
  have hw_grad : (fun x ↦ periodicWeakGrad u x - periodicWeakGrad u_t x) =ᵐ[torusMeasure d] Dw :=
    (periodicWeakGrad_sub_ae_eq hu2.memPeriodicW1p hu_tW12).symm
  have hsub_zero : ∫ x in unitCube d,
      ((z x * (-vδ x + P.a x * Δ vδ x + ⟪∇ P.a x, ∇ vδ x⟫_ℝ - ⟪P.b x, ∇ vδ x⟫_ℝ -
            ⟪periodicWeakGrad u x, ∇ vδ x⟫_ℝ + ηδ x * P.derivM x (m x)) +
          (w x * ηδ x +
            ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
              P.a x • ∇ ηδ x + m x • ∇ vδ x + ηδ x • periodicWeakGrad u x +
                ηδ x • P.b x⟫_ℝ)) -
        (P.a x * z x * Δ vδ x + ⟪Dw x, ∇ (fun y ↦ P.a y * ηδ y) x⟫_ℝ)) = 0 := by
    rw [integral_sub_unitCube hi_lin hi_can]
    dsimp only [z, w, Dw, ηδ, vδ]
    linarith [hlin, hcancel]
  rw [← hsub_zero]
  refine integral_congr_ae ?_
  filter_upwards [hw_grad] with x hx
  have hprod : ∇ (fun y ↦ P.a y * ηδ y) x = P.a x • ∇ ηδ x + ηδ x • ∇ P.a x :=
    gradient_mul_eq (P.ha.1.differentiable (by simp) x)
      (hηδ_cd.1.differentiable (by simp) x)
  rw [← hx, hprod]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, smul_sub, inner_neg_right]
  ring

end AdaptedIdentity

/-! ### 2. Weak-Strong Uniqueness (`\label{Th:uniq-Q}`) -/

section Theorem5_9

private lemma tendsto_adapted_L2 {d : ℕ} {a z w : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x)
    (hz : MemLp z 2 (torusMeasure d)) (hw : MemPeriodicW1p 2 w) :
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hδ : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ adaptedEta a (δ k) (hδ k) z x - z x) 2
        (torusMeasure d)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (eLpNorm (fun x ↦ adaptedV (δ k) (hδ k) w x - w x) 2
        (torusMeasure d)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (eLpNorm (fun x ↦ ∇ (adaptedV (δ k) (hδ k) w) x -
          periodicWeakGrad w x) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
  intro δ hδ
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, hbd⟩ := tendsto_adaptedEta_eLpNorm ha ha_pos one_le_two ENNReal.coe_ne_top
      hz (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim δ₀ hδ₀
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdk : δ k < δ₀ := by
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ k)] at h1
      exact h1
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd (δ k) (hδ k) hdk)
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hle.trans_lt (half_lt_self hε)
  · obtain ⟨δ₀, hδ₀, hbd⟩ := tendsto_adaptedV_W1p one_le_two ENNReal.coe_ne_top hw
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim δ₀ hδ₀
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdk : δ k < δ₀ := by
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ k)] at h1
      exact h1
    have hw_norm := hbd (δ k) (hδ k) hdk
    rw [periodicW1pNorm_def] at hw_norm
    have hnn : 0 ≤ (eLpNorm (periodicWeakGrad (adaptedV (δ k) (hδ k) w - w)) 2
        (torusMeasure d)).toReal := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    change (eLpNorm (adaptedV (δ k) (hδ k) w - w) 2 (torusMeasure d)).toReal < ε
    linarith [half_lt_self hε]
  · obtain ⟨δ₀, hδ₀, hbd⟩ := tendsto_adaptedV_W1p one_le_two ENNReal.coe_ne_top hw
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim δ₀ hδ₀
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdk : δ k < δ₀ := by
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hδ k)] at h1
      exact h1
    have hw_norm := hbd (δ k) (hδ k) hdk
    rw [periodicW1pNorm_def] at hw_norm
    have hnn : 0 ≤ (eLpNorm (adaptedV (δ k) (hδ k) w - w) 2 (torusMeasure d)).toReal :=
      ENNReal.toReal_nonneg
    have hv_cd : IsPeriodicContDiff 1 (adaptedV (δ k) (hδ k) w) :=
      (isPeriodicContDiff_adaptedV (hδ k) hw.hasPeriodicWeakGrad.integrable).of_le
        (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
    have hae : (fun x ↦ ∇ (adaptedV (δ k) (hδ k) w) x - periodicWeakGrad w x) =ᵐ[torusMeasure d]
        periodicWeakGrad (adaptedV (δ k) (hδ k) w - w) := by
      have hsub := ((hv_cd.memPeriodicW1p 2).hasPeriodicWeakGrad.sub
        hw.hasPeriodicWeakGrad).periodicWeakGrad_ae_eq
      filter_upwards [hsub, hv_cd.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx1 hx2
      change ∇ (adaptedV (δ k) (hδ k) w) x - periodicWeakGrad w x =
        periodicWeakGrad (fun y ↦ adaptedV (δ k) (hδ k) w y - w y) x
      rw [hx1, hx2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, eLpNorm_congr_ae hae]
    linarith [half_lt_self hε]

/-- **Theorem 5.9 (`\label{Th:uniq-Q}`)**: Weak-strong uniqueness for Problem 3 (`\eqref{QMFG}`).
If `(m_t, u_t) ∈ L^2(𝕋^d) × W^{1,2}(𝕋^d)` is a weak solution,
`(m, u) ∈ W^{1,∞}(𝕋^d) × W^{2,∞}(𝕋^d)` is a strong solution with `essinf m > 0`, and
`D_m F(x, s) > 0` for all `(x, s) ∈ 𝕋^d × (0, ∞)`, then `m = m_t` and `u = u_t` a.e. on `𝕋^d`. -/
theorem theorem_5_9_quadratic_uniqueness {d : ℕ} {P : QuadraticProblem d}
    {m u m_t u_t : Euc d → ℝ}
    (hweak : IsQuadraticWeakSol P 2 2 m_t u_t)
    (hstrong : IsQuadraticStrongSol P ∞ ∞ m u) (hu_W2 : MemPeriodicW2p ∞ u)
    (hm_pos : Assump2_2 m)
    (hF_strict : ∀ (x : Euc d) (s : ℝ), 0 < s → 0 < P.derivM x s) :
    m =ᵐ[torusMeasure d] m_t ∧ u =ᵐ[torusMeasure d] u_t := by
  obtain ⟨c₀, hc₀, hc₀_ae⟩ := hm_pos
  have hc₀_half : 0 < c₀ / 2 := half_pos hc₀
  let Mm : ℝ := max c₀ (eLpNorm m ∞ (torusMeasure d)).toReal
  have hm_top : MemLp m ∞ (torusMeasure d) := hstrong.1.memLp
  have hm_Icc : ∀ᵐ x ∂torusMeasure d, m x ∈ Icc c₀ Mm := by
    filter_upwards [hc₀_ae, ae_norm_le_eLpNorm_top hm_top] with x hx1 hx2
    exact ⟨hx1, ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hx2)).trans (le_max_right _ _)⟩
  have hm2 : MemPeriodicW1p 2 m := hstrong.1.mono_exponent le_top
  have hu2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hu_W2
  have hm_t2 : MemLp m_t 2 (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.1
  have hu_tW12 : MemPeriodicW1p 2 u_t := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.2.1
  let z : Euc d → ℝ := fun x ↦ m x - m_t x
  let w : Euc d → ℝ := fun x ↦ u x - u_t x
  let Dw : Euc d → Euc d := periodicWeakGrad w
  have hz2 : MemLp z 2 (torusMeasure d) := hm2.memLp.sub hm_t2
  have hw_W12 : MemPeriodicW1p 2 w := hu2.memPeriodicW1p.sub hu_tW12
  have hz_int : Integrable z (torusMeasure d) := hz2.integrable one_le_two
  have hw_int : Integrable w (torusMeasure d) := hw_W12.memLp.integrable one_le_two
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hDa0 : IsPeriodicContDiff 0 (∇ P.a) := (P.ha.of_le (by simp)).gradient_of_one
  have hb0 : IsPeriodicContDiff 0 P.b := P.hb.of_le bot_le
  let A₁ : Euc d → ℝ := fun x ↦ -z x
  let A₂ : Euc d → ℝ := fun x ↦
    z x * P.derivM x (m x) + w x + ⟪Dw x, -∇ P.a x + periodicWeakGrad u x + P.b x⟫_ℝ
  let B₁ : Euc d → Euc d := fun x ↦
    z x • (∇ P.a x - P.b x - periodicWeakGrad u x) + m x • Dw x
  have hA₁_mem : MemLp A₁ 2 (torusMeasure d) := hz2.neg
  have hderiv_top : MemLp (fun x ↦ P.derivM x (m x)) ∞ (torusMeasure d) :=
    memLp_derivM_of_mem_Icc P hc₀_half hm_top.aestronglyMeasurable.aemeasurable
      (hm_Icc.mono fun x hx ↦ ⟨(half_le_self hc₀.le).trans hx.1,
        hx.2.trans (le_add_of_nonneg_right hc₀_half.le)⟩)
  have hA₂_mem : MemLp A₂ 2 (torusMeasure d) := by
    let Mdm : ℝ := (eLpNorm (fun x ↦ P.derivM x (m x)) ∞ (torusMeasure d)).toReal
    have h1 : MemLp (fun x ↦ z x * P.derivM x (m x)) 2 (torusMeasure d) := by
      refine (hz2.norm.const_mul Mdm).mono
        (hz2.aestronglyMeasurable.mul hderiv_top.aestronglyMeasurable) ?_
      filter_upwards [ae_norm_le_eLpNorm_top hderiv_top] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mdm, Real.norm_eq_abs (z x),
        abs_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hx) (abs_nonneg _)
    have hvec_top : MemLp (fun x ↦ -∇ P.a x + periodicWeakGrad u x + P.b x) ∞
        (torusMeasure d) :=
      ((hDa0.memLp ∞).neg.add hu_W2.memLp_grad).add (hb0.memLp ∞)
    have h2 : MemLp (fun x ↦ ⟪Dw x, -∇ P.a x + periodicWeakGrad u x + P.b x⟫_ℝ) 2
        (torusMeasure d) := by
      let Mv := (eLpNorm (fun x ↦ -∇ P.a x + periodicWeakGrad u x + P.b x) ∞
        (torusMeasure d)).toReal
      refine (hw_W12.memLp_grad.norm.const_mul Mv).mono
        ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (hw_W12.memLp_grad.aestronglyMeasurable.prodMk hvec_top.aestronglyMeasurable)) ?_
      filter_upwards [ae_norm_le_eLpNorm_top hvec_top] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Mv,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    exact (h1.add hw_W12.memLp).add h2
  have hB₁_mem : MemLp B₁ 2 (torusMeasure d) := by
    have hvec_top : MemLp (fun x ↦ ∇ P.a x - P.b x - periodicWeakGrad u x) ∞
        (torusMeasure d) :=
      ((hDa0.memLp ∞).sub (hb0.memLp ∞)).sub hu_W2.memLp_grad
    let Mv := (eLpNorm (fun x ↦ ∇ P.a x - P.b x - periodicWeakGrad u x) ∞
      (torusMeasure d)).toReal
    have h1 : MemLp (fun x ↦ z x • (∇ P.a x - P.b x - periodicWeakGrad u x)) 2
        (torusMeasure d) := by
      refine (hz2.norm.const_mul Mv).mono
        (hz2.aestronglyMeasurable.smul hvec_top.aestronglyMeasurable) ?_
      filter_upwards [ae_norm_le_eLpNorm_top hvec_top] with x hx
      rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, mul_comm Mv,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    let Mm' := (eLpNorm m ∞ (torusMeasure d)).toReal
    have h2 : MemLp (fun x ↦ m x • Dw x) 2 (torusMeasure d) := by
      refine (hw_W12.memLp_grad.norm.const_mul Mm').mono
        (hm_top.aestronglyMeasurable.smul hw_W12.memLp_grad.aestronglyMeasurable) ?_
      filter_upwards [ae_norm_le_eLpNorm_top hm_top] with x hx
      rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, mul_comm Mm',
        abs_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg), mul_comm |m x| ‖Dw x‖]
      exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hx) (norm_nonneg _)
    exact h1.add h2
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
  obtain ⟨ht_eta, ht_v, ht_Dv⟩ := tendsto_adapted_L2 P.ha P.ha_pos hz2 hw_W12
  let ηk : ℕ → Euc d → ℝ := fun k ↦ adaptedEta P.a (δ k) (hδ k) z
  let vk : ℕ → Euc d → ℝ := fun k ↦ adaptedV (δ k) (hδ k) w
  have hηk_mem : ∀ k, MemLp (ηk k) 2 (torusMeasure d) := fun k ↦
    ((isPeriodicContDiff_adaptedEta P.ha P.ha_pos (hδ k) hz_int).of_le bot_le).memLp 2
  have hvk_mem : ∀ k, MemLp (vk k) 2 (torusMeasure d) := fun k ↦
    ((isPeriodicContDiff_adaptedV (hδ k) hw_int).of_le bot_le).memLp 2
  have hDvk_mem : ∀ k, MemLp (fun x ↦ ∇ (vk k) x) 2 (torusMeasure d) := fun k ↦
    (((isPeriodicContDiff_adaptedV (hδ k) hw_int).of_le
      (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))).gradient_of_one).memLp 2
  have hconst_0 : ∀ {E : Type} [NormedAddCommGroup E] (f : Euc d → E),
      Tendsto (fun _ : ℕ ↦ (eLpNorm (fun x ↦ f x - f x) 2 (torusMeasure d)).toReal)
        atTop (𝓝 0) := fun f ↦ by simp
  have ht1 := tendsto_integral_bilin_of_L2 (ContinuousLinearMap.mul ℝ ℝ)
    (fun _ ↦ hA₁_mem) hA₁_mem hvk_mem hw_W12.memLp (hconst_0 A₁) ht_v
  have ht2 := tendsto_integral_bilin_of_L2 (ContinuousLinearMap.mul ℝ ℝ)
    (fun _ ↦ hA₂_mem) hA₂_mem hηk_mem hz2 (hconst_0 A₂) ht_eta
  have ht3 := tendsto_integral_bilin_of_L2 (innerSL ℝ)
    (fun _ ↦ hB₁_mem) hB₁_mem hDvk_mem hw_W12.memLp_grad (hconst_0 B₁) ht_Dv
  have hlim_sum := (ht1.add ht2).add ht3
  have hi_k : ∀ k, (∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (A₁ x) (vk k x)) +
      (∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (A₂ x) (ηk k x)) +
      (∫ x in unitCube d, innerSL ℝ (B₁ x) (∇ (vk k) x)) = 0 := fun k ↦ by
    have i1 : Integrable (fun x ↦ A₁ x * vk k x) (torusMeasure d) :=
      hA₁_mem.integrable_mul (hvk_mem k)
    have i2 : Integrable (fun x ↦ A₂ x * ηk k x) (torusMeasure d) :=
      hA₂_mem.integrable_mul (hηk_mem k)
    have i12 : Integrable (fun x ↦ A₁ x * vk k x + A₂ x * ηk k x) (torusMeasure d) := i1.add i2
    have i3 : Integrable (fun x ↦ ⟪B₁ x, ∇ (vk k) x⟫_ℝ) (torusMeasure d) :=
      integrable_inner_L2 hB₁_mem (hDvk_mem k)
    have heq : (∫ x in unitCube d, A₁ x * vk k x) + (∫ x in unitCube d, A₂ x * ηk k x) +
        (∫ x in unitCube d, ⟪B₁ x, ∇ (vk k) x⟫_ℝ) =
        ∫ x in unitCube d, (A₁ x * vk k x + A₂ x * ηk k x + ⟪B₁ x, ∇ (vk k) x⟫_ℝ) := by
      rw [← integral_add_unitCube i1 i2, ← integral_add_unitCube i12 i3]
    simpa only [ContinuousLinearMap.mul_apply', innerSL_apply_apply] using
      heq.trans (quad_adapted_identity hweak hstrong hu_W2 ⟨c₀, hc₀, hc₀_ae⟩ (hδ k))
  simp only [hi_k] at hlim_sum
  have hlim_zero : (∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (A₁ x) (w x)) +
      (∫ x in unitCube d, (ContinuousLinearMap.mul ℝ ℝ) (A₂ x) (z x)) +
      (∫ x in unitCube d, innerSL ℝ (B₁ x) (Dw x)) = 0 :=
    (tendsto_const_nhds_iff.mp hlim_sum).symm
  simp only [ContinuousLinearMap.mul_apply', innerSL_apply_apply] at hlim_zero
  have hi_1 : Integrable (fun x ↦ A₁ x * w x) (torusMeasure d) :=
    hA₁_mem.integrable_mul hw_W12.memLp
  have hi_2 : Integrable (fun x ↦ A₂ x * z x) (torusMeasure d) :=
    hA₂_mem.integrable_mul hz2
  have hi_12 : Integrable (fun x ↦ A₁ x * w x + A₂ x * z x) (torusMeasure d) := hi_1.add hi_2
  have hi_3 : Integrable (fun x ↦ ⟪B₁ x, Dw x⟫_ℝ) (torusMeasure d) :=
    integrable_inner_L2 hB₁_mem hw_W12.memLp_grad
  have hQ_eq : ∫ x in unitCube d, (z x ^ 2 * P.derivM x (m x) + m x * ‖Dw x‖ ^ 2) = 0 := by
    rw [← integral_add_unitCube hi_1 hi_2, ← integral_add_unitCube hi_12 hi_3] at hlim_zero
    rw [← hlim_zero]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
    simp only [A₁, A₂, B₁, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_add_right, inner_sub_left, inner_neg_right]
    rw [real_inner_comm (Dw x) (∇ P.a x), real_inner_comm (Dw x) (periodicWeakGrad u x),
      real_inner_comm (Dw x) (P.b x)]
    ring
  have hQ_nn : ∀ᵐ x ∂torusMeasure d, 0 ≤ z x ^ 2 * P.derivM x (m x) + m x * ‖Dw x‖ ^ 2 := by
    filter_upwards [hc₀_ae] with x hmx
    have hdm : 0 ≤ P.derivM x (m x) := (hF_strict x (m x) (hc₀.trans_le hmx)).le
    have hm_nn : 0 ≤ m x := hc₀.le.trans hmx
    positivity
  have hQ_int : Integrable (fun x ↦ z x ^ 2 * P.derivM x (m x) + m x * ‖Dw x‖ ^ 2)
      (torusMeasure d) := by
    refine (hi_12.add hi_3).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    simp only [A₁, A₂, B₁, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_add_right, inner_sub_left, inner_neg_right]
    rw [real_inner_comm (Dw x) (∇ P.a x), real_inner_comm (Dw x) (periodicWeakGrad u x),
      real_inner_comm (Dw x) (P.b x)]
    ring
  have hQ_ae0 : (fun x ↦ z x ^ 2 * P.derivM x (m x) + m x * ‖Dw x‖ ^ 2) =ᵐ[torusMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hQ_nn hQ_int).mp hQ_eq
  have hm_eq : m =ᵐ[torusMeasure d] m_t := by
    filter_upwards [hc₀_ae, hQ_ae0] with x hmx hx0
    rw [Pi.zero_apply] at hx0
    have hpos : 0 < P.derivM x (m x) := hF_strict x (m x) (hc₀.trans_le hmx)
    have hnn2 : 0 ≤ m x * ‖Dw x‖ ^ 2 := mul_nonneg (hc₀.le.trans hmx) (sq_nonneg _)
    have h1 : z x ^ 2 * P.derivM x (m x) = 0 := by
      have : z x ^ 2 * P.derivM x (m x) ≤ 0 := by linarith [hx0]
      exact le_antisymm this (mul_nonneg (sq_nonneg _) hpos.le)
    rcases mul_eq_zero.mp h1 with hz0 | hdp
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz0)
    · exact False.elim (hpos.ne' hdp)
  have hDw_ae0 : Dw =ᵐ[torusMeasure d] 0 := by
    filter_upwards [hc₀_ae, hQ_ae0] with x hmx hx0
    rw [Pi.zero_apply] at hx0
    have hpos : 0 < m x := hc₀.trans_le hmx
    have hdp : 0 ≤ P.derivM x (m x) := (hF_strict x (m x) hpos).le
    have hnn1 : 0 ≤ z x ^ 2 * P.derivM x (m x) := mul_nonneg (sq_nonneg _) hdp
    have h2 : m x * ‖Dw x‖ ^ 2 = 0 := by
      have : m x * ‖Dw x‖ ^ 2 ≤ 0 := by linarith [hx0]
      exact le_antisymm this (mul_nonneg hpos.le (sq_nonneg _))
    rcases mul_eq_zero.mp h2 with hm0 | hdw
    · exact False.elim (hpos.ne' hm0)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hdw)
  refine ⟨hm_eq, ?_⟩
  have h1_cd : IsPeriodicContDiff 2 (fun _ : Euc d ↦ (1 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have h0_cd : IsPeriodicContDiff 2 (fun _ : Euc d ↦ (0 : ℝ)) :=
    ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  have hlin_10 := quad_linearized_identity hweak hstrong hu_W2 ⟨c₀, hc₀, hc₀_ae⟩ h1_cd h0_cd
  have hmean_0 : ∫ x in unitCube d, w x = 0 := by
    rw [← hlin_10]
    refine integral_congr_ae ?_
    filter_upwards [hm_eq, hDw_ae0,
      (periodicWeakGrad_sub_ae_eq hu2.memPeriodicW1p hu_tW12)] with x hmx hDwx hsubx
    have hz0 : m x - m_t x = 0 := sub_eq_zero.mpr hmx
    have hdu0 : periodicWeakGrad u x - periodicWeakGrad u_t x = 0 := by
      change (fun y ↦ periodicWeakGrad u y - periodicWeakGrad u_t y) x = 0
      change periodicWeakGrad (fun y ↦ u y - u_t y) x = (0 : Euc d → Euc d) x at hDwx
      rw [hsubx, Pi.zero_apply] at hDwx
      exact hDwx
    change u x - u_t x = _
    rw [hz0, hdu0, zero_mul, zero_add, inner_zero_left, add_zero, mul_one]
  have hpoinc := torus_poincare_wirtinger_norm_le hw_W12
  have hgrad_0 : ∫ x in unitCube d, ‖Dw x‖ ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hDw_ae0] with x hx
    simp [hx]
  rw [hgrad_0, Real.sqrt_zero, mul_zero, hmean_0, abs_zero, add_zero] at hpoinc
  have hw_lp0 : hw_W12.memLp.toLp w = 0 := norm_le_zero_iff.mp hpoinc
  have hw_ae0 : w =ᵐ[torusMeasure d] 0 := by
    filter_upwards [hw_W12.memLp.coeFn_toLp] with x hx
    rw [← hx, hw_lp0]
    simp
  filter_upwards [hw_ae0] with x hx
  exact sub_eq_zero.mp hx

/-- **Remark 5.1 (`Section 5`, Problem 3 rewrite)**: taking
`H(x, p, m) = |p|^2 / 2 - Da(x) · p + b(x) · p - F(x, m)`, any `C^2_per` pair `(m, u)` satisfies
both pointwise PDE equivalences between Problem 3 (`\eqref{QMFG}`) and Problem 1
(`\eqref{SMFG2}`). -/
theorem remark_5_1_quadratic_to_stationary {d : ℕ} (P : QuadraticProblem d)
    {m u : Euc d → ℝ} (hm : IsPeriodicContDiff 2 m) (hu : IsPeriodicContDiff 2 u) :
    let H : Euc d → Euc d → ℝ → ℝ :=
      fun x p s ↦ ‖p‖ ^ 2 / 2 - ⟪∇ P.a x, p⟫_ℝ + ⟪P.b x, p⟫_ℝ - P.F x s
    let DpH : Euc d → Euc d → ℝ → Euc d :=
      fun x p _ ↦ p - ∇ P.a x + P.b x
    (∀ x : Euc d, P.a x * Δ u x - H x (∇ u x) (m x) =
      spatialDiv (fun y ↦ P.a y • ∇ u y) x - ⟪P.b x, ∇ u x⟫_ℝ -
        ‖∇ u x‖ ^ 2 / 2 + P.F x (m x)) ∧
    (∀ x : Euc d, -Δ (fun y ↦ P.a y * m y) x -
      spatialDiv (fun y ↦ m y • DpH y (∇ u y) (m y)) x =
      -spatialDiv (fun y ↦ P.a y • ∇ m y) x -
        spatialDiv (fun y ↦ m y • P.b y) x -
        spatialDiv (fun y ↦ m y • ∇ u y) x) := by
  intro H DpH
  have ha1 : Differentiable ℝ P.a := P.ha.1.differentiable (by simp)
  have hm1 : Differentiable ℝ m := hm.1.differentiable (by simp)
  have hDa_cd : IsPeriodicContDiff 1 (∇ P.a) :=
    (P.ha.of_le (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).gradient_periodic
  have hDm_cd : IsPeriodicContDiff 1 (∇ m) :=
    (hm.of_le (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).gradient_periodic
  have hDu_cd : IsPeriodicContDiff 1 (∇ u) :=
    (hu.of_le (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).gradient_periodic
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hdiv : spatialDiv (fun y ↦ P.a y • ∇ u y) x =
        ⟪∇ P.a x, ∇ u x⟫_ℝ + P.a x * Δ u x := by
      rw [spatialDiv_smul (ha1 x) (hDu_cd.1.differentiable one_ne_zero x),
        spatialGrad_eq_gradient, spatialDiv_gradient_eq_laplacian hu.1 x]
    rw [hdiv]
    dsimp only [H]
    ring
  · have ham_cd2 : ContDiff ℝ 2 (fun y ↦ P.a y * m y) := P.ha.1.mul hm.1
    have ham_cd1 : IsPeriodicContDiff 1 (∇ (fun y ↦ P.a y * m y)) :=
      ((P.ha.mul hm).of_le (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).gradient_periodic
    have hmDpH_cd1 : IsPeriodicContDiff 1 (fun y ↦ m y • DpH y (∇ u y) (m y)) :=
      ⟨(hm.1.of_le (by simp)).smul ((hDu_cd.1.sub hDa_cd.1).add P.hb.1), fun y k ↦ by
        dsimp only [DpH]; rw [hm.2 y k, hDu_cd.2 y k, hDa_cd.2 y k, P.hb.2 y k]⟩
    have haDm_cd1 : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ m y) :=
      ⟨(P.ha.1.of_le (by simp)).smul hDm_cd.1, fun y k ↦ by
        dsimp only; rw [P.ha.2 y k, hDm_cd.2 y k]⟩
    have hmb_cd1 : IsPeriodicContDiff 1 (fun y ↦ m y • P.b y) :=
      ⟨(hm.1.of_le (by simp)).smul P.hb.1, fun y k ↦ by
        dsimp only; rw [hm.2 y k, P.hb.2 y k]⟩
    have hmDu_cd1 : IsPeriodicContDiff 1 (fun y ↦ m y • ∇ u y) :=
      ⟨(hm.1.of_le (by simp)).smul hDu_cd.1, fun y k ↦ by
        dsimp only; rw [hm.2 y k, hDu_cd.2 y k]⟩
    have hvec : (fun y ↦ ∇ (fun z ↦ P.a z * m z) y + m y • DpH y (∇ u y) (m y)) =
        fun y ↦ P.a y • ∇ m y + (m y • P.b y + m y • ∇ u y) := by
      funext y
      rw [gradient_mul_eq (ha1 y) (hm1 y)]
      dsimp only [DpH]
      simp only [smul_add, smul_sub]
      abel
    have hdiv_lhs : spatialDiv (∇ (fun y ↦ P.a y * m y)) x +
        spatialDiv (fun y ↦ m y • DpH y (∇ u y) (m y)) x =
        spatialDiv (fun y ↦ P.a y • ∇ m y + (m y • P.b y + m y • ∇ u y)) x := by
      rw [← hvec, spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (partialDeriv_add i
        ((ham_cd1.proj i).1.differentiable one_ne_zero x)
        ((hmDpH_cd1.proj i).1.differentiable one_ne_zero x)).symm
    have hdiv_rhs : spatialDiv (fun y ↦ P.a y • ∇ m y + (m y • P.b y + m y • ∇ u y)) x =
        spatialDiv (fun y ↦ P.a y • ∇ m y) x +
          (spatialDiv (fun y ↦ m y • P.b y) x + spatialDiv (fun y ↦ m y • ∇ u y) x) := by
      rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, spatialDiv_apply]
      trans ∑ i : Fin d, (partialDeriv i (fun z ↦ (P.a z • ∇ m z) i) x +
          (partialDeriv i (fun z ↦ (m z • P.b z) i) x +
            partialDeriv i (fun z ↦ (m z • ∇ u z) i) x))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.add_apply]
        have hi1 := (haDm_cd1.proj i).1.differentiable one_ne_zero x
        have hi2 := (hmb_cd1.proj i).1.differentiable one_ne_zero x
        have hi3 := (hmDu_cd1.proj i).1.differentiable one_ne_zero x
        rw [partialDeriv_add i hi1 (hi2.fun_add hi3), partialDeriv_add i hi2 hi3]
      · simp only [Finset.sum_add_distrib]
    rw [← spatialDiv_gradient_eq_laplacian ham_cd2 x]
    linarith [hdiv_lhs, hdiv_rhs]

end Theorem5_9

/-! ### 3. Unconditional Non-Degenerate Witness (`Theorem 5.9`) -/

section Witness

private def witQLogProb : LogQuadraticProblem 1 where
  a _ := 1
  b _ := 0
  V _ := 0
  ha := ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  ha_pos _ := zero_lt_one
  hb := ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  hV := ⟨contDiff_const, IsUnitPeriodic.const 0⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`theorem_5_9_quadratic_uniqueness` (`\label{Th:uniq-Q}`) on `𝕋¹`. -/
theorem witness_theorem_5_9_quadratic_uniqueness :
    ∃ (d : ℕ) (P : QuadraticProblem d) (m u m_t u_t : Euc d → ℝ),
      IsQuadraticWeakSol P 2 2 m_t u_t ∧
      IsQuadraticStrongSol P ∞ ∞ m u ∧
      MemPeriodicW2p ∞ u ∧
      Assump2_2 m ∧
      (∀ (x : Euc d) (s : ℝ), 0 < s → 0 < P.derivM x s) ∧
      m =ᵐ[torusMeasure d] m_t ∧ u =ᵐ[torusMeasure d] u_t := by
  let P : QuadraticProblem 1 := witQLogProb.toQuadratic
  let m : Euc 1 → ℝ := fun _ ↦ 1
  let u : Euc 1 → ℝ := fun _ ↦ 0
  have hm_cd : IsPeriodicContDiff ∞ m := ⟨contDiff_const, IsUnitPeriodic.const 1⟩
  have hu_cd : IsPeriodicContDiff ∞ u := ⟨contDiff_const, IsUnitPeriodic.const 0⟩
  have hm_W1 : MemPeriodicW1p ∞ m :=
    (hm_cd.of_le (WithTop.coe_le_coe.mpr le_top)).memPeriodicW1p ∞
  have hu_W2 : MemPeriodicW2p ∞ u :=
    (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).memPeriodicW2p (p := ∞)
  have hu_wg : periodicWeakGrad u =ᵐ[torusMeasure 1] 0 := by
    filter_upwards [(hu_cd.of_le (WithTop.coe_le_coe.mpr
      (by simp : (1 : ℕ∞) ≤ ⊤))).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx
    rw [Pi.zero_apply, hx]
    exact congrFun (gradient_const' (0 : ℝ)) x
  have hm_wg : periodicWeakGrad m =ᵐ[torusMeasure 1] 0 := by
    filter_upwards [(hm_cd.of_le (WithTop.coe_le_coe.mpr
      (by simp : (1 : ℕ∞) ≤ ⊤))).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx
    rw [Pi.zero_apply, hx]
    exact congrFun (gradient_const' (1 : ℝ)) x
  have hweak : IsQuadraticWeakSol P 2 2 m u := by
    refine ⟨memLp_const 1, hu_W2.memPeriodicW1p.mono_exponent le_top,
      ae_of_all _ fun _ ↦ zero_le_one, ?_⟩
    intro η v hη hη_mem hv
    have hη_pos : ∀ x, 0 < η x := fun x ↦ by simpa [P, witQLogProb] using hη_mem x
    have hη2 := hη.of_le (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
    have hv2 := hv.of_le (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
    have hη1 := hη.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
    have hv1 := hv.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
    have hη0 := hη.of_le bot_le
    have hv0 := hv.of_le bot_le
    have hη11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) η := by
      rw [one_add_one_eq_two]; exact hη2
    have hv11 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) v := by
      rw [one_add_one_eq_two]; exact hv2
    have hη02 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) η := by simpa using hη2
    have hv02 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) v := by simpa using hv2
    have hη01 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) η := by simpa using hη1
    have hv01 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 1) v := by simpa using hv1
    have hdiv_v : ∀ y, spatialDiv (fun z ↦ (1 : ℝ) • ∇ v z) y = Δ v y := fun y ↦ by
      simp only [one_smul]; exact spatialDiv_gradient_eq_laplacian hv2.1 y
    have hdiv_η : ∀ y, spatialDiv (fun z ↦ (1 : ℝ) • ∇ η z) y = Δ η y := fun y ↦ by
      simp only [one_smul]; exact spatialDiv_gradient_eq_laplacian hη2.1 y
    have hdiv_b : ∀ y, spatialDiv (fun z ↦ η z • (0 : Euc 1)) y = 0 := fun y ↦ by
      simp [spatialDiv_apply, partialDeriv_const]
    have hηv_cd : IsPeriodicContDiff 1 (fun y ↦ η y • ∇ v y) := by
      refine ⟨hη1.1.smul (hv11.gradient_periodic.1), fun x k ↦ ?_⟩
      dsimp only; rw [hη1.2 x k, hv11.gradient_periodic.2 x k]
    have hibp_η := hη1.hasPeriodicWeakGrad.integral_inner_eq_neg_mul_spatialDiv
      hv11.gradient_periodic
    have hibp_v := hv1.hasPeriodicWeakGrad.integral_inner_eq_neg_mul_spatialDiv
      (hη11.gradient_periodic.add hηv_cd)
    have hdiv1 : ∀ y, spatialDiv (fun z ↦ ∇ η z + η z • ∇ v z) y =
        Δ η y + spatialDiv (fun z ↦ η z • ∇ v z) y := fun y ↦ by
      rw [← spatialDiv_gradient_eq_laplacian hη2.1 y, spatialDiv_apply, spatialDiv_apply,
        spatialDiv_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_add i
        ((hη11.gradient_periodic.proj i).1.differentiable one_ne_zero y)
        ((hηv_cd.proj i).1.differentiable one_ne_zero y)
    have hη_lap_int : Integrable (fun x ↦ (η x - 1) * Δ v x) (torusMeasure 1) := by
      simpa only [smul_eq_mul] using integrable_smul_periodicContDiff
        (hη0.sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩).integrable hv02.laplacian_periodic
    have hv_div_int : Integrable (fun x ↦ v x *
        (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x)) (torusMeasure 1) := by
      simpa only [smul_eq_mul] using integrable_smul_periodicContDiff
        hv0.integrable (hη02.laplacian_periodic.add hηv_cd.spatialDiv_of_one)
    have h_in1_int : Integrable (fun x ↦ ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ) (torusMeasure 1) :=
      integrable_inner_periodicContDiff (hv01.gradient_periodic.of_le bot_le).integrable
        (hη01.gradient_periodic.add (hηv_cd.of_le bot_le))
    have h_in2_int : Integrable (fun x ↦ ⟪∇ η x, ∇ v x⟫_ℝ) (torusMeasure 1) :=
      integrable_inner_periodicContDiff (hη01.gradient_periodic.of_le bot_le).integrable
        hv01.gradient_periodic
    have hlap_v0 : ∫ x in unitCube 1, Δ v x = 0 := integral_laplacian_unitCube_eq_zero hv2
    have h1_eq : ∫ x in unitCube 1, (η x - 1) * Δ v x =
        - ∫ x in unitCube 1, ⟪∇ η x, ∇ v x⟫_ℝ := by
      have hsp : (fun x ↦ (η x - 1) * Δ v x) = fun x ↦ η x * Δ v x - Δ v x := by
        funext x; ring
      have hηΔ : Integrable (fun x ↦ η x * Δ v x) (torusMeasure 1) := by
        simpa only [smul_eq_mul] using
          integrable_smul_periodicContDiff hη0.integrable hv02.laplacian_periodic
      have hs := integral_sub_unitCube hηΔ hv02.laplacian_periodic.integrable
      rw [hsp, hs, hlap_v0, sub_zero]
      have h2_eq : ∫ x in unitCube 1, ⟪∇ η x, ∇ v x⟫_ℝ = - ∫ x in unitCube 1, η x * Δ v x := by
        simpa [spatialDiv_gradient_eq_laplacian hv2.1, hη1.periodicWeakGrad_ae_eq] using hibp_η
      linarith
    have h2_eq : - ∫ x in unitCube 1, v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x) =
        ∫ x in unitCube 1, ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ := by
      have hsp := hibp_v
      simp_rw [hdiv1] at hsp
      have hv_wg := hv1.periodicWeakGrad_ae_eq
      have hcongr : ∫ x in unitCube 1, ⟪periodicWeakGrad v x, ∇ η x + η x • ∇ v x⟫_ℝ =
          ∫ x in unitCube 1, ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ :=
        integral_congr_ae (hv_wg.mono fun x hx ↦ by dsimp only; rw [hx])
      linarith
    have hibp_sum : ∫ x in unitCube 1, ((η x - 1) * Δ v x -
        v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x)) =
        ∫ x in unitCube 1, (η x * ‖∇ v x‖ ^ 2) := by
      rw [integral_sub_unitCube hη_lap_int hv_div_int, h1_eq, sub_eq_add_neg, h2_eq]
      have h4 := integral_add_unitCube h_in2_int.neg h_in1_int
      change ∫ x in unitCube 1, (-⟪∇ η x, ∇ v x⟫_ℝ + ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ) =
          (∫ x in unitCube 1, -⟪∇ η x, ∇ v x⟫_ℝ) +
            ∫ x in unitCube 1, ⟪∇ v x, ∇ η x + η x • ∇ v x⟫_ℝ at h4
      have h_neg : ∫ x in unitCube 1, (-⟪∇ η x, ∇ v x⟫_ℝ) =
          -∫ x in unitCube 1, ⟪∇ η x, ∇ v x⟫_ℝ := by
        change ∫ x, _ ∂torusMeasure 1 = _; exact integral_neg _
      rw [← h_neg, ← h4]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (∇ η x) (∇ v x)]
      ring
    have hDv_sq : IsPeriodicContDiff 0 (fun x ↦ ‖∇ v x‖ ^ 2) := by
      have heq : (fun x ↦ ‖∇ v x‖ ^ 2) = fun x ↦ ⟪∇ v x, ∇ v x⟫_ℝ := by
        funext x; rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact (hv01.gradient_periodic.of_le bot_le).inner (hv01.gradient_periodic.of_le bot_le)
    have hη_log_cd : IsPeriodicContDiff 0 (fun x ↦ (η x - 1) * Real.log (η x)) := by
      refine ⟨contDiff_zero.mpr ((hη0.1.continuous.sub continuous_const).mul
        (hη0.1.continuous.log fun x ↦ (hη_pos x).ne')), fun x k ↦ ?_⟩
      dsimp only; rw [hη0.2 x k]
    have hpos_int : Integrable (fun x ↦ (η x - 1) * Real.log (η x) +
        ((η x + 1) / 2) * ‖∇ v x‖ ^ 2) (torusMeasure 1) := by
      have hηp2 : IsPeriodicContDiff 0 (fun x ↦ (η x + 1) / 2) :=
        ⟨(hη0.1.add contDiff_const).div_const 2, fun x k ↦ by dsimp only; rw [hη0.2 x k]⟩
      exact hη_log_cd.integrable.add (hηp2.mul hDv_sq).integrable
    have hηDv2_int : Integrable (fun x ↦ η x * ‖∇ v x‖ ^ 2) (torusMeasure 1) :=
      (hη0.mul hDv_sq).integrable
    have hdiff_zero : ∫ x in unitCube 1, ((η x - 1) * Δ v x -
        v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x) - η x * ‖∇ v x‖ ^ 2) = 0 := by
      have hs := integral_sub_unitCube (hη_lap_int.sub hv_div_int) hηDv2_int
      change ∫ x in unitCube 1, ((η x - 1) * Δ v x -
          v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x) - η x * ‖∇ v x‖ ^ 2) =
          (∫ x in unitCube 1, ((η x - 1) * Δ v x -
            v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x))) -
            ∫ x in unitCube 1, η x * ‖∇ v x‖ ^ 2 at hs
      rw [hs, hibp_sum, sub_self]
    have hd := integral_add_unitCube hpos_int ((hη_lap_int.sub hv_div_int).sub hηDv2_int)
    change ∫ x in unitCube 1, (((η x - 1) * Real.log (η x) + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2) +
        ((η x - 1) * Δ v x -
          v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x) - η x * ‖∇ v x‖ ^ 2)) =
        (∫ x in unitCube 1, ((η x - 1) * Real.log (η x) + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2)) +
          ∫ x in unitCube 1, ((η x - 1) * Δ v x -
            v x * (Δ η x + spatialDiv (fun y ↦ η y • ∇ v y) x) - η x * ‖∇ v x‖ ^ 2) at hd
    rw [hdiff_zero, add_zero] at hd
    have h_pos_pt : ∀ x, 0 ≤ (η x - 1) * Real.log (η x) + ((η x + 1) / 2) * ‖∇ v x‖ ^ 2 :=
      fun x ↦ by
        have hx := hη_pos x
        have h1 : 0 ≤ (η x - 1) * Real.log (η x) := by
          rcases le_total (η x) 1 with hle | hge
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
              (Real.log_nonpos hx.le hle)
          · exact mul_nonneg (sub_nonneg.mpr hge) (Real.log_nonneg hge)
        have h2 : 0 ≤ ((η x + 1) / 2) * ‖∇ v x‖ ^ 2 := by positivity
        linarith
    have hint_pos : 0 ≤ ∫ x in unitCube 1, ((η x - 1) * Real.log (η x) +
        ((η x + 1) / 2) * ‖∇ v x‖ ^ 2) := integral_nonneg h_pos_pt
    rw [← hd] at hint_pos
    refine hint_pos.trans_eq (setIntegral_congr_fun (measurableSet_unitCube 1) fun x _ ↦ ?_)
    dsimp [P, witQLogProb, m, u]
    rw [hdiv_v, hdiv_η, hdiv_b, inner_zero_left]
    ring
  have hstrong : IsQuadraticStrongSol P ∞ ∞ m u := by
    refine ⟨hm_W1, hu_W2.memPeriodicW1p, ae_of_all _ fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
    · simp [P, witQLogProb, m]
    · exact (integrable_zero _ _ _).congr (hu_wg.mono fun x hx ↦ by simp [hx])
    · exact (integrable_zero _ _ _).congr (hu_wg.mono fun x hx ↦ by simp [hx])
    · intro φ _
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu_wg] with x hx
      simp [P, witQLogProb, m, u, hx]
    · intro ψ _
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hm_wg, hu_wg] with x hmx hux
      simp [P, witQLogProb, m, u, hmx, hux]
  have hm_pos : Assump2_2 m := ⟨1, zero_lt_one, ae_of_all _ fun _ ↦ le_rfl⟩
  have hF_strict : ∀ (x : Euc 1) (s : ℝ), 0 < s → 0 < P.derivM x s := fun x s hs ↦ by
    have hfun : P.F x = fun t : ℝ ↦ Real.log t := funext fun t ↦ by
      simp [P, witQLogProb]
    rw [QuadraticProblem.derivM, hfun, (Real.hasDerivAt_log hs.ne').deriv]
    exact inv_pos.mpr hs
  obtain ⟨hm_eq, hu_eq⟩ :=
    theorem_5_9_quadratic_uniqueness hweak hstrong hu_W2 hm_pos hF_strict
  exact ⟨1, P, m, u, m, u, hweak, hstrong, hu_W2, hm_pos, hF_strict, hm_eq, hu_eq⟩

end Witness

end Papers.arxiv_2604_00681
