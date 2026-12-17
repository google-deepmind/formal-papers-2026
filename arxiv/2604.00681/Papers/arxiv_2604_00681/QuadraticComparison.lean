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

public import Papers.arxiv_2604_00681.QuadraticWeakComparison

import Papers.arxiv_2604_00681.StationaryComparison
import Papers.arxiv_2604_00681.StationaryUniqueness

/-!
# Quadratic Strong Identity, Subtracted Inequality, and Linearized Identity (`Section 5`)

This module proves the extended strong equation `\eqref{EQ:StrongQ}`, the subtracted variational
inequality `\eqref{eq:stron-weak-var}`, and the linearized identity `\eqref{eq:estinepsi1}` used
in Theorem 5.9 (`\label{Th:uniq-Q}`) from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `quad_strong_eq_ext` (`\eqref{EQ:StrongQ}`): extended strong identity tested by
  `(η - m_t, v - u_t)`.
* `quad_diff_ineq` (`\eqref{eq:stron-weak-var}`): subtracted variational inequality
  `ℐ[η, v] ≥ 0`.
* `quad_linearized_identity` (`\eqref{eq:estinepsi1}`): linearized variational identity for
  `(ηbar, vbar) ∈ C^2_per(𝕋^d) × C^2_per(𝕋^d)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Extended Strong Identity (`\eqref{EQ:StrongQ}`) and Subtracted Inequality -/

section StrongEqExtAndDiffIneq

private lemma partialDeriv_mul_contDiff {d : ℕ} {f g : Euc d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d) (x : Euc d) :
    partialDeriv i (fun y ↦ f y * g y) x =
      f x * partialDeriv i g x + partialDeriv i f x * g x := by
  have hdf := ((hf.differentiable one_ne_zero x).hasFDerivAt)
  have hdg := ((hg.differentiable one_ne_zero x).hasFDerivAt)
  have hm : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hdf.mul hdg).fderiv
  simp only [partialDeriv_apply, hm, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma strongSol_a_grad_ibp {d : ℕ} {P : QuadraticProblem d} {u : Euc d → ℝ}
    (hu_W2 : MemPeriodicW2p ∞ u) {φ : Euc d → ℝ} (hφ : IsPeriodicContDiff ∞ φ) :
    ∫ x in unitCube d, ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ =
      - ∫ x in unitCube d, φ x *
        (P.a x * periodicWeakLaplacian u x + ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ) := by
  have ha1 : IsPeriodicContDiff 1 P.a := P.ha.of_le (by simp)
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le bot_le
  have hψ : IsPeriodicContDiff 1 (fun y ↦ P.a y * φ y) := ha1.mul hφ1
  have hu2 : MemPeriodicW2p 2 u := memPeriodicW2p_mono_exponent le_top hu_W2
  have hhess := hu2.hasPeriodicWeakHessian
  have h_comp : ∀ i : Fin d,
      ∫ x in unitCube d, periodicWeakGrad u x i * (P.a x * partialDeriv i φ x) =
        - ∫ x in unitCube d, φ x *
          (P.a x * periodicWeakHessian u x i i +
            partialDeriv i P.a x * periodicWeakGrad u x i) := by
    intro i
    have hibp := hhess.integral_mul_partialDeriv hψ i i
    have hpt : (fun x ↦ periodicWeakGrad u x i * partialDeriv i (fun y ↦ P.a y * φ y) x) =
        fun x ↦ periodicWeakGrad u x i * (P.a x * partialDeriv i φ x) +
          φ x * (partialDeriv i P.a x * periodicWeakGrad u x i) := funext fun x ↦ by
      rw [partialDeriv_mul_contDiff ha1.1 hφ1.1 i x]; ring
    have hpt2 : (fun x ↦ (P.a x * φ x) * periodicWeakHessian u x i i) =
        fun x ↦ φ x * (P.a x * periodicWeakHessian u x i i) := funext fun x ↦ by ring
    have hi1 : Integrable (fun x ↦ periodicWeakGrad u x i * (P.a x * partialDeriv i φ x))
        (torusMeasure d) := by
      have heq : (fun x ↦ periodicWeakGrad u x i * (P.a x * partialDeriv i φ x)) =
          fun x ↦ (P.a x * partialDeriv i φ x) * periodicWeakGrad u x i :=
        funext fun x ↦ mul_comm _ _
      rw [heq]
      exact integrable_periodicContDiff_smul (ha0.mul (hφ1.partialDeriv_of_one i))
        (integrable_euc_proj hhess.hasPeriodicWeakGrad.integrable_grad i)
    have hi2 : Integrable (fun x ↦ φ x * (partialDeriv i P.a x * periodicWeakGrad u x i))
        (torusMeasure d) := by
      have heq : (fun x ↦ φ x * (partialDeriv i P.a x * periodicWeakGrad u x i)) =
          fun x ↦ (φ x * partialDeriv i P.a x) * periodicWeakGrad u x i :=
        funext fun x ↦ by ring
      rw [heq]
      exact integrable_periodicContDiff_smul (hφ0.mul (ha1.partialDeriv_of_one i))
        (integrable_euc_proj hhess.hasPeriodicWeakGrad.integrable_grad i)
    have hi_a : Integrable (fun x ↦ φ x * (P.a x * periodicWeakHessian u x i i))
        (torusMeasure d) := by
      simpa only [smul_eq_mul, mul_assoc] using
        integrable_periodicContDiff_smul (hφ0.mul ha0) (integrable_hess_entry hhess.integrable i i)
    rw [hpt, integral_add_unitCube hi1 hi2, hpt2] at hibp
    have hsum : ∫ x in unitCube d, φ x * (P.a x * periodicWeakHessian u x i i +
        partialDeriv i P.a x * periodicWeakGrad u x i) =
        (∫ x in unitCube d, φ x * (P.a x * periodicWeakHessian u x i i)) +
          ∫ x in unitCube d, φ x * (partialDeriv i P.a x * periodicWeakGrad u x i) := by
      simpa only [mul_add] using integral_add_unitCube hi_a hi2
    linarith
  have hLHS : (fun x ↦ ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin d,
        periodicWeakGrad u x i * (P.a x * partialDeriv i φ x) := funext fun x ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_partialDeriv, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hRHS : (fun x ↦ φ x * (P.a x * periodicWeakLaplacian u x +
      ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ)) =
      fun x ↦ ∑ i : Fin d, φ x * (P.a x * periodicWeakHessian u x i i +
        partialDeriv i P.a x * periodicWeakGrad u x i) := funext fun x ↦ by
    rw [periodicWeakLaplacian_def, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradient_apply_eq_partialDeriv, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]
    ring
  have hiL : ∀ i : Fin d, Integrable (fun x ↦ periodicWeakGrad u x i *
      (P.a x * partialDeriv i φ x)) (torusMeasure d) := fun i ↦ by
    have heq : (fun x ↦ periodicWeakGrad u x i * (P.a x * partialDeriv i φ x)) =
        fun x ↦ (P.a x * partialDeriv i φ x) * periodicWeakGrad u x i :=
      funext fun x ↦ mul_comm _ _
    rw [heq]
    exact integrable_periodicContDiff_smul (ha0.mul (hφ1.partialDeriv_of_one i))
      (integrable_euc_proj hhess.hasPeriodicWeakGrad.integrable_grad i)
  have hiR : ∀ i : Fin d, Integrable (fun x ↦ φ x * (P.a x * periodicWeakHessian u x i i +
      partialDeriv i P.a x * periodicWeakGrad u x i)) (torusMeasure d) := fun i ↦ by
    have ha' : Integrable (fun x ↦ φ x * (P.a x * periodicWeakHessian u x i i))
        (torusMeasure d) := by
      simpa only [smul_eq_mul, mul_assoc] using
        integrable_periodicContDiff_smul (hφ0.mul ha0) (integrable_hess_entry hhess.integrable i i)
    have hb' : Integrable (fun x ↦ (φ x * partialDeriv i P.a x) * periodicWeakGrad u x i)
        (torusMeasure d) :=
      integrable_periodicContDiff_smul (hφ0.mul (ha1.partialDeriv_of_one i))
        (integrable_euc_proj hhess.hasPeriodicWeakGrad.integrable_grad i)
    have hsplit : (fun x ↦ φ x * (P.a x * periodicWeakHessian u x i i +
        partialDeriv i P.a x * periodicWeakGrad u x i)) =
        (fun x ↦ φ x * (P.a x * periodicWeakHessian u x i i)) +
          fun x ↦ (φ x * partialDeriv i P.a x) * periodicWeakGrad u x i := funext fun x ↦ by
      dsimp only [Pi.add_apply]; ring
    rw [hsplit]
    exact ha'.add hb'
  rw [hLHS, hRHS]
  rw [torusMeasure_eq] at hiL hiR
  rw [integral_sum_finset Finset.univ (fun i _ ↦ hiL i),
    integral_sum_finset Finset.univ (fun i _ ↦ hiR i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ h_comp i

/-- **Extended strong identity (`\eqref{EQ:StrongQ}`)**: tested against
`(η - m_t, v - u_t)` for `(η, v) ∈ W^{1,∞}(𝕋^d) × W^{2,∞}(𝕋^d)`. -/
theorem quad_strong_eq_ext {d : ℕ} {P : QuadraticProblem d} {m u m_t u_t η v : Euc d → ℝ}
    (hstrong : IsQuadraticStrongSol P ∞ ∞ m u) (hu_W2 : MemPeriodicW2p ∞ u)
    (hm_pos : Assump2_2 m) (hweak : IsQuadraticWeakSol P 2 2 m_t u_t)
    (hη : MemPeriodicW1p ∞ η) (hv : MemPeriodicW2p ∞ v) :
    ∫ x in unitCube d,
      ((η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ - ⟪P.b x, periodicWeakGrad u x⟫_ℝ -
          ‖periodicWeakGrad u x‖ ^ 2 / 2 + P.F x (m x)) +
        ((v x - u_t x) * (m x - 1) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ)) = 0 := by
  obtain ⟨c₀, hc₀, hc₀_ae⟩ := id hm_pos
  let Mm : ℝ := max c₀ (eLpNorm m ∞ (torusMeasure d)).toReal
  have hm_Icc : ∀ᵐ x ∂torusMeasure d, m x ∈ Icc c₀ Mm := by
    filter_upwards [hc₀_ae, ae_norm_le_eLpNorm_top hstrong.1.memLp] with x hx1 hx2
    exact ⟨hx1, ((le_abs_self (m x)).trans (Real.norm_eq_abs _ ▸ hx2)).trans (le_max_right _ _)⟩
  have hm2 : MemPeriodicW1p 2 m := hstrong.1.mono_exponent le_top
  have hu2 : MemPeriodicW2p 2 u := memPeriodicW2p_mono_exponent le_top hu_W2
  have hm_t2 : MemLp m_t 2 (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.1
  have hu_tW12 : MemPeriodicW1p 2 u_t := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.2.1
  have hη2 : MemPeriodicW1p 2 η := hη.mono_exponent le_top
  have hv2 : MemPeriodicW2p 2 v := memPeriodicW2p_mono_exponent le_top hv
  have ha1 : IsPeriodicContDiff 1 P.a := P.ha.of_le (by simp)
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hDa0 : IsPeriodicContDiff 0 (∇ P.a) := ha1.gradient_of_one
  have hb0 : IsPeriodicContDiff 0 P.b := P.hb.of_le bot_le
  have hF_mem : MemLp (fun x ↦ P.F x (m x)) 2 (torusMeasure d) :=
    memLp_of_le_top (memLp_F_of_mem_Icc P hc₀ hstrong.1.memLp.aestronglyMeasurable.aemeasurable
      hm_Icc)
  let R : Euc d → ℝ := fun x ↦ -u x + P.a x * periodicWeakLaplacian u x +
    ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ - ⟪P.b x, periodicWeakGrad u x⟫_ℝ -
    ‖periodicWeakGrad u x‖ ^ 2 / 2 + P.F x (m x)
  have hR_mem : MemLp R 2 (torusMeasure d) := by
    have h1 := hu2.memLp.neg.add (memLp_periodicContDiff_smul ha0 hu2.memLp_laplacian)
    have h2 : MemLp (fun x ↦ ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ) 2 (torusMeasure d) :=
      memLp_inner_periodicContDiff hDa0 hu2.memLp_grad
    have h3 : MemLp (fun x ↦ ⟪P.b x, periodicWeakGrad u x⟫_ℝ) 2 (torusMeasure d) :=
      memLp_inner_periodicContDiff hb0 hu2.memLp_grad
    have h4 : MemLp (fun x ↦ ‖periodicWeakGrad u x‖ ^ 2 / 2) 2 (torusMeasure d) :=
      memLp_norm_sq_div_two hu_W2.memLp_grad
    exact ((((h1.add h2).sub h3).sub h4).add hF_mem)
  have hR_ae : R =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_periodic_contDiff_mul_eq_zero (hR_mem.integrable one_le_two)
      fun φ hφ ↦ ?_
    have hpde := hstrong.2.2.2.2.2.2.1 φ hφ
    have hibp := strongSol_a_grad_ibp (P := P) hu_W2 hφ
    have hpt : (fun x ↦ φ x * R x) = fun x ↦
        (-u x * φ x - (φ x * -(P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ)) -
          (⟪P.b x, periodicWeakGrad u x⟫_ℝ + ‖periodicWeakGrad u x‖ ^ 2 / 2 -
            P.F x (m x)) * φ x) := funext fun x ↦ by dsimp only [R]; ring
    have hφ0 := hφ.of_le bot_le
    have hφ1 : IsPeriodicContDiff 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have i1 : Integrable (fun x ↦ -u x * φ x) (torusMeasure d) := by
      simpa only [smul_eq_mul, mul_comm, Pi.neg_apply] using
        integrable_smul_periodicContDiff (hu2.memLp.integrable one_le_two).neg hφ0
    have i2 : Integrable (fun x ↦ φ x * -(P.a x * periodicWeakLaplacian u x +
        ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ)) (torusMeasure d) := by
      have hm2' : MemLp (fun x ↦ -(P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ)) 2 (torusMeasure d) :=
        ((memLp_periodicContDiff_smul ha0 hu2.memLp_laplacian).add
          (memLp_inner_periodicContDiff hDa0 hu2.memLp_grad)).neg
      simpa only [smul_eq_mul] using
        integrable_periodicContDiff_smul hφ0 (hm2'.integrable one_le_two)
    have i3 : Integrable (fun x ↦ (⟪P.b x, periodicWeakGrad u x⟫_ℝ +
        ‖periodicWeakGrad u x‖ ^ 2 / 2 - P.F x (m x)) * φ x) (torusMeasure d) := by
      have hm3' : MemLp (fun x ↦ ⟪P.b x, periodicWeakGrad u x⟫_ℝ +
          ‖periodicWeakGrad u x‖ ^ 2 / 2 - P.F x (m x)) 2 (torusMeasure d) :=
        ((memLp_inner_periodicContDiff hb0 hu2.memLp_grad).add
          (memLp_norm_sq_div_two hu_W2.memLp_grad)).sub hF_mem
      simpa only [smul_eq_mul] using
        integrable_smul_periodicContDiff (hm3'.integrable one_le_two) hφ0
    have i_ag : Integrable (fun x ↦ ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ) (torusMeasure d) :=
      integrable_inner_L2 (memLp_periodicContDiff_smul ha0 hu2.memLp_grad)
        (hφ1.gradient_of_one.memLp 2)
    have iA : Integrable (fun x ↦ -u x * φ x - ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ)
        (torusMeasure d) :=
      i1.sub i_ag
    have hibp_neg : ∫ x in unitCube d, ⟪P.a x • periodicWeakGrad u x, ∇ φ x⟫_ℝ =
        ∫ x in unitCube d, φ x * -(P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ) := by
      have heq : (fun x ↦ φ x * -(P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ)) =
          fun x ↦ -(φ x * (P.a x * periodicWeakLaplacian u x +
            ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ)) := funext fun x ↦ by ring
      rw [heq, integral_neg_unitCube, hibp]
    have i12 : Integrable
        (fun x ↦ -u x * φ x -
          φ x * -(P.a x * periodicWeakLaplacian u x + ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ))
        (torusMeasure d) := i1.sub i2
    rw [integral_sub_unitCube iA i3, integral_sub_unitCube i1 i_ag] at hpde
    rw [hpt, integral_sub_unitCube i12 i3, integral_sub_unitCube i1 i2, ← hibp_neg]
    exact hpde
  have hI1_zero : ∫ x in unitCube d, (η x - m_t x) * R x = 0 := by
    have hae0 : (fun x ↦ (η x - m_t x) * R x) =ᵐ[torusMeasure d] fun _ ↦ 0 := by
      filter_upwards [hR_ae] with x hx
      dsimp only [Pi.zero_apply] at hx
      rw [hx, mul_zero]
    rw [← torusMeasure_eq, integral_congr_ae hae0, integral_zero]
  have hJ_mem : MemLp (fun x ↦
      P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x) 2
      (torusMeasure d) := by
    have hm_top : MemLp m ∞ (torusMeasure d) := hstrong.1.memLp
    have h1 := memLp_periodicContDiff_smul ha0 hm2.memLp_grad
    have h2 : MemLp (fun x ↦ m x • periodicWeakGrad u x) 2 (torusMeasure d) := by
      refine MemLp.of_bound (hm2.memLp.aestronglyMeasurable.smul
        hu2.memLp_grad.aestronglyMeasurable) ((eLpNorm m ∞ (torusMeasure d)).toReal *
          (eLpNorm (periodicWeakGrad u) ∞ (torusMeasure d)).toReal) ?_
      filter_upwards [ae_norm_le_eLpNorm_top hm_top,
        ae_norm_le_eLpNorm_top hu_W2.memLp_grad] with x hmx hux
      rw [norm_smul]
      exact mul_le_mul hmx hux (norm_nonneg _) ENNReal.toReal_nonneg
    have h3 := memLp_smul_periodicContDiff hm2.memLp hb0
    exact (h1.add h2).add h3
  have hm1_mem : MemLp (fun x ↦ m x - 1) 2 (torusMeasure d) := hm2.memLp.sub (memLp_const 1)
  have hI2_zero : ∫ x in unitCube d,
      ((v x - u_t x) * (m x - 1) +
        ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
          P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ) = 0 := by
    let w : Euc d → ℝ := fun x ↦ v x - u_t x
    have hw_W12 : MemPeriodicW1p 2 w := hv2.memPeriodicW1p.sub hu_tW12
    let δk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hδ : ∀ k : ℕ, 0 < δk k := fun k ↦ by positivity
    let ψk : ℕ → Euc d → ℝ := fun k ↦ periodicMollify (δk k) (hδ k) w
    have hψk_cd : ∀ k, IsPeriodicContDiff ∞ (ψk k) := fun k ↦
      isPeriodicContDiff_periodicMollify (hδ k) hw_W12.hasPeriodicWeakGrad.integrable
    let J : Euc d → Euc d := fun x ↦
      P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x
    have hψk_mem : ∀ k, MemLp (ψk k) 2 (torusMeasure d) := fun k ↦
      ((hψk_cd k).of_le bot_le).memLp 2
    have hDψk_mem : ∀ k, MemLp (∇ (ψk k)) 2 (torusMeasure d) := fun k ↦
      ((hψk_cd k).of_le (WithTop.coe_le_coe.mpr le_top)).gradient_of_one.memLp 2
    have hDw_ae : periodicWeakGrad w =ᵐ[torusMeasure d]
        fun x ↦ periodicWeakGrad v x - periodicWeakGrad u_t x :=
      periodicWeakGrad_sub_ae_eq hv2.memPeriodicW1p hu_tW12
    have hψk_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ψk k x - w x) 2 (torusMeasure d)).toReal)
        atTop (𝓝 0) :=
      tendsto_inv_add_two_periodicMollify (by norm_num) (by simp) hw_W12.memLp
    have hDψk_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ∇ (ψk k) x -
        (periodicWeakGrad v x - periodicWeakGrad u_t x)) 2 (torusMeasure d)).toReal)
        atTop (𝓝 0) := by
      have ht := tendsto_inv_add_two_periodicMollify (d := d) (p := 2) (by norm_num) (by simp)
        hw_W12.memLp_grad
      refine ht.congr' (Eventually.of_forall fun k ↦ ?_)
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [hDw_ae] with x hx
      rw [gradient_periodicMollify_eq (hδ k) hw_W12.hasPeriodicWeakGrad, hx]
    have hl1 := tendsto_integral_bilin_of_L2 (ContinuousLinearMap.mul ℝ ℝ) hψk_mem hw_W12.memLp
      (fun _ ↦ hm1_mem) hm1_mem hψk_t (tendsto_eLpNorm_two_const _)
    have hl2 := tendsto_integral_bilin_of_L2 (innerSL ℝ) hDψk_mem
      (hv2.memLp_grad.sub hu_tW12.memLp_grad) (fun _ ↦ hJ_mem) hJ_mem hDψk_t
      (tendsto_eLpNorm_two_const _)
    have hsum_t' : Tendsto (fun k ↦ (∫ x in unitCube d, ψk k x * (m x - 1)) +
        ∫ x in unitCube d, ⟪∇ (ψk k) x, J x⟫_ℝ) atTop
        (𝓝 ((∫ x in unitCube d, w x * (m x - 1)) +
          ∫ x in unitCube d, ⟪periodicWeakGrad v x - periodicWeakGrad u_t x, J x⟫_ℝ)) :=
      hl1.add hl2
    have hseq0 : ∀ k : ℕ, (∫ x in unitCube d, ψk k x * (m x - 1)) +
        ∫ x in unitCube d, ⟪∇ (ψk k) x, J x⟫_ℝ = 0 := fun k ↦ by
      have hpde := hstrong.2.2.2.2.2.2.2 (ψk k) (hψk_cd k)
      have i1 : Integrable (fun x ↦ ψk k x * (m x - 1)) (torusMeasure d) :=
        (hψk_mem k).integrable_mul hm1_mem
      have i2 := integrable_inner_L2 (hDψk_mem k) hJ_mem
      have heq1 : (fun x ↦ (m x - 1) * ψk k x + ⟪P.a x • periodicWeakGrad m x +
          m x • P.b x + m x • periodicWeakGrad u x, ∇ (ψk k) x⟫_ℝ) =
          fun x ↦ ψk k x * (m x - 1) + ⟪∇ (ψk k) x, J x⟫_ℝ := funext fun x ↦ by
        dsimp only [J]
        rw [mul_comm (m x - 1) _, real_inner_comm]
        congr 2; abel
      rw [heq1, integral_add_unitCube i1 i2] at hpde
      exact hpde
    have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hlim0 : (∫ x in unitCube d, w x * (m x - 1)) +
        ∫ x in unitCube d, ⟪periodicWeakGrad v x - periodicWeakGrad u_t x, J x⟫_ℝ = 0 :=
      tendsto_nhds_unique hsum_t' (hconst.congr fun k ↦ (hseq0 k).symm)
    have i1 : Integrable (fun x ↦ w x * (m x - 1)) (torusMeasure d) :=
      hw_W12.memLp.integrable_mul hm1_mem
    have i2 : Integrable (fun x ↦ ⟪periodicWeakGrad v x - periodicWeakGrad u_t x, J x⟫_ℝ)
        (torusMeasure d) :=
      integrable_inner_L2 (hv2.memLp_grad.sub hu_tW12.memLp_grad) hJ_mem
    rw [← integral_add_unitCube i1 i2] at hlim0
    exact hlim0
  have i1 : Integrable (fun x ↦ (η x - m_t x) * R x) (torusMeasure d) :=
    (hη2.memLp.sub hm_t2).integrable_mul hR_mem
  have i2 : Integrable (fun x ↦ (v x - u_t x) * (m x - 1) +
      ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
        P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ)
      (torusMeasure d) :=
    ((hv2.memLp.sub hu_tW12.memLp).integrable_mul hm1_mem).add
      (integrable_inner_L2 (hv2.memLp_grad.sub hu_tW12.memLp_grad) hJ_mem)
  change ∫ x in unitCube d, ((η x - m_t x) * R x + ((v x - u_t x) * (m x - 1) +
    ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
      P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ)) = 0
  rw [integral_add_unitCube i1 i2, hI1_zero, hI2_zero, zero_add]

/-- **Subtracted variational inequality (`\eqref{eq:stron-weak-var}`)**: `ℐ[η, v] ≥ 0` for all
`(η, v) ∈ W^{1,∞}(𝕋^d) × W^{2,∞}(𝕋^d)` with `essinf η > 0`. -/
theorem quad_diff_ineq {d : ℕ} {P : QuadraticProblem d} {m u m_t u_t η v : Euc d → ℝ}
    (hweak : IsQuadraticWeakSol P 2 2 m_t u_t)
    (hstrong : IsQuadraticStrongSol P ∞ ∞ m u) (hu_W2 : MemPeriodicW2p ∞ u)
    (hm_pos : Assump2_2 m)
    (hη : MemPeriodicW1p ∞ η) (hη_pos : Assump2_2 η) (hv : MemPeriodicW2p ∞ v) :
    0 ≤ ∫ x in unitCube d,
      ((η x - m_t x) * (u x - v x + P.a x * (periodicWeakLaplacian v x -
            periodicWeakLaplacian u x) +
          ⟪∇ P.a x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
          ⟪P.b x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
          (‖periodicWeakGrad v x‖ ^ 2 / 2 - ‖periodicWeakGrad u x‖ ^ 2 / 2) +
          (P.F x (η x) - P.F x (m x))) +
        ((v x - u_t x) * (η x - m x) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • (periodicWeakGrad η x - periodicWeakGrad m x) +
            (η x • periodicWeakGrad v x - m x • periodicWeakGrad u x) +
            (η x - m x) • P.b x⟫_ℝ)) := by
  have hw := quad_weak_ineq_ext hweak hη hη_pos hv
  have hs := quad_strong_eq_ext hstrong hu_W2 hm_pos hweak hη hv
  obtain ⟨cη, hcη, hcη_ae⟩ := hη_pos
  obtain ⟨cm, hcm, hcm_ae⟩ := hm_pos
  let Mη := max cη (eLpNorm η ∞ (torusMeasure d)).toReal
  let Mm := max cm (eLpNorm m ∞ (torusMeasure d)).toReal
  have hη_Icc : ∀ᵐ x ∂torusMeasure d, η x ∈ Icc cη Mη := by
    filter_upwards [hcη_ae, ae_norm_le_eLpNorm_top hη.memLp] with x h1 h2
    exact ⟨h1, ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ h2)).trans (le_max_right _ _)⟩
  have hm_Icc : ∀ᵐ x ∂torusMeasure d, m x ∈ Icc cm Mm := by
    filter_upwards [hcm_ae, ae_norm_le_eLpNorm_top hstrong.1.memLp] with x h1 h2
    exact ⟨h1, ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ h2)).trans (le_max_right _ _)⟩
  have hm2 : MemPeriodicW1p 2 m := hstrong.1.mono_exponent le_top
  have hu2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hu_W2
  have hη2 : MemPeriodicW1p 2 η := hη.mono_exponent le_top
  have hv2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hv
  have hm_t2 : MemLp m_t 2 (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.1
  have hu_tW12 : MemPeriodicW1p 2 u_t := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.2.1
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hDa0 : IsPeriodicContDiff 0 (∇ P.a) := (P.ha.of_le (by simp)).gradient_of_one
  have hb0 : IsPeriodicContDiff 0 P.b := P.hb.of_le bot_le
  have mk_R : ∀ {w : Euc d → ℝ} {f : Euc d → ℝ} {cf Mf : ℝ}, 0 < cf →
      MemPeriodicW2p ∞ w → MemLp f ∞ (torusMeasure d) →
      (∀ᵐ x ∂torusMeasure d, f x ∈ Icc cf Mf) →
      MemLp (fun x ↦ -w x + P.a x * periodicWeakLaplacian w x +
        ⟪∇ P.a x, periodicWeakGrad w x⟫_ℝ - ⟪P.b x, periodicWeakGrad w x⟫_ℝ -
        ‖periodicWeakGrad w x‖ ^ 2 / 2 + P.F x (f x)) 2 (torusMeasure d) := by
    intro w f cf Mf hcf hw' hf' hf_Icc
    have hw2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hw'
    have h1 := hw2.memLp.neg.add (memLp_periodicContDiff_smul ha0 hw2.memLp_laplacian)
    have h2 : MemLp (fun x ↦ ⟪∇ P.a x, periodicWeakGrad w x⟫_ℝ) 2 (torusMeasure d) :=
      memLp_inner_periodicContDiff hDa0 hw2.memLp_grad
    have h3 : MemLp (fun x ↦ ⟪P.b x, periodicWeakGrad w x⟫_ℝ) 2 (torusMeasure d) :=
      memLp_inner_periodicContDiff hb0 hw2.memLp_grad
    have h4 : MemLp (fun x ↦ ‖periodicWeakGrad w x‖ ^ 2 / 2) 2 (torusMeasure d) :=
      memLp_norm_sq_div_two hw'.memLp_grad
    have h5 := memLp_of_le_top (p := 2)
      (memLp_F_of_mem_Icc P hcf hf'.aestronglyMeasurable.aemeasurable hf_Icc)
    exact ((((h1.add h2).sub h3).sub h4).add h5)
  have mk_J : ∀ {f w : Euc d → ℝ}, MemPeriodicW1p ∞ f → MemPeriodicW2p ∞ w →
      MemLp (fun x ↦ P.a x • periodicWeakGrad f x + f x • periodicWeakGrad w x +
        f x • P.b x) 2 (torusMeasure d) := by
    intro f w hf' hw'
    have hf2 : MemPeriodicW1p 2 f := hf'.mono_exponent le_top
    have hw2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hw'
    have h1 := memLp_periodicContDiff_smul ha0 hf2.memLp_grad
    have h2 : MemLp (fun x ↦ f x • periodicWeakGrad w x) 2 (torusMeasure d) := by
      refine MemLp.of_bound (hf2.memLp.aestronglyMeasurable.smul
        hw2.memLp_grad.aestronglyMeasurable) ((eLpNorm f ∞ (torusMeasure d)).toReal *
          (eLpNorm (periodicWeakGrad w) ∞ (torusMeasure d)).toReal) ?_
      filter_upwards [ae_norm_le_eLpNorm_top hf'.memLp,
        ae_norm_le_eLpNorm_top hw'.memLp_grad] with x hx1 hx2
      rw [norm_smul]
      exact mul_le_mul hx1 hx2 (norm_nonneg _) ENNReal.toReal_nonneg
    have h3 := memLp_smul_periodicContDiff hf2.memLp hb0
    exact (h1.add h2).add h3
  have hi_w : Integrable (fun x ↦
      ((η x - m_t x) * (-v x + P.a x * periodicWeakLaplacian v x +
          ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ - ⟪P.b x, periodicWeakGrad v x⟫_ℝ -
          ‖periodicWeakGrad v x‖ ^ 2 / 2 + P.F x (η x)) +
        ((v x - u_t x) * (η x - 1) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • periodicWeakGrad η x + η x • periodicWeakGrad v x + η x • P.b x⟫_ℝ)))
      (torusMeasure d) := by
    have i1 := (hη2.memLp.sub hm_t2).integrable_mul (mk_R hcη hv hη.memLp hη_Icc)
    have i2 := (hv2.memLp.sub hu_tW12.memLp).integrable_mul (hη2.memLp.sub (memLp_const 1))
    have i3 := integrable_inner_L2 (hv2.memLp_grad.sub hu_tW12.memLp_grad) (mk_J hη hv)
    exact i1.add (i2.add i3)
  have hi_s : Integrable (fun x ↦
      ((η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ - ⟪P.b x, periodicWeakGrad u x⟫_ℝ -
          ‖periodicWeakGrad u x‖ ^ 2 / 2 + P.F x (m x)) +
        ((v x - u_t x) * (m x - 1) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ)))
      (torusMeasure d) := by
    have i1 := (hη2.memLp.sub hm_t2).integrable_mul (mk_R hcm hu_W2 hstrong.1.memLp hm_Icc)
    have i2 := (hv2.memLp.sub hu_tW12.memLp).integrable_mul (hm2.memLp.sub (memLp_const 1))
    have i3 := integrable_inner_L2 (hv2.memLp_grad.sub hu_tW12.memLp_grad) (mk_J hstrong.1 hu_W2)
    exact i1.add (i2.add i3)
  have hsub_nn : 0 ≤ (∫ x in unitCube d,
      ((η x - m_t x) * (-v x + P.a x * periodicWeakLaplacian v x +
          ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ - ⟪P.b x, periodicWeakGrad v x⟫_ℝ -
          ‖periodicWeakGrad v x‖ ^ 2 / 2 + P.F x (η x)) +
        ((v x - u_t x) * (η x - 1) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • periodicWeakGrad η x + η x • periodicWeakGrad v x + η x • P.b x⟫_ℝ))) -
      (∫ x in unitCube d,
      ((η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x +
          ⟪∇ P.a x, periodicWeakGrad u x⟫_ℝ - ⟪P.b x, periodicWeakGrad u x⟫_ℝ -
          ‖periodicWeakGrad u x‖ ^ 2 / 2 + P.F x (m x)) +
        ((v x - u_t x) * (m x - 1) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ))) := by
    rw [hs, sub_zero]; exact hw
  rw [← integral_sub_unitCube hi_w hi_s] at hsub_nn
  refine hsub_nn.trans_eq (setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_)
  have hin : ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
      P.a x • periodicWeakGrad η x + η x • periodicWeakGrad v x + η x • P.b x⟫_ℝ -
      ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
        P.a x • periodicWeakGrad m x + m x • periodicWeakGrad u x + m x • P.b x⟫_ℝ =
      ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
        P.a x • (periodicWeakGrad η x - periodicWeakGrad m x) +
          (η x • periodicWeakGrad v x - m x • periodicWeakGrad u x) +
          (η x - m x) • P.b x⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    rw [smul_sub, sub_smul]
    abel
  rw [inner_sub_right (∇ P.a x), inner_sub_right (P.b x)]
  linarith [hin]

end StrongEqExtAndDiffIneq

/-! ### 4. Linearized Variational Identity (`\eqref{eq:estinepsi1}`) -/

section LinearizedIdentity

private lemma tendsto_abs_ge_zero_of_quadratic_err {L K δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hb : ∀ ε : ℝ, |ε| ≤ δ₀ → 0 ≤ ε * L + K * ε ^ 2) : L = 0 := by
  have hεt : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h0_pos : 0 ≤ L := by
    have ht : Tendsto (fun ε : ℝ ↦ -K * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := -K)).mul hεt
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    have h1 := hb ε (by rw [abs_of_pos hε.1]; exact hε.2.le)
    have h2 : 0 ≤ ε * (L + K * ε) := by linarith [h1]
    have h3 : 0 ≤ L + K * ε := (mul_nonneg_iff_of_pos_left hε.1).mp h2
    linarith
  have h0_neg : L ≤ 0 := by
    have ht : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hεt
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    have h1 := hb (-ε) (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2.le)
    have h2 : 0 ≤ ε * (-L + K * ε) := by nlinarith [h1]
    have h3 : 0 ≤ -L + K * ε := (mul_nonneg_iff_of_pos_left hε.1).mp h2
    linarith
  linarith

/-- **Linearized variational identity (`\eqref{eq:estinepsi1}`)**: for any weak solution
`(m_t, u_t) ∈ L^2 × W^{1,2}`, bounded strong solution `(m, u) ∈ W^{1,∞} × W^{2,∞}` with
`essinf m > 0`, and test pair `(ηbar, vbar) ∈ C^2_per(𝕋^d) × C^2_per(𝕋^d)`. -/
theorem quad_linearized_identity {d : ℕ} {P : QuadraticProblem d}
    {m u m_t u_t ηbar vbar : Euc d → ℝ}
    (hweak : IsQuadraticWeakSol P 2 2 m_t u_t)
    (hstrong : IsQuadraticStrongSol P ∞ ∞ m u) (hu_W2 : MemPeriodicW2p ∞ u)
    (hm_pos : Assump2_2 m)
    (hηbar : IsPeriodicContDiff 2 ηbar) (hvbar : IsPeriodicContDiff 2 vbar) :
    ∫ x in unitCube d,
      ((m x - m_t x) * (-vbar x + P.a x * Δ vbar x + ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
          ⟪P.b x, ∇ vbar x⟫_ℝ - ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ +
          ηbar x * P.derivM x (m x)) +
        ((u x - u_t x) * ηbar x +
          ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
            P.a x • ∇ ηbar x + m x • ∇ vbar x + ηbar x • periodicWeakGrad u x +
            ηbar x • P.b x⟫_ℝ)) = 0 := by
  obtain ⟨c₀, hc₀, hc₀_ae⟩ := id hm_pos
  have hc₀_half : 0 < c₀ / 2 := half_pos hc₀
  let Mm : ℝ := max c₀ (eLpNorm m ∞ (torusMeasure d)).toReal
  have hm_top : MemLp m ∞ (torusMeasure d) := hstrong.1.memLp
  have hm_Icc : ∀ᵐ x ∂torusMeasure d, m x ∈ Icc c₀ Mm := by
    filter_upwards [hc₀_ae, ae_norm_le_eLpNorm_top hm_top] with x hx1 hx2
    exact ⟨hx1, ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hx2)).trans (le_max_right _ _)⟩
  have hηbar0 : IsPeriodicContDiff 0 ηbar := hηbar.of_le bot_le
  have hηbar1 : IsPeriodicContDiff 1 ηbar := hηbar.of_le (by simp)
  have hvbar0 : IsPeriodicContDiff 0 vbar := hvbar.of_le bot_le
  have hvbar1 : IsPeriodicContDiff 1 vbar := hvbar.of_le (by simp)
  have hvbar2 : IsPeriodicContDiff 2 vbar := hvbar
  obtain ⟨M_ηbar, _, hM_ηbar⟩ := hηbar0.bounded
  obtain ⟨M_vbar, _, hM_vbar⟩ := hvbar0.bounded
  obtain ⟨M_Dη, _, hM_Dη⟩ := hηbar1.gradient_of_one.bounded
  obtain ⟨M_Dv, _, hM_Dv⟩ := hvbar1.gradient_of_one.bounded
  obtain ⟨M_Δv, _, hM_Δv⟩ := (isPer_laplacian_of_two hvbar2).bounded
  have hM_ηbar0 : 0 ≤ M_ηbar := (norm_nonneg (ηbar 0)).trans (hM_ηbar 0)
  have hM_vbar0 : 0 ≤ M_vbar := (norm_nonneg (vbar 0)).trans (hM_vbar 0)
  have hM_Dη0 : 0 ≤ M_Dη := (norm_nonneg (∇ ηbar 0)).trans (hM_Dη 0)
  have hM_Dv0 : 0 ≤ M_Dv := (norm_nonneg (∇ vbar 0)).trans (hM_Dv 0)
  have hM_Δv0 : 0 ≤ M_Δv := (norm_nonneg (Δ vbar 0)).trans (hM_Δv 0)
  let δ₀ : ℝ := min 1 (c₀ / (2 * (M_ηbar + 1)))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀1 : δ₀ ≤ 1 := min_le_left _ _
  let M_hi : ℝ := Mm + c₀ / 2
  obtain ⟨M₁, M₂, _, hM₂, hD_bd, hTaylor⟩ :=
    derivM_abs_le_and_quadratic_taylor_of_Icc P hc₀_half (M := M_hi)
  obtain ⟨_, M₁', _, hM₁', _, _, hF_lip⟩ :=
    F_abs_le_and_lipschitz_of_Icc P hc₀_half (M := M_hi)
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hDa0 : IsPeriodicContDiff 0 (∇ P.a) := (P.ha.of_le (by simp)).gradient_of_one
  have hb0 : IsPeriodicContDiff 0 P.b := P.hb.of_le bot_le
  obtain ⟨Ma, _, hMa⟩ := ha0.bounded
  obtain ⟨MDa, _, hMDa⟩ := hDa0.bounded
  obtain ⟨Mb, _, hMb⟩ := hb0.bounded
  have hMa0 : 0 ≤ Ma := (norm_nonneg (P.a 0)).trans (hMa 0)
  have hMDa0 : 0 ≤ MDa := (norm_nonneg (∇ P.a 0)).trans (hMDa 0)
  have hMb0 : 0 ≤ Mb := (norm_nonneg (P.b 0)).trans (hMb 0)
  let MDu : ℝ := (eLpNorm (periodicWeakGrad u) ∞ (torusMeasure d)).toReal
  have hMDu0 : 0 ≤ MDu := ENNReal.toReal_nonneg
  have hDu_ae : ∀ᵐ x ∂torusMeasure d, ‖periodicWeakGrad u x‖ ≤ MDu :=
    ae_norm_le_eLpNorm_top hu_W2.memLp_grad
  have hm2 : MemPeriodicW1p 2 m := hstrong.1.mono_exponent le_top
  have hu2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hu_W2
  have hm_t2 : MemLp m_t 2 (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.1
  have hu_tW12 : MemPeriodicW1p 2 u_t := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.2.1
  let L_integrand : Euc d → ℝ := fun x ↦
    (m x - m_t x) * (-vbar x + P.a x * Δ vbar x + ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
      ⟪P.b x, ∇ vbar x⟫_ℝ - ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ +
      ηbar x * P.derivM x (m x)) +
    ((u x - u_t x) * ηbar x +
      ⟪periodicWeakGrad u x - periodicWeakGrad u_t x,
        P.a x • ∇ ηbar x + m x • ∇ vbar x + ηbar x • periodicWeakGrad u x +
        ηbar x • P.b x⟫_ℝ)
  let L : ℝ := ∫ x in unitCube d, L_integrand x
  let C_diff : ℝ :=
    (M₁' * M_ηbar ^ 2 + (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv) * M_ηbar +
      M_vbar * M_ηbar +
      M_Dv * (Ma * M_Dη + max |c₀| |Mm| * M_Dv + M_ηbar * MDu + M_ηbar * Mb)) +
    (M_Dv * M_Dv * M_ηbar + M_ηbar * M_Dv ^ 2 / 2)
  let K_m : ℝ := ∫ x in unitCube d, |m x - m_t x|
  let K_Du : ℝ := ∫ x in unitCube d, ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖
  have hm_diff_int : Integrable (fun x ↦ m x - m_t x) (torusMeasure d) :=
    (hm2.memLp.sub hm_t2).integrable one_le_two
  have hDu_diff_int : Integrable (fun x ↦ periodicWeakGrad u x - periodicWeakGrad u_t x)
      (torusMeasure d) :=
    (hu2.memLp_grad.sub hu_tW12.memLp_grad).integrable one_le_two
  let K : ℝ := K_m * (M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) + K_Du * (M_ηbar * M_Dv) + C_diff
  refine tendsto_abs_ge_zero_of_quadratic_err (K := K) hδ₀ fun ε hε ↦ ?_
  have hε1 : |ε| ≤ 1 := hε.trans hδ₀1
  let η : Euc d → ℝ := fun x ↦ m x + ε * ηbar x
  let v : Euc d → ℝ := fun x ↦ u x + ε * vbar x
  have hη_Icc : ∀ᵐ x ∂torusMeasure d, η x ∈ Icc (c₀ / 2) M_hi := by
    filter_upwards [hm_Icc] with x hx
    have hη_abs : |ε * ηbar x| ≤ c₀ / 2 := by
      rw [abs_mul]
      have h1 : |ηbar x| ≤ M_ηbar + 1 :=
        (Real.norm_eq_abs _ ▸ hM_ηbar x).trans (by linarith)
      have h2 : |ε| * (M_ηbar + 1) ≤ c₀ / 2 := by
        have := hε.trans (min_le_right _ _)
        calc |ε| * (M_ηbar + 1) ≤ (c₀ / (2 * (M_ηbar + 1))) * (M_ηbar + 1) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = c₀ / 2 := by field_simp
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans h2
    have hab := abs_le.mp hη_abs
    dsimp only [η, M_hi]
    exact ⟨by linarith [hx.1, hab.1], by linarith [hx.2, hab.2]⟩
  have hη_eq : η = m + ε • ηbar := funext fun x ↦ by
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, η]
  have hv_eq : v = u + ε • vbar := funext fun x ↦ by
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
  have hη_W1 : MemPeriodicW1p ∞ η :=
    hη_eq ▸ hstrong.1.add (MemPeriodicW1p.smul ε (hηbar1.memPeriodicW1p ∞))
  have hη_pos : Assump2_2 η := ⟨c₀ / 2, hc₀_half, hη_Icc.mono fun _ hx ↦ hx.1⟩
  have hv_W2 : MemPeriodicW2p ∞ v :=
    hv_eq ▸ hu_W2.add (MemPeriodicW2p.smul ε (hvbar2.memPeriodicW2p (p := ∞)))
  have hdiff := quad_diff_ineq hweak hstrong hu_W2 hm_pos hη_W1 hη_pos hv_W2
  have hDη_ae : periodicWeakGrad η =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakGrad m x + ε • ∇ ηbar x := by
    have hηs : MemPeriodicW1p 2 (fun x ↦ ε * ηbar x) :=
      MemPeriodicW1p.smul ε (hηbar1.memPeriodicW1p 2)
    have h1 := periodicWeakGrad_add_ae_eq (p₁ := 2) (p₂ := 2) hm2 hηs
    have h2 := periodicWeakGrad_smul_ae_eq (p := 2) ε (hηbar1.memPeriodicW1p 2)
    filter_upwards [h1, h2, hηbar1.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx1 hx2 hx3
    dsimp only [η]
    rw [hx1, hx2, hx3]
  have hDv_ae : periodicWeakGrad v =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakGrad u x + ε • ∇ vbar x := by
    have hvs : MemPeriodicW1p 2 (fun x ↦ ε * vbar x) :=
      MemPeriodicW1p.smul ε (hvbar1.memPeriodicW1p 2)
    have h1 := periodicWeakGrad_add_ae_eq (p₁ := 2) (p₂ := 2) hu2.memPeriodicW1p hvs
    have h2 := periodicWeakGrad_smul_ae_eq (p := 2) ε (hvbar1.memPeriodicW1p 2)
    filter_upwards [h1, h2, hvbar1.hasPeriodicWeakGrad.periodicWeakGrad_ae_eq] with x hx1 hx2 hx3
    dsimp only [v]
    rw [hx1, hx2, hx3]
  have hΔv_ae : periodicWeakLaplacian v =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakLaplacian u x + ε * Δ vbar x := by
    have hvs2 : MemPeriodicW2p 2 (fun x ↦ ε * vbar x) :=
      MemPeriodicW2p.smul ε (hvbar2.memPeriodicW2p (p := 2))
    have h1 := periodicWeakLaplacian_add_ae_eq (p₁ := 2) (p₂ := 2) hu2 hvs2
    have h2 := periodicWeakLaplacian_smul_ae_eq (p := 2) ε (hvbar2.memPeriodicW2p (p := 2))
    filter_upwards [h1, h2, isPeriodicContDiff_periodicWeakLaplacian_ae_eq hvbar2]
      with x hx1 hx2 hx3
    dsimp only [v]
    rw [hx1, hx2, hx3]
  have hi_L : Integrable L_integrand (torusMeasure d) := by
    have hm_t' : MemLp (fun x ↦ m x - m_t x) 2 (torusMeasure d) := hm2.memLp.sub hm_t2
    have hderiv_mem := memLp_of_le_top (p := 2) (memLp_derivM_of_mem_Icc P hc₀_half
      hm_top.aestronglyMeasurable.aemeasurable
      (hm_Icc.mono fun x hx ↦ ⟨(half_le_self hc₀.le).trans hx.1,
        hx.2.trans (le_add_of_nonneg_right hc₀_half.le)⟩))
    have h1 : MemLp (fun x ↦ -vbar x + P.a x * Δ vbar x + ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
        ⟪P.b x, ∇ vbar x⟫_ℝ - ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ +
        ηbar x * P.derivM x (m x)) 2 (torusMeasure d) := by
      have p1 : MemLp (fun x ↦ -vbar x + P.a x * Δ vbar x + ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
          ⟪P.b x, ∇ vbar x⟫_ℝ) 2 (torusMeasure d) :=
        ((((hvbar0.neg.add (ha0.mul (isPer_laplacian_of_two hvbar2))).add
          (hDa0.inner hvbar1.gradient_of_one)).sub (hb0.inner hvbar1.gradient_of_one)).memLp 2)
      have p2 : MemLp (fun x ↦ ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ) 2 (torusMeasure d) :=
        memLp_inner_right_periodicContDiff hu2.memLp_grad hvbar1.gradient_of_one
      have p3 := memLp_periodicContDiff_smul hηbar0 hderiv_mem
      exact (p1.sub p2).add (by simpa only [smul_eq_mul] using p3)
    have h2 : MemLp (fun x ↦ P.a x • ∇ ηbar x + m x • ∇ vbar x + ηbar x • periodicWeakGrad u x +
        ηbar x • P.b x) 2 (torusMeasure d) := by
      have q1 := (isPer_smul_vec ha0 hηbar1.gradient_of_one).memLp 2
      have q2 := memLp_smul_periodicContDiff hm2.memLp hvbar1.gradient_of_one
      have q3 := memLp_periodicContDiff_smul hηbar0 hu2.memLp_grad
      have q4 := (isPer_smul_vec hηbar0 hb0).memLp 2
      exact ((q1.add q2).add q3).add q4
    have hi1 := hm_t'.integrable_mul h1
    have hi2 := (hu2.memLp.sub hu_tW12.memLp).integrable_mul (hηbar0.memLp 2)
    have hi3 := integrable_inner_L2 (hu2.memLp_grad.sub hu_tW12.memLp_grad) h2
    exact hi1.add (hi2.add hi3)
  have hi_I : Integrable (fun x ↦
      ((η x - m_t x) * (u x - v x + P.a x * (periodicWeakLaplacian v x -
            periodicWeakLaplacian u x) +
          ⟪∇ P.a x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
          ⟪P.b x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
          (‖periodicWeakGrad v x‖ ^ 2 / 2 - ‖periodicWeakGrad u x‖ ^ 2 / 2) +
          (P.F x (η x) - P.F x (m x))) +
        ((v x - u_t x) * (η x - m x) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • (periodicWeakGrad η x - periodicWeakGrad m x) +
            (η x • periodicWeakGrad v x - m x • periodicWeakGrad u x) +
            (η x - m x) • P.b x⟫_ℝ))) (torusMeasure d) := by
    have hη_W12 : MemPeriodicW1p 2 η := hη_W1.mono_exponent le_top
    have h1 := (hη_W12.memLp.sub hm_t2)
    have hv2 := memPeriodicW2p_mono_exponent (p₂ := 2) le_top hv_W2
    have hF_diff : MemLp (fun x ↦ P.F x (η x) - P.F x (m x)) 2 (torusMeasure d) :=
      (memLp_of_le_top (p := 2) (memLp_F_of_mem_Icc P hc₀_half
        (hη_W12.memLp.aestronglyMeasurable.aemeasurable)
        hη_Icc)).sub (memLp_of_le_top (p := 2) (memLp_F_of_mem_Icc P hc₀
        hm_top.aestronglyMeasurable.aemeasurable hm_Icc))
    have h2 : MemLp (fun x ↦ u x - v x + P.a x * (periodicWeakLaplacian v x -
          periodicWeakLaplacian u x) +
        ⟪∇ P.a x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
        (‖periodicWeakGrad v x‖ ^ 2 / 2 - ‖periodicWeakGrad u x‖ ^ 2 / 2) +
        (P.F x (η x) - P.F x (m x))) 2 (torusMeasure d) := by
      have p1 := (hu2.memLp.sub hv2.memLp).add (memLp_periodicContDiff_smul ha0
        (hv2.memLp_laplacian.sub hu2.memLp_laplacian))
      have p2 := memLp_inner_periodicContDiff hDa0 (hv2.memLp_grad.sub hu2.memLp_grad)
      have p3 := memLp_inner_periodicContDiff hb0 (hv2.memLp_grad.sub hu2.memLp_grad)
      exact (((p1.add p2).sub p3).sub
        ((memLp_norm_sq_div_two hv_W2.memLp_grad).sub
          (memLp_norm_sq_div_two hu_W2.memLp_grad))).add hF_diff
    have i1 := h1.integrable_mul h2
    have i2 := (hv2.memLp.sub hu_tW12.memLp).integrable_mul (hη_W12.memLp.sub hm2.memLp)
    have h3 : MemLp (fun x ↦ P.a x • (periodicWeakGrad η x - periodicWeakGrad m x) +
        (η x • periodicWeakGrad v x - m x • periodicWeakGrad u x) +
        (η x - m x) • P.b x) 2 (torusMeasure d) := by
      have q1 := memLp_periodicContDiff_smul ha0 (hη_W12.memLp_grad.sub hm2.memLp_grad)
      have mk_sg : ∀ {f w : Euc d → ℝ}, MemPeriodicW1p ∞ f → MemPeriodicW2p ∞ w →
          MemLp (fun x ↦ f x • periodicWeakGrad w x) 2 (torusMeasure d) := by
        intro f w hf' hw'
        have hf2 : MemPeriodicW1p 2 f := hf'.mono_exponent le_top
        refine MemLp.of_bound (hf2.memLp.aestronglyMeasurable.smul
          (memPeriodicW2p_mono_exponent (p₂ := 2) le_top hw').memLp_grad.aestronglyMeasurable)
          ((eLpNorm f ∞ (torusMeasure d)).toReal *
            (eLpNorm (periodicWeakGrad w) ∞ (torusMeasure d)).toReal) ?_
        filter_upwards [ae_norm_le_eLpNorm_top hf'.memLp,
          ae_norm_le_eLpNorm_top hw'.memLp_grad] with x hx1 hx2
        rw [norm_smul]
        exact mul_le_mul hx1 hx2 (norm_nonneg _) ENNReal.toReal_nonneg
      have q3 := memLp_smul_periodicContDiff (hη_W12.memLp.sub hm2.memLp) hb0
      exact (q1.add ((mk_sg hη_W1 hv_W2).sub (mk_sg hstrong.1 hu_W2))).add q3
    have i3 := integrable_inner_L2 (hv2.memLp_grad.sub hu_tW12.memLp_grad) h3
    exact i1.add (i2.add i3)
  let errFn : Euc d → ℝ := fun x ↦
    ((η x - m_t x) * (u x - v x + P.a x * (periodicWeakLaplacian v x -
          periodicWeakLaplacian u x) +
        ⟪∇ P.a x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
        (‖periodicWeakGrad v x‖ ^ 2 / 2 - ‖periodicWeakGrad u x‖ ^ 2 / 2) +
        (P.F x (η x) - P.F x (m x))) +
      ((v x - u_t x) * (η x - m x) +
        ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
          P.a x • (periodicWeakGrad η x - periodicWeakGrad m x) +
          (η x • periodicWeakGrad v x - m x • periodicWeakGrad u x) +
          (η x - m x) • P.b x⟫_ℝ)) - ε * L_integrand x
  have herr_bd : ∀ᵐ x ∂torusMeasure d, |errFn x| ≤
      |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) +
        ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2) +
        C_diff * ε ^ 2 := by
    filter_upwards [hm_Icc, hη_Icc, hDu_ae, hDη_ae, hDv_ae, hΔv_ae] with
        x hmx hηx hDux hDηx hDvx hΔvx
    have hm_hi : m x ∈ Icc (c₀ / 2) M_hi :=
      ⟨(half_le_self hc₀.le).trans hmx.1, hmx.2.trans (le_add_of_nonneg_right hc₀_half.le)⟩
    have hm_abs : |m x| ≤ max |c₀| |Mm| := abs_le.mpr
      ⟨by linarith [hmx.1, neg_abs_le c₀, le_max_left |c₀| |Mm|],
       by linarith [hmx.2, le_abs_self Mm, le_max_right |c₀| |Mm|]⟩
    have htay : |P.F x (η x) - P.F x (m x) - (ε * ηbar x) * P.derivM x (m x)| ≤
        M₂ * M_ηbar ^ 2 * ε ^ 2 := by
      have ht := hTaylor x (m x) hm_hi (η x) hηx
      have hηm : η x - m x = ε * ηbar x := by dsimp only [η]; ring
      rw [hηm] at ht
      refine ht.trans ?_
      have hη_abs : |ηbar x| ≤ M_ηbar := Real.norm_eq_abs _ ▸ hM_ηbar x
      have hη_sq : ηbar x ^ 2 ≤ M_ηbar ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hη_abs 2
      have hb : (ε * ηbar x) ^ 2 ≤ M_ηbar ^ 2 * ε ^ 2 := by
        rw [mul_pow, mul_comm (ε ^ 2)]
        exact mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _)
      calc M₂ * (ε * ηbar x) ^ 2 ≤ M₂ * (M_ηbar ^ 2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hb hM₂
        _ = M₂ * M_ηbar ^ 2 * ε ^ 2 := by ring
    have hflip : |P.F x (η x) - P.F x (m x)| ≤ M₁' * |ε| * M_ηbar := by
      have hl := hF_lip x (m x) hm_hi (η x) hηx
      have hηm : η x - m x = ε * ηbar x := by dsimp only [η]; ring
      rw [hηm, abs_mul] at hl
      refine hl.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hM_ηbar x) (abs_nonneg _)) hM₁'
    have hnorm_sq : ‖periodicWeakGrad v x‖ ^ 2 / 2 - ‖periodicWeakGrad u x‖ ^ 2 / 2 =
        ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2) := by
      rw [hDvx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      ring
    have herr_eq : errFn x =
        (m x - m_t x) * (P.F x (η x) - P.F x (m x) - (ε * ηbar x) * P.derivM x (m x) -
          ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
        ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
          ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
          (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
          (P.F x (η x) - P.F x (m x))) +
        ε ^ 2 * (vbar x * ηbar x) +
        ε ^ 2 * ⟪∇ vbar x, P.a x • ∇ ηbar x + m x • ∇ vbar x + ηbar x • periodicWeakGrad u x +
          ηbar x • P.b x⟫_ℝ +
        ε ^ 2 * ⟪periodicWeakGrad u x - periodicWeakGrad u_t x, ηbar x • ∇ vbar x⟫_ℝ +
        ε ^ 3 * ⟪∇ vbar x, ηbar x • ∇ vbar x⟫_ℝ := by
      dsimp only [errFn, L_integrand, η, v]
      have hDdiff : (periodicWeakGrad u x + ε • ∇ vbar x) - periodicWeakGrad u_t x =
          (periodicWeakGrad u x - periodicWeakGrad u_t x) + ε • ∇ vbar x := by abel
      have hη_smul : (m x + ε * ηbar x) • (periodicWeakGrad u x + ε • ∇ vbar x) -
            m x • periodicWeakGrad u x =
          ε • (m x • ∇ vbar x + ηbar x • periodicWeakGrad u x) +
            (ε ^ 2) • (ηbar x • ∇ vbar x) := by module
      rw [hnorm_sq, hDηx, hDvx, hΔvx, hDdiff, hη_smul]
      simp only [add_sub_cancel_left, smul_add, inner_add_left, inner_add_right,
        inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (∇ vbar x) (periodicWeakGrad u x), real_inner_comm (∇ vbar x) (P.b x)]
      ring
    have hη_n : |ηbar x| ≤ M_ηbar := Real.norm_eq_abs _ ▸ hM_ηbar x
    have hv_n : |vbar x| ≤ M_vbar := Real.norm_eq_abs _ ▸ hM_vbar x
    have hDη_n : ‖∇ ηbar x‖ ≤ M_Dη := hM_Dη x
    have hDv_n : ‖∇ vbar x‖ ≤ M_Dv := hM_Dv x
    have hΔv_n : |Δ vbar x| ≤ M_Δv := Real.norm_eq_abs _ ▸ hM_Δv x
    have ha_n : |P.a x| ≤ Ma := Real.norm_eq_abs _ ▸ hMa x
    have hDa_n : ‖∇ P.a x‖ ≤ MDa := hMDa x
    have hb_n : ‖P.b x‖ ≤ Mb := hMb x
    have b1 : |(m x - m_t x) * (P.F x (η x) - P.F x (m x) - (ε * ηbar x) * P.derivM x (m x) -
        ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2))| ≤
        |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have b1_sub : |ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)| ≤ M_Dv ^ 2 / 2 * ε ^ 2 := by
        rw [abs_mul, abs_sq, abs_div, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2) ≤ ε ^ 2 * (M_Dv ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDv_n 2)
                  (by norm_num))
                (sq_nonneg _)
          _ = M_Dv ^ 2 / 2 * ε ^ 2 := by ring
      calc |P.F x (η x) - P.F x (m x) - ε * ηbar x * P.derivM x (m x) -
              ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)|
          ≤ |P.F x (η x) - P.F x (m x) - ε * ηbar x * P.derivM x (m x)| +
              |ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)| := abs_sub _ _
        _ ≤ M₂ * M_ηbar ^ 2 * ε ^ 2 + M_Dv ^ 2 / 2 * ε ^ 2 := add_le_add htay b1_sub
        _ = (M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2 := by ring
    have b2 : |ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
        ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
        (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
        (P.F x (η x) - P.F x (m x)))| ≤
        (M₁' * M_ηbar ^ 2 + (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv) * M_ηbar +
          M_ηbar * M_Dv ^ 2 / 2) * ε ^ 2 := by
      rw [abs_mul, abs_mul]
      have hlin_b : |-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
          ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
          (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2))| ≤
          |ε| * (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv + M_Dv ^ 2 / 2) := by
        have hv1 : |-ε * vbar x| ≤ |ε| * M_vbar := by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hv_n (abs_nonneg _)
        have hv2 : |ε * P.a x * Δ vbar x| ≤ |ε| * (Ma * M_Δv) := by
          rw [mul_assoc, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul ha_n hΔv_n (abs_nonneg _) hMa0) (abs_nonneg _)
        have hv3 : |ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ| ≤ |ε| * (MDa * M_Dv) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hDa_n hDv_n (norm_nonneg _) hMDa0))
            (abs_nonneg _)
        have hv4 : |ε * ⟪P.b x, ∇ vbar x⟫_ℝ| ≤ |ε| * (Mb * M_Dv) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hb_n hDv_n (norm_nonneg _) hMb0))
            (abs_nonneg _)
        have hv5 : |ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ| ≤ |ε| * (MDu * M_Dv) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hDux hDv_n (norm_nonneg _) hMDu0))
            (abs_nonneg _)
        have hv6 : |ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)| ≤ |ε| * (M_Dv ^ 2 / 2) := by
          rw [abs_mul, abs_sq, abs_div, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            ← sq_abs ε, sq]
          calc |ε| * |ε| * (‖∇ vbar x‖ ^ 2 / 2) ≤ |ε| * 1 * (M_Dv ^ 2 / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hε1 (abs_nonneg _))
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDv_n 2)
                    (by norm_num))
                  (by positivity) (by positivity)
            _ = |ε| * (M_Dv ^ 2 / 2) := by ring
        have htri : |-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
              ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
              (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2))| ≤
            |-ε * vbar x| + |ε * P.a x * Δ vbar x| + |ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ| +
              |ε * ⟪P.b x, ∇ vbar x⟫_ℝ| + |ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ| +
              |ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)| := by
          have t1 := abs_add_le (-ε * vbar x) (ε * P.a x * Δ vbar x)
          have t2 := abs_add_le (-ε * vbar x + ε * P.a x * Δ vbar x) (ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ)
          have t3 := abs_sub (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ)
            (ε * ⟪P.b x, ∇ vbar x⟫_ℝ)
          have t4 := abs_sub (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
            ε * ⟪P.b x, ∇ vbar x⟫_ℝ)
            (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2))
          have t5 := abs_add_le (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ)
            (ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2))
          linarith
        calc |-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
              ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
              (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2))|
            ≤ |-ε * vbar x| + |ε * P.a x * Δ vbar x| + |ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ| +
              |ε * ⟪P.b x, ∇ vbar x⟫_ℝ| + |ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ| +
              |ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)| := htri
          _ ≤ |ε| * M_vbar + |ε| * (Ma * M_Δv) + |ε| * (MDa * M_Dv) + |ε| * (Mb * M_Dv) +
              |ε| * (MDu * M_Dv) + |ε| * (M_Dv ^ 2 / 2) := by
              linarith [hv1, hv2, hv3, hv4, hv5, hv6]
          _ = |ε| * (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv + M_Dv ^ 2 / 2) := by
              ring
      have htot := (abs_add_le _ _).trans (add_le_add hlin_b hflip)
      have hfac : |ε| * (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv + M_Dv ^ 2 / 2) +
          M₁' * |ε| * M_ηbar =
          |ε| * (M₁' * M_ηbar + M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv +
            M_Dv ^ 2 / 2) := by ring
      rw [hfac] at htot
      calc |ε| * |ηbar x| * _ ≤ |ε| * M_ηbar * (|ε| * (M₁' * M_ηbar + M_vbar + Ma * M_Δv +
            MDa * M_Dv + Mb * M_Dv + MDu * M_Dv + M_Dv ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hη_n (abs_nonneg _)) htot (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) hM_ηbar0)
        _ = (M₁' * M_ηbar ^ 2 +
            (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv) * M_ηbar +
            M_ηbar * M_Dv ^ 2 / 2) * (|ε| * |ε|) := by ring
        _ = (M₁' * M_ηbar ^ 2 +
            (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv) * M_ηbar +
            M_ηbar * M_Dv ^ 2 / 2) * ε ^ 2 := by rw [← sq, sq_abs]
    have b3 : |ε ^ 2 * (vbar x * ηbar x)| ≤ M_vbar * M_ηbar * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_sq, mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hv_n hη_n (abs_nonneg _) hM_vbar0) (sq_nonneg _)
    have b4 : |ε ^ 2 * ⟪∇ vbar x, P.a x • ∇ ηbar x + m x • ∇ vbar x +
        ηbar x • periodicWeakGrad u x + ηbar x • P.b x⟫_ℝ| ≤
        M_Dv * (Ma * M_Dη + max |c₀| |Mm| * M_Dv + M_ηbar * MDu + M_ηbar * Mb) * ε ^ 2 := by
      rw [abs_mul, abs_sq, mul_comm (ε ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hDv_n ?_ (norm_nonneg _) hM_Dv0)
      have hn : ‖P.a x • ∇ ηbar x + m x • ∇ vbar x + ηbar x • periodicWeakGrad u x +
          ηbar x • P.b x‖ ≤
          Ma * M_Dη + max |c₀| |Mm| * M_Dv + M_ηbar * MDu + M_ηbar * Mb := by
        have p1 : ‖P.a x • ∇ ηbar x‖ ≤ Ma * M_Dη := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ha_n hDη_n (norm_nonneg _) hMa0
        have p2 : ‖m x • ∇ vbar x‖ ≤ max |c₀| |Mm| * M_Dv := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hm_abs hDv_n (norm_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
        have p3 : ‖ηbar x • periodicWeakGrad u x‖ ≤ M_ηbar * MDu := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hη_n hDux (norm_nonneg _) hM_ηbar0
        have p4 : ‖ηbar x • P.b x‖ ≤ M_ηbar * Mb := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hη_n hb_n (norm_nonneg _) hM_ηbar0
        linarith [norm_add_le (P.a x • ∇ ηbar x + m x • ∇ vbar x + ηbar x • periodicWeakGrad u x)
          (ηbar x • P.b x), norm_add_le (P.a x • ∇ ηbar x + m x • ∇ vbar x)
          (ηbar x • periodicWeakGrad u x), norm_add_le (P.a x • ∇ ηbar x) (m x • ∇ vbar x)]
      exact hn
    have b5 : |ε ^ 2 * ⟪periodicWeakGrad u x - periodicWeakGrad u_t x, ηbar x • ∇ vbar x⟫_ℝ| ≤
        ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2) := by
      rw [abs_mul, abs_sq]
      calc ε ^ 2 * |⟪periodicWeakGrad u x - periodicWeakGrad u_t x, ηbar x • ∇ vbar x⟫_ℝ|
          ≤ ε ^ 2 * (‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * (M_ηbar * M_Dv)) := by
            refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (sq_nonneg _)
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hη_n hDv_n (norm_nonneg _) hM_ηbar0
        _ = _ := by ring
    have b6 : |ε ^ 3 * ⟪∇ vbar x, ηbar x • ∇ vbar x⟫_ℝ| ≤ (M_Dv * M_Dv * M_ηbar) * ε ^ 2 := by
      rw [abs_mul, abs_pow, show (|ε| : ℝ) ^ 3 = |ε| * |ε| ^ 2 by ring, sq_abs]
      calc |ε| * ε ^ 2 * |⟪∇ vbar x, ηbar x • ∇ vbar x⟫_ℝ|
          ≤ 1 * ε ^ 2 * (M_Dv * (M_ηbar * M_Dv)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)) ?_ (abs_nonneg _)
              (mul_nonneg zero_le_one (sq_nonneg _))
            refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hDv_n ?_ (norm_nonneg _) hM_Dv0)
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hη_n hDv_n (norm_nonneg _) hM_ηbar0
        _ = _ := by ring
    have hsum_abs : |errFn x| ≤ |((m x - m_t x) * (P.F x (η x) - P.F x (m x) -
          (ε * ηbar x) * P.derivM x (m x) - ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)))| +
        |ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
          ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
          (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
          (P.F x (η x) - P.F x (m x)))| +
        |ε ^ 2 * (vbar x * ηbar x)| +
        |ε ^ 2 * ⟪∇ vbar x, P.a x • ∇ ηbar x + m x • ∇ vbar x +
          ηbar x • periodicWeakGrad u x + ηbar x • P.b x⟫_ℝ| +
        |ε ^ 2 * ⟪periodicWeakGrad u x - periodicWeakGrad u_t x, ηbar x • ∇ vbar x⟫_ℝ| +
        |ε ^ 3 * ⟪∇ vbar x, ηbar x • ∇ vbar x⟫_ℝ| := by
      rw [herr_eq]
      linarith [abs_add_le ((m x - m_t x) * (P.F x (η x) - P.F x (m x) -
          (ε * ηbar x) * P.derivM x (m x) - ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
          ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
            ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
            (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
            (P.F x (η x) - P.F x (m x))) +
          ε ^ 2 * (vbar x * ηbar x) +
          ε ^ 2 * ⟪∇ vbar x, P.a x • ∇ ηbar x + m x • ∇ vbar x +
            ηbar x • periodicWeakGrad u x + ηbar x • P.b x⟫_ℝ +
          ε ^ 2 * ⟪periodicWeakGrad u x - periodicWeakGrad u_t x, ηbar x • ∇ vbar x⟫_ℝ)
          (ε ^ 3 * ⟪∇ vbar x, ηbar x • ∇ vbar x⟫_ℝ),
        abs_add_le ((m x - m_t x) * (P.F x (η x) - P.F x (m x) -
          (ε * ηbar x) * P.derivM x (m x) - ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
          ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
            ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
            (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
            (P.F x (η x) - P.F x (m x))) +
          ε ^ 2 * (vbar x * ηbar x) +
          ε ^ 2 * ⟪∇ vbar x, P.a x • ∇ ηbar x + m x • ∇ vbar x +
            ηbar x • periodicWeakGrad u x + ηbar x • P.b x⟫_ℝ)
          (ε ^ 2 * ⟪periodicWeakGrad u x - periodicWeakGrad u_t x, ηbar x • ∇ vbar x⟫_ℝ),
        abs_add_le ((m x - m_t x) * (P.F x (η x) - P.F x (m x) -
          (ε * ηbar x) * P.derivM x (m x) - ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
          ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
            ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
            (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
            (P.F x (η x) - P.F x (m x))) +
          ε ^ 2 * (vbar x * ηbar x))
          (ε ^ 2 * ⟪∇ vbar x, P.a x • ∇ ηbar x + m x • ∇ vbar x +
            ηbar x • periodicWeakGrad u x + ηbar x • P.b x⟫_ℝ),
        abs_add_le ((m x - m_t x) * (P.F x (η x) - P.F x (m x) -
          (ε * ηbar x) * P.derivM x (m x) - ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
          ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
            ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
            (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
            (P.F x (η x) - P.F x (m x))))
          (ε ^ 2 * (vbar x * ηbar x)),
        abs_add_le ((m x - m_t x) * (P.F x (η x) - P.F x (m x) -
          (ε * ηbar x) * P.derivM x (m x) - ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)))
          (ε * ηbar x * (-ε * vbar x + ε * P.a x * Δ vbar x + ε * ⟪∇ P.a x, ∇ vbar x⟫_ℝ -
            ε * ⟪P.b x, ∇ vbar x⟫_ℝ -
            (ε * ⟪periodicWeakGrad u x, ∇ vbar x⟫_ℝ + ε ^ 2 * (‖∇ vbar x‖ ^ 2 / 2)) +
            (P.F x (η x) - P.F x (m x))))]
    calc |errFn x|
        ≤ _ := hsum_abs
      _ ≤ |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) +
            (M₁' * M_ηbar ^ 2 +
              (M_vbar + Ma * M_Δv + MDa * M_Dv + Mb * M_Dv + MDu * M_Dv) * M_ηbar +
              M_ηbar * M_Dv ^ 2 / 2) * ε ^ 2 +
            M_vbar * M_ηbar * ε ^ 2 +
            M_Dv * (Ma * M_Dη + max |c₀| |Mm| * M_Dv + M_ηbar * MDu + M_ηbar * Mb) * ε ^ 2 +
            ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2) +
            (M_Dv * M_Dv * M_ηbar) * ε ^ 2 :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6
      _ = |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) +
            ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2) +
            C_diff * ε ^ 2 := by
          dsimp only [C_diff]
          ring
  have hi_err : Integrable errFn (torusMeasure d) := hi_I.sub (hi_L.const_mul ε)
  have hi_dom : Integrable (fun x ↦
      |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) +
        ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2) +
        C_diff * ε ^ 2) (torusMeasure d) :=
    ((hm_diff_int.abs.mul_const _).add (hDu_diff_int.norm.mul_const _)).add
      (integrable_const _)
  have hint_bd : |∫ x in unitCube d, errFn x| ≤ K * ε ^ 2 := by
    rw [← torusMeasure_eq]
    calc |∫ x, errFn x ∂torusMeasure d|
        ≤ ∫ x, |errFn x| ∂torusMeasure d := abs_integral_le_integral_abs
      _ ≤ ∫ x, (|m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) +
            ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2) +
            C_diff * ε ^ 2) ∂torusMeasure d :=
          integral_mono_ae hi_err.abs hi_dom herr_bd
      _ = K * ε ^ 2 := by
          have hi_m : Integrable
              (fun x ↦ |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2))
              (torusMeasure d) := hm_diff_int.abs.mul_const _
          have hi_du : Integrable (fun x ↦
              ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2))
              (torusMeasure d) := hDu_diff_int.norm.mul_const _
          have hi_mdu : Integrable (fun x ↦
              |m x - m_t x| * ((M₂ * M_ηbar ^ 2 + M_Dv ^ 2 / 2) * ε ^ 2) +
              ‖periodicWeakGrad u x - periodicWeakGrad u_t x‖ * ((M_ηbar * M_Dv) * ε ^ 2))
              (torusMeasure d) := hi_m.add hi_du
          rw [integral_add hi_mdu (integrable_const _), integral_add hi_m hi_du,
            integral_mul_const, integral_mul_const, torusMeasure_eq, integral_const_unitCube]
          dsimp only [K, K_m, K_Du]; ring
  have herr_int : (∫ x in unitCube d, errFn x) = (∫ x in unitCube d,
      ((η x - m_t x) * (u x - v x + P.a x * (periodicWeakLaplacian v x -
            periodicWeakLaplacian u x) +
          ⟪∇ P.a x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
          ⟪P.b x, periodicWeakGrad v x - periodicWeakGrad u x⟫_ℝ -
          (‖periodicWeakGrad v x‖ ^ 2 / 2 - ‖periodicWeakGrad u x‖ ^ 2 / 2) +
          (P.F x (η x) - P.F x (m x))) +
        ((v x - u_t x) * (η x - m x) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • (periodicWeakGrad η x - periodicWeakGrad m x) +
            (η x • periodicWeakGrad v x - m x • periodicWeakGrad u x) +
            (η x - m x) • P.b x⟫_ℝ))) - ε * L := by
    rw [integral_sub_unitCube hi_I (hi_L.const_mul ε), integral_const_mul_unitCube]
  dsimp only [L, L_integrand] at herr_int
  linarith [(abs_le.mp hint_bd).2, herr_int, hdiff]

end LinearizedIdentity

end Papers.arxiv_2604_00681

