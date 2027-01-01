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

public import Papers.arxiv_2604_00681.EvolutionaryStep1

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evolutionary Linearized Identity (`Section 4`, Step 2 / `\eqref{eq:linT}`)

This module develops Step 2 of Theorem 1.10 (`\label{Th:uniq-time}`) for Problem 2
(`\label{Tproblem}`) in:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `evolLinForm`: first-variation evolutionary linearized form (`\eqref{eq:linT}` LHS) at a strong
  solution `(m, u)` and weak solution `(m_t, u_t)`.
* `memLp_evolDerivs_at_strongSol` and `integrable_evolLinForm_integrand`: `L^{r'}`/`L^{γ'}`
  derivative bounds under `EvolAssump212` and integrability of `evolLinForm`.
* `evolutionary_linearized_identity`: vanishing of `evolLinForm` along all `C^2` spatially
  periodic `(η̄, v̄)` satisfying `η̄(·, 0) = 0` and `v̄(·, T) = 0`, via directional FTC on
  `[0, 1]`, Fubini on `[0, 1] × (𝕋^d × (0, T))`, and `EvolAssump210`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

section EvolutionaryStep2

/-- First-variation evolutionary linearized functional (`\eqref{eq:linT}` LHS) at a strong
solution `(m, u)` and weak solution `(m_t, u_t)` tested against `C^2` spatially periodic
`(η̄, v̄)`. -/
@[expose] def evolLinForm {d : ℕ} (P : EvolutionaryProblem d)
    (m u m_t u_t ηbar vbar : Euc d × ℝ → ℝ) : ℝ :=
  ∫ q in cylinderSet d P.T,
    ((m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q -
        ⟪P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad vbar q⟫_ℝ -
        P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q) * ηbar q) +
     (u q - u_t q) * cylTimeDeriv ηbar q +
     ⟪cylWeakGrad P.T u q - cylWeakGrad P.T u_t q,
       cylGrad (fun p ↦ P.a p.1 * ηbar p) q +
         ηbar q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q) +
         m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad vbar q) +
         (m q * ηbar q) • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ)

private lemma ae_cyl_snd_mem_Ioo {d : ℕ} {T : ℝ} :
    ∀ᵐ q : Euc d × ℝ ∂cylinderMeasure d T, q.2 ∈ Set.Ioo 0 T := by
  have hnull : (volume.restrict (Set.Ioo (0 : ℝ) T)) (Set.Ioo (0 : ℝ) T)ᶜ = 0 :=
    ae_iff.mp (ae_restrict_mem measurableSet_Ioo)
  have hset : {q : Euc d × ℝ | q.2 ∉ Set.Ioo 0 T} = Set.univ ×ˢ (Set.Ioo 0 T)ᶜ := by
    ext q; simp
  rw [ae_iff, hset]
  change ((torusMeasure d).prod (volume.restrict (Set.Ioo 0 T))) (Set.univ ×ˢ (Set.Ioo 0 T)ᶜ) = 0
  rw [Measure.prod_prod, hnull, mul_zero]

private lemma eLpNorm_toReal_add_le_cyl {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (eLpNorm (fun x ↦ f x + g x) p μ).toReal ≤
      (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  have hadd := eLpNorm_add_le (μ := μ) (f := f) (g := g) hp
  rw [← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩) hadd

private lemma evolW1pNorm_const_mul {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (c : ℝ)
    {f : Euc d × ℝ → ℝ} (hf : MemCylinderW1p T p f) :
    evolW1pNorm d T p (fun q ↦ c * f q) = |c| * evolW1pNorm d T p f := by
  have h0 : eLpNorm (fun q ↦ c * f q) p (cylinderMeasure d T) =
      ENNReal.ofReal |c| * eLpNorm f p (cylinderMeasure d T) := by
    change eLpNorm (c • f) p (cylinderMeasure d T) = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have hg : eLpNorm (cylWeakGrad T (fun q ↦ c * f q)) p (cylinderMeasure d T) =
      ENNReal.ofReal |c| * eLpNorm (cylWeakGrad T f) p (cylinderMeasure d T) := by
    rw [eLpNorm_congr_ae (cylWeakGrad_smul_ae_eq hT c hf.memCylinderSpaceW1p)]
    change eLpNorm (c • cylWeakGrad T f) p (cylinderMeasure d T) = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have ht : eLpNorm (cylWeakTimeDeriv T (fun q ↦ c * f q)) p (cylinderMeasure d T) =
      ENNReal.ofReal |c| * eLpNorm (cylWeakTimeDeriv T f) p (cylinderMeasure d T) := by
    rw [eLpNorm_congr_ae (cylWeakTimeDeriv_smul_ae_eq hT c hf)]
    change eLpNorm (c • cylWeakTimeDeriv T f) p (cylinderMeasure d T) = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  dsimp only [evolW1pNorm, evolSpaceW1pNorm]
  rw [h0, hg, ht, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]
  ring

private lemma memLp_of_eLpNorm_le_ofReal_cyl {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Euc d × ℝ → E} {p : ℝ≥0∞} {C : ℝ}
    (_hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hbd : eLpNorm f p (cylinderMeasure d T) ≤ ENNReal.ofReal C) :
    MemLp f p (cylinderMeasure d T) :=
  memLp_iff.mpr (hbd.trans_lt ENNReal.ofReal_lt_top)

private lemma eLpNorm_toReal_le_of_mul_bound_cyl {d : ℕ} {T : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {M : ℝ}
    (hM : 0 ≤ M) {f : Euc d × ℝ → E} {g : Euc d × ℝ → F}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hpt : ∀ᵐ q ∂cylinderMeasure d T, ‖f q‖ ≤ M * ‖g q‖)
    (hbd : eLpNorm g p (cylinderMeasure d T) < (∞ : ℝ≥0∞)) :
    MemLp f p (cylinderMeasure d T) ∧
      (eLpNorm f p (cylinderMeasure d T)).toReal ≤
        M * (eLpNorm g p (cylinderMeasure d T)).toReal := by
  let μ := cylinderMeasure d T
  have h1 : eLpNorm f p μ ≤ ENNReal.ofReal M * eLpNorm g p μ := by
    calc eLpNorm f p μ ≤ eLpNorm (fun q ↦ M • g q) p μ := by
          refine eLpNorm_mono_ae hf ?_
          filter_upwards [hpt] with q hq
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
          exact hq
      _ = ENNReal.ofReal M * eLpNorm g p μ := by
          change eLpNorm (M • g) p μ = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  have hfin : ENNReal.ofReal M * eLpNorm g p μ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbd
  have hm : MemLp f p μ := memLp_iff.mpr (h1.trans_lt hfin)
  refine ⟨hm, ?_⟩
  have hto := ENNReal.toReal_mono hfin.ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
  exact hto

private lemma memLp_bounded_smul_cyl {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} {c : Euc d × ℝ → ℝ}
    {f : Euc d × ℝ → E} {M : ℝ} (hM : 0 ≤ M) (hc : Continuous c)
    (hbd : ∀ x : Euc d, ∀ t ∈ Set.Icc 0 T, ‖c (x, t)‖ ≤ M)
    (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun q ↦ c q • f q) p (cylinderMeasure d T) ∧
      (eLpNorm (fun q ↦ c q • f q) p (cylinderMeasure d T)).toReal ≤
        M * (eLpNorm f p (cylinderMeasure d T)).toReal := by
  refine eLpNorm_toReal_le_of_mul_bound_cyl hM
    (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_ hf.eLpNorm_lt_top
  filter_upwards [ae_cyl_snd_mem_Ioo] with q hq
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hbd q.1 q.2 ⟨hq.1.le, hq.2.le⟩) (norm_nonneg _)

private lemma memLp_bounded_clm_apply_cyl {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {A : Euc d × ℝ → (Euc d →L[ℝ] Euc d)} {v : Euc d × ℝ → Euc d} {M : ℝ} (hM : 0 ≤ M)
    (hv : Continuous v) (hbd : ∀ x : Euc d, ∀ t ∈ Set.Icc 0 T, ‖v (x, t)‖ ≤ M)
    (hA : MemLp A p (cylinderMeasure d T)) :
    MemLp (fun q ↦ A q (v q)) p (cylinderMeasure d T) ∧
      (eLpNorm (fun q ↦ A q (v q)) p (cylinderMeasure d T)).toReal ≤
        M * (eLpNorm A p (cylinderMeasure d T)).toReal := by
  have hasm : AEStronglyMeasurable (fun q ↦ A q (v q)) (cylinderMeasure d T) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  refine eLpNorm_toReal_le_of_mul_bound_cyl hM hasm ?_ hA.eLpNorm_lt_top
  filter_upwards [ae_cyl_snd_mem_Ioo] with q hq
  exact ((A q).le_opNorm (v q)).trans
    ((mul_le_mul_of_nonneg_left (hbd q.1 q.2 ⟨hq.1.le, hq.2.le⟩) (norm_nonneg (A q))).trans_eq
      (mul_comm _ _))

private lemma continuousOn_DH_pos_cyl {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      ⟪P.gradP z.1.1 z.1.2.1 z.1.2.2, z.2.1⟫_ℝ + P.derivM z.1.1 z.1.2.1 z.1.2.2 * z.2.2)
      (posPhaseDomain d ×ˢ Set.univ) := by
  have h1 : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      P.gradP z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (P.contDiffOn_gradP.continuousOn.mono (posPhaseDomain_subset P.E)).comp
      continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have h2 : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      P.derivM z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuousOn_derivM_pos P).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  exact (h1.inner (continuous_fst.comp continuous_snd).continuousOn).add
    (h2.mul (continuous_snd.comp continuous_snd).continuousOn)

private lemma continuousOn_DMG_pos_cyl {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      z.2.2 • P.gradP z.1.1 z.1.2.1 z.1.2.2 +
        z.1.2.2 • P.hessPP z.1.1 z.1.2.1 z.1.2.2 z.2.1 +
        (z.1.2.2 * z.2.2) • P.derivPM z.1.1 z.1.2.1 z.1.2.2)
      (posPhaseDomain d ×ˢ Set.univ) := by
  have hgp : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      P.gradP z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (P.contDiffOn_gradP.continuousOn.mono (posPhaseDomain_subset P.E)).comp
      continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hhess : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      P.hessPP z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuousOn_hessPP_pos P).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hdpm : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      P.derivPM z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuousOn_derivPM_pos P).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have h1 := (continuous_snd.comp continuous_snd).continuousOn.smul hgp
  have h2 := (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.smul
    (hhess.clm_apply (continuous_fst.comp continuous_snd).continuousOn)
  have h3 := ((continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.mul
    (continuous_snd.comp continuous_snd).continuousOn).smul hdpm
  exact (h1.add h2).add h3

private lemma isOpen_posPhaseProd (d : ℕ) :
    IsOpen ((posPhaseDomain d) ×ˢ (Set.univ : Set (Euc d × ℝ))) :=
  (isOpen_posPhaseDomain d).prod isOpen_univ

/-- Under `EvolAssump212`, the first and second derivatives of `H` along `(D_x u, m)` belong to
`L^{r'}` and `L^{γ'}` on `𝕋^d × (0, T)` as required by `\eqref{eq:linT}`. -/
theorem memLp_evolDerivs_at_strongSol {d : ℕ} {P : EvolutionaryProblem d} {r γ : ℝ}
    {m u : Euc d × ℝ → ℝ} (hr : 1 < r) (hγ : 1 < γ) (h12 : EvolAssump212 P r γ m u)
    (hm_Lr : MemLp m (ENNReal.ofReal r) (cylinderMeasure d P.T)) :
    MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) ∧
      MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) ∧
      MemLp (fun q ↦ P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) ∧
      MemLp (fun q ↦ m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) ∧
      MemLp (fun q ↦ m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) := by
  let μ := cylinderMeasure d P.T
  let S := P.toStationary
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
  have hr'_q1 : Real.conjExponent r ≤ statQ1 r γ :=
    (inv_le_inv₀ hq1_pos hr'1).mp (by
      rw [statQ1, inv_inv]; linarith [hcr.inv_add_inv_eq_one, inv_pos.mpr hγ0])
  have hγ'_q1 : Real.conjExponent γ ≤ statQ1 r γ :=
    (inv_le_inv₀ hq1_pos hγ'1).mp (by
      rw [statQ1, inv_inv]; linarith [hcγ.inv_add_inv_eq_one, inv_pos.mpr hr0])
  have hr'_q2 : Real.conjExponent r ≤ statQ2 r :=
    (inv_le_inv₀ hq2_pos hr'1).mp (by
      rw [statQ2, inv_inv]; linarith [hcr.inv_add_inv_eq_one, inv_pos.mpr hr0])
  let p_hess : ℝ := (1 - 2 * γ⁻¹)⁻¹
  have hp_hess_denom : 0 < 1 - 2 * γ⁻¹ := by
    have h1 := h12.1.2
    rw [div_eq_mul_inv 2 γ, one_div r] at h1
    linarith [inv_pos.mpr hr0]
  have hp_hess_pos : 0 < p_hess := inv_pos.mpr hp_hess_denom
  have htri_hess : r.HolderTriple (statQ4 r γ) p_hess :=
    holderTriple_of_inv_add hr0 hq4_pos (by dsimp [statQ4, p_hess]; rw [inv_inv, inv_inv]; ring)
  have hm_hess_Lp : MemLp (fun q ↦ m q • S.hessPP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal p_hess) μ :=
    memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) htri_hess hm_Lr h12.2.2.2.1
  have hγ'_phess : Real.conjExponent γ ≤ p_hess :=
    (inv_le_inv₀ hp_hess_pos hγ'1).mp (by
      dsimp [p_hess]; rw [inv_inv]; linarith [hcγ.inv_add_inv_eq_one, inv_pos.mpr hγ0])
  have htri_dpm : r.HolderTriple (statQ3 r γ) (statQ1 r γ) :=
    holderTriple_of_inv_add hr0 hq3_pos (by dsimp [statQ3, statQ1]; rw [inv_inv, inv_inv]; ring)
  have hm_dpm_Lp : MemLp (fun q ↦ m q • S.derivPM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (statQ1 r γ)) μ :=
    memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) htri_dpm hm_Lr h12.2.2.2.2
  refine ⟨h12.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hr'_q1),
    h12.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hγ'_q1),
    h12.2.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hr'_q2),
    hm_hess_Lp.mono_exponent (ENNReal.ofReal_le_ofReal hγ'_phess),
    hm_dpm_Lp.mono_exponent (ENNReal.ofReal_le_ofReal hγ'_q1)⟩

private lemma cyl_fubini_intervalIntegral_facts {d : ℕ} {T : ℝ} {G : ℝ × (Euc d × ℝ) → ℝ}
    {C : ℝ} (hG_asm : AEStronglyMeasurable G
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (cylinderMeasure d T)))
    (hslice : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun q ↦ G (t, q)) (cylinderMeasure d T))
    (hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∫ q, ‖G (t, q)‖ ∂cylinderMeasure d T ≤ C) :
    (∫ q in cylinderSet d T, (∫ t in (0 : ℝ)..1, G (t, q)) =
        ∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d T, G (t, q)) ∧
      Integrable (fun q ↦ ∫ t in (0 : ℝ)..1, G (t, q)) (cylinderMeasure d T) ∧
      |∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d T, G (t, q)| ≤ C := by
  have hG_int : Integrable (Function.uncurry fun t q ↦ G (t, q))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (cylinderMeasure d T)) := by
    rw [Set.uIoc_of_le zero_le_one]
    change Integrable G ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (cylinderMeasure d T))
    rw [integrable_prod_iff hG_asm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hslice t ht
    · refine (integrable_const C).mono' hG_asm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hbd t ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [setIntegral_cylinderSet_eq_cylinder]
    exact (MeasureTheory.intervalIntegral_integral_swap hG_int).symm
  · simpa [intervalIntegral.integral_of_le zero_le_one] using
      (show Integrable (Function.uncurry fun q t ↦ G (t, q))
        ((cylinderMeasure d T).prod (volume.restrict (Set.Ioc 0 1))) from by
        rw [Set.uIoc_of_le zero_le_one] at hG_int; exact hG_int.swap).integral_prod_left
  · rw [intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun t ↦ ∫ q in cylinderSet d T, G (t, q))
        (volume.restrict (Set.Ioc 0 1)) := by
      simp only [setIntegral_cylinderSet_eq_cylinder]
      rw [Set.uIoc_of_le zero_le_one] at hG_int
      exact hG_int.integral_prod_left
    refine (integral_mono_ae hi.norm (integrable_const C) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [setIntegral_cylinderSet_eq_cylinder]
      exact (norm_integral_le_integral_norm _).trans (hbd t ht)
    · simp [Measure.real, Real.volume_Ioc]

private lemma ae_Ioc_prod_of_ae_cyl {d : ℕ} {T : ℝ} {P : Euc d × ℝ → Prop}
    (hP : ∀ᵐ q ∂cylinderMeasure d T, P q) :
    ∀ᵐ p : ℝ × (Euc d × ℝ) ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (cylinderMeasure d T)),
      p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ P p.2 := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let μ₂ : Measure (Euc d × ℝ) := cylinderMeasure d T
  have hnull₁ : μ₁ (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp (ae_restrict_mem measurableSet_Ioc)
  obtain ⟨N, hN_sub, _, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hB0 : (μ₁.prod μ₂) (((Set.Ioc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ N)) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hnull₁, zero_mul]
    · rw [Measure.prod_prod, hN0, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hB0
  by_contra hpB
  simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true,
    true_and, not_or, not_not] at hpB
  exact hp ⟨hpB.1, by_contra fun hPq ↦ hpB.2 (hN_sub hPq)⟩

private lemma prod_aemeasurable_line_cyl {d : ℕ} {T : ℝ} {m : Euc d × ℝ → ℝ}
    {Du : Euc d × ℝ → Euc d} {ηbar vbar : Euc d × ℝ → ℝ}
    (hm : AEMeasurable m (cylinderMeasure d T)) (hDu : AEMeasurable Du (cylinderMeasure d T))
    (hη : Continuous ηbar) (hDv : Continuous (cylGrad vbar)) (ε : ℝ) :
    AEMeasurable (fun p : ℝ × (Euc d × ℝ) ↦
      ((p.2.1, Du p.2 + (p.1 * ε) • cylGrad vbar p.2, m p.2 + (p.1 * ε) * ηbar p.2),
        (cylGrad vbar p.2, ηbar p.2)))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (cylinderMeasure d T)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let μ₂ : Measure (Euc d × ℝ) := cylinderMeasure d T
  let m0 := hm.mk m
  let Du0 := hDu.mk Du
  obtain ⟨N₁, hN₁_sub, _, hN₁0⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  obtain ⟨N₂, hN₂_sub, _, hN₂0⟩ := exists_measurable_superset_of_null (ae_iff.mp hDu.ae_eq_mk)
  let g0 : ℝ × (Euc d × ℝ) → (Euc d × Euc d × ℝ) × Euc d × ℝ := fun p ↦
    ((p.2.1, Du0 p.2 + (p.1 * ε) • cylGrad vbar p.2, m0 p.2 + (p.1 * ε) * ηbar p.2),
      (cylGrad vbar p.2, ηbar p.2))
  have hg0_meas : Measurable g0 :=
    ((measurable_fst.comp measurable_snd).prodMk
      (((hDu.measurable_mk.comp measurable_snd).add ((measurable_fst.mul measurable_const).smul
        (hDv.measurable.comp measurable_snd))).prodMk
        ((hm.measurable_mk.comp measurable_snd).add ((measurable_fst.mul measurable_const).mul
          (hη.measurable.comp measurable_snd))))).prodMk
      ((hDv.measurable.comp measurable_snd).prodMk (hη.measurable.comp measurable_snd))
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

private lemma aemeasurable_cyl_line {d : ℕ} {T : ℝ} {m : Euc d × ℝ → ℝ}
    {Du : Euc d × ℝ → Euc d} {ηbar vbar : Euc d × ℝ → ℝ}
    (hm : AEMeasurable m (cylinderMeasure d T)) (hDu : AEMeasurable Du (cylinderMeasure d T))
    (hη : Continuous ηbar) (hDv : Continuous (cylGrad vbar)) (s : ℝ) :
    AEMeasurable (fun q : Euc d × ℝ ↦
      ((q.1, Du q + s • cylGrad vbar q, m q + s * ηbar q), (cylGrad vbar q, ηbar q)))
      (cylinderMeasure d T) :=
  (measurable_fst.aemeasurable.prodMk
    ((hDu.add (AEMeasurable.const_smul hDv.measurable.aemeasurable s)).prodMk
      (hm.add (AEMeasurable.const_mul hη.measurable.aemeasurable s)))).prodMk
    (hDv.measurable.aemeasurable.prodMk hη.measurable.aemeasurable)

private lemma aestronglyMeasurable_prod_snd_cyl {d : ℕ} {T : ℝ} {E : Type*} [TopologicalSpace E]
    {f : Euc d × ℝ → E}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun p : ℝ × (Euc d × ℝ) ↦ f p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (cylinderMeasure d T)) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let μ₂ : Measure (Euc d × ℝ) := cylinderMeasure d T
  let f0 := hf.mk f
  obtain ⟨N, hN_sub, _, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  have hf0 : StronglyMeasurable (fun p : ℝ × (Euc d × ℝ) ↦ f0 p.2) :=
    hf.stronglyMeasurable_mk.comp_measurable measurable_snd
  refine hf0.aestronglyMeasurable.congr ?_
  have hB0 : (μ₁.prod μ₂) (Set.univ ×ˢ N) = 0 := by rw [Measure.prod_prod, hN0, mul_zero]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hB0
  by_contra hpN
  simp only [Set.mem_prod, Set.mem_univ, true_and] at hpN
  exact hp (by_contra fun hne ↦ hpN (hN_sub fun heq ↦ hne heq.symm))

private lemma evol_line_slice_bounds {d : ℕ} {P : EvolutionaryProblem d} {r γ : ℝ}
    {m u m_t u_t ηbar vbar : Euc d × ℝ → ℝ} (hr : 1 < r) (hγ : 1 < γ)
    (hm_Lr : MemLp m (ENNReal.ofReal r) (cylinderMeasure d P.T))
    (hm_t_Lr : MemLp m_t (ENNReal.ofReal r) (cylinderMeasure d P.T))
    (hu_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u)
    (hu_t_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u_t)
    (hgp0 : MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T))
    (hgp0_γ : MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))
    (hdm0 : MemLp (fun q ↦ P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T))
    (hhess0 : MemLp (fun q ↦ m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))
    (hdpm0 : MemLp (fun q ↦ m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))
    (hηbar : IsCylinderContDiff P.T 2 ηbar) (hvbar : IsCylinderContDiff P.T 2 vbar)
    {Mη Mv M_m M_Du δ_err ε : ℝ} (hMη : 0 ≤ Mη) (hMv : 0 ≤ Mv)
    (hη_bd : ∀ x : Euc d, ∀ t ∈ Set.Icc 0 P.T, ‖ηbar (x, t)‖ ≤ Mη)
    (hDv_bd : ∀ x : Euc d, ∀ t ∈ Set.Icc 0 P.T, ‖cylGrad vbar (x, t)‖ ≤ Mv)
    (hM_m : (eLpNorm (fun q ↦ m q + ε * ηbar q - m_t q) (ENNReal.ofReal r)
      (cylinderMeasure d P.T)).toReal ≤ M_m)
    (hM_Du : (eLpNorm (fun q ↦ cylWeakGrad P.T u q + ε • cylGrad vbar q - cylWeakGrad P.T u_t q)
      (ENNReal.ofReal γ) (cylinderMeasure d P.T)).toReal ≤ M_Du)
    (hδ_err : 0 < δ_err)
    (hm_pos : ∀ s : ℝ, |s| ≤ |ε| → ∀ᵐ q ∂cylinderMeasure d P.T, 0 < m q + s * ηbar q)
    (h10_bd : ∀ s : ℝ, |s| ≤ |ε| →
      eLpNorm (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q + s • cylGrad vbar q)
            (m q + s * ηbar q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q + s • cylGrad vbar q)
            (m q + s * ηbar q) -
          P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun q ↦ P.toStationary.derivM q.1 (cylWeakGrad P.T u q + s • cylGrad vbar q)
            (m q + s * ηbar q) -
          P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun q ↦ (m q + s * ηbar q) •
            P.toStationary.hessPP q.1 (cylWeakGrad P.T u q + s • cylGrad vbar q)
              (m q + s * ηbar q) -
          m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) ≤ ENNReal.ofReal δ_err ∧
      eLpNorm (fun q ↦ (m q + s * ηbar q) •
            P.toStationary.derivPM q.1 (cylWeakGrad P.T u q + s • cylGrad vbar q)
              (m q + s * ηbar q) -
          m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
        (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T) ≤ ENNReal.ofReal δ_err) :
    let Du := cylWeakGrad P.T u
    let Du_t := cylWeakGrad P.T u_t
    let DH : ℝ → Euc d × ℝ → ℝ := fun s q ↦
      ⟪P.toStationary.gradP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q), cylGrad vbar q⟫_ℝ +
        P.toStationary.derivM q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) * ηbar q
    let DMG : ℝ → Euc d × ℝ → Euc d := fun s q ↦
      ηbar q • P.toStationary.gradP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) +
        (m q + s * ηbar q) •
          P.toStationary.hessPP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q)
            (cylGrad vbar q) +
        ((m q + s * ηbar q) * ηbar q) •
          P.toStationary.derivPM q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q)
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (Integrable (fun q ↦ (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q))
          (cylinderMeasure d P.T) ∧
        ∫ q, ‖(m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)‖ ∂cylinderMeasure d P.T ≤
          M_m * ((Mv + Mη) * δ_err)) ∧
      (Integrable (fun q ↦ ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ)
          (cylinderMeasure d P.T) ∧
        ∫ q, ‖⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ‖
            ∂cylinderMeasure d P.T ≤ M_Du * ((Mη + Mv + Mη) * δ_err)) := by
  intro Du Du_t DH DMG t ht
  let μ := cylinderMeasure d P.T
  let S := P.toStationary
  let r' := Real.conjExponent r
  let γ' := Real.conjExponent γ
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hr'1 : 1 ≤ ENNReal.ofReal r' := ENNReal.one_le_ofReal.mpr (one_lt_conjExponent hr).le
  have hγ'1 : 1 ≤ ENNReal.ofReal γ' := ENNReal.one_le_ofReal.mpr (one_lt_conjExponent hγ).le
  have hηc : Continuous ηbar := (hηbar.of_le bot_le).1.continuous
  have hDv_cd : IsCylinderContDiff P.T 1 (cylGrad vbar) :=
    (show IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) vbar from hvbar).grad
  have hDvc : Continuous (cylGrad vbar) := (hDv_cd.of_le bot_le).1.continuous
  have hst : |t * ε| ≤ |ε| := by
    rw [abs_mul, abs_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (abs_nonneg ε) ht.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := h10_bd (t * ε) hst
  have hg_am := aemeasurable_cyl_line hm_Lr.aestronglyMeasurable.aemeasurable
    (hu_W1γ.memLp_grad P.hT).aestronglyMeasurable.aemeasurable hηc hDvc (t * ε)
  have hg_mem : ∀ᵐ q ∂μ,
      ((q.1, Du q + (t * ε) • cylGrad vbar q, m q + (t * ε) * ηbar q),
        (cylGrad vbar q, ηbar q)) ∈ (posPhaseDomain d ×ˢ Set.univ) :=
    (hm_pos (t * ε) hst).mono fun _ hq ↦ ⟨⟨trivial, trivial, hq⟩, trivial⟩
  have hgp_con : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      S.gradP z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (S.contDiffOn_gradP.continuousOn.mono
      (posPhaseDomain_subset P.E)).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hdm_con : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      S.derivM z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuousOn_derivM_pos S).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hhess_pos_on : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      S.hessPP z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuousOn_hessPP_pos S).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hhess_con : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      z.1.2.2 • S.hessPP z.1.1 z.1.2.1 z.1.2.2 z.2.1) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.smul
      (hhess_pos_on.clm_apply (continuous_fst.comp continuous_snd).continuousOn)
  have hdpm_con : ContinuousOn (fun z : (Euc d × Euc d × ℝ) × Euc d × ℝ ↦
      z.1.2.2 • S.derivPM z.1.1 z.1.2.1 z.1.2.2) (posPhaseDomain d ×ˢ Set.univ) :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.smul
      ((continuousOn_derivPM_pos S).comp continuous_fst.continuousOn (fun _ hz ↦ hz.1))
  have hgp_asm : AEStronglyMeasurable (fun q ↦ S.gradP q.1
      (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q)) μ :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseProd d) hgp_con hg_am hg_mem
  have hdm_asm : AEStronglyMeasurable (fun q ↦ S.derivM q.1
      (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q)) μ :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseProd d) hdm_con hg_am hg_mem
  have hhess_asm : AEStronglyMeasurable (fun q ↦ (m q + (t * ε) * ηbar q) •
      S.hessPP q.1 (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q)
        (cylGrad vbar q)) μ :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseProd d) hhess_con hg_am hg_mem
  have hdpm_asm : AEStronglyMeasurable (fun q ↦ (m q + (t * ε) * ηbar q) •
      S.derivPM q.1 (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q)) μ :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseProd d) hdpm_con hg_am hg_mem
  have hgp_d_r' := memLp_of_eLpNorm_le_ofReal_cyl (hgp_asm.sub hgp0.aestronglyMeasurable) b1
  have hgp_d_γ' := memLp_of_eLpNorm_le_ofReal_cyl (hgp_asm.sub hgp0_γ.aestronglyMeasurable) b2
  have hdm_d_r' := memLp_of_eLpNorm_le_ofReal_cyl (hdm_asm.sub hdm0.aestronglyMeasurable) b3
  have hm_hess0_v : MemLp (fun q ↦ (m q • S.hessPP q.1 (Du q) (m q))
      (cylGrad vbar q)) (ENNReal.ofReal γ') μ :=
    (memLp_bounded_clm_apply_cyl hMv hDvc hDv_bd hhess0).1
  have h_DH1 : MemLp (fun q ↦ ⟪S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q)
        (m q + (t * ε) * ηbar q) - S.gradP q.1 (Du q) (m q), cylGrad vbar q⟫_ℝ)
      (ENNReal.ofReal r') μ ∧
      (eLpNorm (fun q ↦ ⟪S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q)
        (m q + (t * ε) * ηbar q) - S.gradP q.1 (Du q) (m q), cylGrad vbar q⟫_ℝ)
        (ENNReal.ofReal r') μ).toReal ≤ Mv * δ_err := by
    have h1 := eLpNorm_toReal_le_of_mul_bound_cyl hMv
      (continuous_inner.comp_aestronglyMeasurable
        (hgp_d_r'.aestronglyMeasurable.prodMk hDvc.aestronglyMeasurable))
      (ae_cyl_snd_mem_Ioo.mono fun q hq ↦ by
        rw [Real.norm_eq_abs]
        let gp := S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
          S.gradP q.1 (Du q) (m q)
        exact (abs_real_inner_le_norm gp (cylGrad vbar q)).trans
          ((mul_le_mul_of_nonneg_left (hDv_bd q.1 q.2 ⟨hq.1.le, hq.2.le⟩)
            (norm_nonneg gp)).trans_eq (mul_comm ‖gp‖ _)))
      hgp_d_r'.eLpNorm_lt_top
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b1
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left htr hMv)⟩
  have h_DH2 : MemLp (fun q ↦ (S.derivM q.1 (Du q + (t * ε) • cylGrad vbar q)
        (m q + (t * ε) * ηbar q) - S.derivM q.1 (Du q) (m q)) * ηbar q)
      (ENNReal.ofReal r') μ ∧
      (eLpNorm (fun q ↦ (S.derivM q.1 (Du q + (t * ε) • cylGrad vbar q)
        (m q + (t * ε) * ηbar q) - S.derivM q.1 (Du q) (m q)) * ηbar q)
        (ENNReal.ofReal r') μ).toReal ≤ Mη * δ_err := by
    have h1 := memLp_bounded_smul_cyl hMη hηc hη_bd hdm_d_r'
    have heq : (fun q ↦ (S.derivM q.1 (Du q + (t * ε) • cylGrad vbar q)
          (m q + (t * ε) * ηbar q) - S.derivM q.1 (Du q) (m q)) * ηbar q) =
        fun q ↦ ηbar q • (S.derivM q.1 (Du q + (t * ε) • cylGrad vbar q)
          (m q + (t * ε) * ηbar q) - S.derivM q.1 (Du q) (m q)) := funext fun _ ↦ mul_comm _ _
    rw [heq]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b3
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left htr hMη)⟩
  have hDH_eq : (fun q ↦ DH (t * ε) q - DH 0 q) = fun q ↦
      ⟪S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        S.gradP q.1 (Du q) (m q), cylGrad vbar q⟫_ℝ +
      (S.derivM q.1 (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        S.derivM q.1 (Du q) (m q)) * ηbar q := by
    funext q; dsimp [DH]
    rw [zero_smul, add_zero, zero_mul, add_zero, inner_sub_left, sub_mul]; ring
  have hDH_Lp : MemLp (fun q ↦ DH (t * ε) q - DH 0 q) (ENNReal.ofReal r') μ := by
    rw [hDH_eq]; exact h_DH1.1.add h_DH2.1
  have hDH_norm : (eLpNorm (fun q ↦ DH (t * ε) q - DH 0 q) (ENNReal.ofReal r') μ).toReal ≤
      (Mv + Mη) * δ_err := by
    rw [hDH_eq]
    calc (eLpNorm _ (ENNReal.ofReal r') μ).toReal
        ≤ (eLpNorm _ (ENNReal.ofReal r') μ).toReal + (eLpNorm _ (ENNReal.ofReal r') μ).toReal :=
          eLpNorm_toReal_add_le_cyl hr'1 h_DH1.1 h_DH2.1
      _ ≤ Mv * δ_err + Mη * δ_err := add_le_add h_DH1.2 h_DH2.2
      _ = (Mv + Mη) * δ_err := by ring
  have h_G1 : MemLp (fun q ↦ ηbar q • (S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q)
        (m q + (t * ε) * ηbar q) - S.gradP q.1 (Du q) (m q))) (ENNReal.ofReal γ') μ ∧
      (eLpNorm (fun q ↦ ηbar q • (S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q)
        (m q + (t * ε) * ηbar q) - S.gradP q.1 (Du q) (m q)))
        (ENNReal.ofReal γ') μ).toReal ≤ Mη * δ_err := by
    have h1 := memLp_bounded_smul_cyl hMη hηc hη_bd hgp_d_γ'
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b2
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left htr hMη)⟩
  have h_G2 : MemLp (fun q ↦ ((m q + (t * ε) * ηbar q) • S.hessPP q.1
        (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.hessPP q.1 (Du q) (m q)) (cylGrad vbar q)) (ENNReal.ofReal γ') μ ∧
      (eLpNorm (fun q ↦ ((m q + (t * ε) * ηbar q) • S.hessPP q.1
        (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.hessPP q.1 (Du q) (m q)) (cylGrad vbar q))
        (ENNReal.ofReal γ') μ).toReal ≤ Mv * δ_err := by
    have hasm2 : AEStronglyMeasurable (fun q ↦ ((m q + (t * ε) * ηbar q) • S.hessPP q.1
          (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.hessPP q.1 (Du q) (m q)) (cylGrad vbar q)) μ := by
      refine (hhess_asm.sub hm_hess0_v.aestronglyMeasurable).congr (ae_of_all _ fun q ↦ ?_)
      simp only [Pi.sub_apply, sub_apply, smul_apply]
    have h1 := eLpNorm_toReal_le_of_mul_bound_cyl hMv hasm2
      (ae_cyl_snd_mem_Ioo.mono fun q hq ↦ ((_ : Euc d →L[ℝ] Euc d).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hDv_bd q.1 q.2 ⟨hq.1.le, hq.2.le⟩) (norm_nonneg _)).trans_eq
          (mul_comm _ _)))
      (b4.trans_lt ENNReal.ofReal_lt_top)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b4
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left htr hMv)⟩
  have h_G3 : MemLp (fun q ↦ ηbar q • ((m q + (t * ε) * ηbar q) • S.derivPM q.1
        (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.derivPM q.1 (Du q) (m q))) (ENNReal.ofReal γ') μ ∧
      (eLpNorm (fun q ↦ ηbar q • ((m q + (t * ε) * ηbar q) • S.derivPM q.1
        (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.derivPM q.1 (Du q) (m q))) (ENNReal.ofReal γ') μ).toReal ≤ Mη * δ_err := by
    have hasm3 : AEStronglyMeasurable (fun q ↦ ηbar q • ((m q + (t * ε) * ηbar q) • S.derivPM q.1
          (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.derivPM q.1 (Du q) (m q))) μ :=
      hηc.aestronglyMeasurable.smul (hdpm_asm.sub hdpm0.aestronglyMeasurable)
    have h1 := eLpNorm_toReal_le_of_mul_bound_cyl hMη hasm3
      (ae_cyl_snd_mem_Ioo.mono fun q hq ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hη_bd q.1 q.2 ⟨hq.1.le, hq.2.le⟩) (norm_nonneg _))
      (b5.trans_lt ENNReal.ofReal_lt_top)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top b5
    rw [ENNReal.toReal_ofReal hδ_err.le] at htr
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left htr hMη)⟩
  have hDMG_eq : (fun q ↦ DMG (t * ε) q - DMG 0 q) = fun q ↦
      (ηbar q • (S.gradP q.1 (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
          S.gradP q.1 (Du q) (m q)) +
        ((m q + (t * ε) * ηbar q) • S.hessPP q.1 (Du q + (t * ε) • cylGrad vbar q)
            (m q + (t * ε) * ηbar q) -
          m q • S.hessPP q.1 (Du q) (m q)) (cylGrad vbar q)) +
      ηbar q • ((m q + (t * ε) * ηbar q) • S.derivPM q.1
          (Du q + (t * ε) • cylGrad vbar q) (m q + (t * ε) * ηbar q) -
        m q • S.derivPM q.1 (Du q) (m q)) := by
    funext q; dsimp [DMG]
    rw [zero_smul, add_zero, zero_mul, add_zero]
    simp only [smul_sub, sub_apply, smul_apply, mul_smul]
    rw [smul_comm (ηbar q) (m q + (t * ε) * ηbar q), smul_comm (ηbar q) (m q)]
    abel
  have hDMG_Lp : MemLp (fun q ↦ DMG (t * ε) q - DMG 0 q) (ENNReal.ofReal γ') μ := by
    rw [hDMG_eq]; exact (h_G1.1.add h_G2.1).add h_G3.1
  have hDMG_norm : (eLpNorm (fun q ↦ DMG (t * ε) q - DMG 0 q) (ENNReal.ofReal γ') μ).toReal ≤
      (Mη + Mv + Mη) * δ_err := by
    rw [hDMG_eq]
    calc (eLpNorm _ (ENNReal.ofReal γ') μ).toReal
        ≤ (eLpNorm _ (ENNReal.ofReal γ') μ).toReal + (eLpNorm _ (ENNReal.ofReal γ') μ).toReal :=
          eLpNorm_toReal_add_le_cyl hγ'1 (h_G1.1.add h_G2.1) h_G3.1
      _ ≤ ((eLpNorm _ (ENNReal.ofReal γ') μ).toReal +
            (eLpNorm _ (ENNReal.ofReal γ') μ).toReal) +
            (eLpNorm _ (ENNReal.ofReal γ') μ).toReal := by
          gcongr; exact eLpNorm_toReal_add_le_cyl hγ'1 h_G1.1 h_G2.1
      _ ≤ (Mη * δ_err + Mv * δ_err) + Mη * δ_err := add_le_add (add_le_add h_G1.2 h_G2.2) h_G3.2
      _ = (Mη + Mv + Mη) * δ_err := by ring
  have hmε_Lp : MemLp (fun q ↦ m q + ε * ηbar q - m_t q) (ENNReal.ofReal r) μ :=
    (hm_Lr.add (((hηbar.of_le bot_le).memLp (ENNReal.ofReal r)).const_mul ε)).sub hm_t_Lr
  have hDuε_Lp : MemLp (fun q ↦ Du q + ε • cylGrad vbar q - Du_t q) (ENNReal.ofReal γ) μ :=
    ((hu_W1γ.memLp_grad P.hT).add
      (((hDv_cd.of_le bot_le).memLp (ENNReal.ofReal γ)).const_smul ε)).sub
      (hu_t_W1γ.memLp_grad P.hT)
  refine ⟨⟨integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hmε_Lp hDH_Lp, ?_⟩,
    ⟨integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hcγ hDuε_Lp hDMG_Lp, ?_⟩⟩
  · calc ∫ q, ‖(m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)‖ ∂μ
        ≤ (eLpNorm (fun q ↦ m q + ε * ηbar q - m_t q) (ENNReal.ofReal r) μ).toReal *
          (eLpNorm (fun q ↦ DH (t * ε) q - DH 0 q) (ENNReal.ofReal r') μ).toReal :=
          integral_norm_mul_le_of_holder hcr hmε_Lp hDH_Lp
      _ ≤ M_m * ((Mv + Mη) * δ_err) :=
          mul_le_mul hM_m hDH_norm ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hM_m)
  · calc ∫ q, ‖⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ‖ ∂μ
        ≤ (eLpNorm (fun q ↦ Du q + ε • cylGrad vbar q - Du_t q)
              (ENNReal.ofReal γ) μ).toReal *
            (eLpNorm (fun q ↦ DMG (t * ε) q - DMG 0 q) (ENNReal.ofReal γ') μ).toReal :=
          integral_norm_inner_le_of_holder hcγ hDuε_Lp hDMG_Lp
      _ ≤ M_Du * ((Mη + Mv + Mη) * δ_err) :=
          mul_le_mul hM_Du hDMG_norm ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hM_Du)

/-- Integrability of the `evolLinForm` integrand on `𝕋^d × (0, T)`. -/
theorem integrable_evolLinForm_integrand {d : ℕ} {P : EvolutionaryProblem d}
    {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) {m u m_t u_t ηbar vbar : Euc d × ℝ → ℝ}
    (hm_Lr : MemLp m (ENNReal.ofReal r) (cylinderMeasure d P.T))
    (hm_t_Lr : MemLp m_t (ENNReal.ofReal r) (cylinderMeasure d P.T))
    (hu_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u)
    (hu_t_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u_t)
    (hgp0_r' : MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T))
    (hgp0_γ' : MemLp (fun q ↦ P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))
    (hdm0_r' : MemLp (fun q ↦ P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent r)) (cylinderMeasure d P.T))
    (hhess0_γ' : MemLp (fun q ↦ m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))
    (hdpm0_γ' : MemLp (fun q ↦ m q • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) (cylinderMeasure d P.T))
    (hηbar : IsCylinderContDiff P.T 2 ηbar) (hvbar : IsCylinderContDiff P.T 2 vbar) :
    Integrable (fun q ↦
      (m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q -
          ⟪P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad vbar q⟫_ℝ -
          P.toStationary.derivM q.1 (cylWeakGrad P.T u q) (m q) * ηbar q) +
       (u q - u_t q) * cylTimeDeriv ηbar q +
       ⟪cylWeakGrad P.T u q - cylWeakGrad P.T u_t q,
         cylGrad (fun p ↦ P.a p.1 * ηbar p) q +
           ηbar q • P.toStationary.gradP q.1 (cylWeakGrad P.T u q) (m q) +
           m q • P.toStationary.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad vbar q) +
           (m q * ηbar q) • P.toStationary.derivPM q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ)
      (cylinderMeasure d P.T) := by
  let μ := cylinderMeasure d P.T
  let S := P.toStationary
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hγ1 : 1 ≤ ENNReal.ofReal γ := ENNReal.one_le_ofReal.mpr hγ.le
  have hηc : Continuous ηbar := (hηbar.of_le bot_le).1.continuous
  have hDv_cd : IsCylinderContDiff P.T 1 (cylGrad vbar) :=
    (show IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) vbar from hvbar).grad
  have hDvc : Continuous (cylGrad vbar) := (hDv_cd.of_le bot_le).1.continuous
  obtain ⟨Mη, hMη_nn, hη_bd⟩ := (hηbar.of_le bot_le).bounded_on_Icc
  obtain ⟨Mv, hMv_nn, hDv_bd⟩ := (hDv_cd.of_le bot_le).bounded_on_Icc
  have hvt_cd : IsCylinderContDiff P.T 0 (cylTimeDeriv vbar) :=
    (show IsCylinderContDiff P.T ((0 + 1 : ℕ) : WithTop ℕ∞) vbar from
      hvbar.of_le (by simp)).timeDeriv
  have hlap_cd : IsCylinderContDiff P.T 0 (cylLaplacian vbar) :=
    (show IsCylinderContDiff P.T ((0 + 2 : ℕ) : WithTop ℕ∞) vbar from hvbar).laplacian
  have hηt_cd : IsCylinderContDiff P.T 0 (cylTimeDeriv ηbar) :=
    (show IsCylinderContDiff P.T ((0 + 1 : ℕ) : WithTop ℕ∞) ηbar from
      hηbar.of_le (by simp)).timeDeriv
  have ha0 : IsCylinderContDiff P.T 0 (fun p : Euc d × ℝ ↦ P.a p.1) :=
    ⟨(P.ha.1.of_le bot_le).comp contDiff_fst, fun x t k ↦ P.ha.2 x k⟩
  have h_gp_v : MemLp (fun q ↦ ⟪S.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad vbar q⟫_ℝ)
      (ENNReal.ofReal (Real.conjExponent r)) μ :=
    (eLpNorm_toReal_le_of_mul_bound_cyl hMv_nn
      (continuous_inner.comp_aestronglyMeasurable
        (hgp0_r'.aestronglyMeasurable.prodMk hDvc.aestronglyMeasurable))
      (ae_cyl_snd_mem_Ioo.mono fun q hq ↦ by
        rw [Real.norm_eq_abs]
        let gp := S.gradP q.1 (cylWeakGrad P.T u q) (m q)
        exact (abs_real_inner_le_norm gp (cylGrad vbar q)).trans
          ((mul_le_mul_of_nonneg_left (hDv_bd q.1 q.2 ⟨hq.1.le, hq.2.le⟩)
            (norm_nonneg gp)).trans_eq (mul_comm ‖gp‖ _)))
      hgp0_r'.eLpNorm_lt_top).1
  have h_dm_η : MemLp (fun q ↦ S.derivM q.1 (cylWeakGrad P.T u q) (m q) * ηbar q)
      (ENNReal.ofReal (Real.conjExponent r)) μ :=
    (memLp_bounded_smul_cyl hMη_nn hηc hη_bd hdm0_r').1.ae_eq
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hA1 : MemLp (fun q ↦ cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q -
      ⟪S.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad vbar q⟫_ℝ -
      S.derivM q.1 (cylWeakGrad P.T u q) (m q) * ηbar q)
      (ENNReal.ofReal (Real.conjExponent r)) μ :=
    (((hvt_cd.add (ha0.mul hlap_cd)).memLp _).sub h_gp_v).sub h_dm_η
  have haη2 : IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) (fun p ↦ P.a p.1 * ηbar p) :=
    ⟨(P.ha.1.comp contDiff_fst).mul hηbar.1, fun x t k ↦ by simp [P.ha.2 x k, hηbar.2 x t k]⟩
  have h_ηgp : MemLp (fun q ↦ ηbar q • S.gradP q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) μ :=
    (memLp_bounded_smul_cyl hMη_nn hηc hη_bd hgp0_γ').1
  have h_mhess : MemLp (fun q ↦ m q • S.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad vbar q))
      (ENNReal.ofReal (Real.conjExponent γ)) μ :=
    (memLp_bounded_clm_apply_cyl hMv_nn hDvc hDv_bd hhess0_γ').1
  have h_mdpm : MemLp (fun q ↦ (m q * ηbar q) • S.derivPM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) μ :=
    (memLp_bounded_smul_cyl hMη_nn hηc hη_bd hdpm0_γ').1.ae_eq
      (ae_of_all _ fun _ ↦ by rw [smul_smul, mul_comm])
  have hA3 : MemLp (fun q ↦ cylGrad (fun p ↦ P.a p.1 * ηbar p) q +
      ηbar q • S.gradP q.1 (cylWeakGrad P.T u q) (m q) +
      m q • S.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad vbar q) +
      (m q * ηbar q) • S.derivPM q.1 (cylWeakGrad P.T u q) (m q))
      (ENNReal.ofReal (Real.conjExponent γ)) μ :=
    ((((haη2.grad.of_le bot_le).memLp _).add h_ηgp).add h_mhess).add h_mdpm
  have hT1 : Integrable (fun q ↦ (m q - m_t q) * (cylTimeDeriv vbar q +
      P.a q.1 * cylLaplacian vbar q -
      ⟪S.gradP q.1 (cylWeakGrad P.T u q) (m q), cylGrad vbar q⟫_ℝ -
      S.derivM q.1 (cylWeakGrad P.T u q) (m q) * ηbar q)) μ :=
    integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr (hm_Lr.sub hm_t_Lr) hA1
  have hT2 : Integrable (fun q ↦ (u q - u_t q) * cylTimeDeriv ηbar q) μ :=
    (integrable_smul_cylinderContDiff ((hu_W1γ.memLp.sub hu_t_W1γ.memLp).integrable hγ1)
      hηt_cd).congr (ae_of_all _ fun _ ↦ by
        simp only [Pi.sub_apply, smul_eq_mul]; exact mul_comm _ _)
  have hT3 : Integrable (fun q ↦ ⟪cylWeakGrad P.T u q - cylWeakGrad P.T u_t q,
      cylGrad (fun p ↦ P.a p.1 * ηbar p) q + ηbar q • S.gradP q.1 (cylWeakGrad P.T u q) (m q) +
      m q • S.hessPP q.1 (cylWeakGrad P.T u q) (m q) (cylGrad vbar q) +
      (m q * ηbar q) • S.derivPM q.1 (cylWeakGrad P.T u q) (m q)⟫_ℝ) μ :=
    integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hcγ
      ((hu_W1γ.memLp_grad P.hT).sub (hu_t_W1γ.memLp_grad P.hT)) hA3
  exact ((hT1.add hT2).add hT3).congr (ae_of_all _ fun _ ↦ rfl)

private lemma evolLine_H_ftc {d : ℕ} (P : EvolutionaryProblem d)
    (x : Euc d) (Du0 Dv0 : Euc d) (m0 η0 ε : ℝ)
    (hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m0 + (t * ε) * η0) :
    P.H x (Du0 + ε • Dv0) (m0 + ε * η0) - P.H x Du0 m0 =
      ε * ∫ t in (0 : ℝ)..1,
        (⟪P.toStationary.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
          P.toStationary.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0) ∧
      IntervalIntegrable (fun t ↦
        ⟪P.toStationary.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
          P.toStationary.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0) volume 0 1 := by
  let S := P.toStationary
  let γ_line : ℝ → Euc d × Euc d × ℝ := fun t ↦ (x, Du0 + (t * ε) • Dv0, m0 + (t * ε) * η0)
  let F : ℝ → ℝ := fun t ↦ S.H x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0)
  let g : ℝ → ℝ := fun t ↦
    ⟪S.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0), Dv0⟫_ℝ +
      S.derivM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) * η0
  have hγ_cont : Continuous γ_line :=
    continuous_const.prodMk
      ((continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).prodMk
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)))
  have hcon_pair : ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      ⟪S.gradP z.1 z.2.1 z.2.2, Dv0⟫_ℝ + S.derivM z.1 z.2.1 z.2.2 * η0) (posPhaseDomain d) :=
    ((S.contDiffOn_gradP.continuousOn.mono
        (posPhaseDomain_subset P.E)).inner continuousOn_const).add
      ((continuousOn_derivM_pos S).mul continuousOn_const)
  have hg_int : IntervalIntegrable g volume 0 1 :=
    ((hcon_pair.comp hγ_cont.continuousOn fun t ht ↦ ⟨trivial, trivial, hm_x t ht⟩).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_H_along_line S x Du0 Dv0 m0 η0 hm_x t
      (by simpa [Set.uIcc_of_le zero_le_one] using ht)) (hg_int.const_mul ε)
  have hF1 : F 1 = P.H x (Du0 + ε • Dv0) (m0 + ε * η0) := by
    dsimp [F, S, EvolutionaryProblem.toStationary]; simp
  have hF0 : F 0 = P.H x Du0 m0 := by
    dsimp [F, S, EvolutionaryProblem.toStationary]; simp
  rw [intervalIntegral.integral_const_mul] at hftc
  exact ⟨by linarith, hg_int⟩

private lemma evolLine_MG_ftc {d : ℕ} (P : EvolutionaryProblem d)
    (x : Euc d) (Du0 Dv0 : Euc d) (m0 η0 ε : ℝ)
    (hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m0 + (t * ε) * η0) :
    (m0 + ε * η0) • P.toStationary.gradP x (Du0 + ε • Dv0) (m0 + ε * η0) -
        m0 • P.toStationary.gradP x Du0 m0 =
      ε • ∫ t in (0 : ℝ)..1,
        (η0 • P.toStationary.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) +
          (m0 + (t * ε) * η0) •
            P.toStationary.hessPP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) Dv0 +
          ((m0 + (t * ε) * η0) * η0) •
            P.toStationary.derivPM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0)) ∧
      IntervalIntegrable (fun t ↦
        η0 • P.toStationary.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) +
          (m0 + (t * ε) * η0) •
            P.toStationary.hessPP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) Dv0 +
          ((m0 + (t * ε) * η0) * η0) •
            P.toStationary.derivPM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0))
        volume 0 1 := by
  let S := P.toStationary
  let γ_line : ℝ → Euc d × Euc d × ℝ := fun t ↦ (x, Du0 + (t * ε) • Dv0, m0 + (t * ε) * η0)
  let g : ℝ → Euc d := fun t ↦
    η0 • S.gradP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) +
      (m0 + (t * ε) * η0) • S.hessPP x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0) Dv0 +
      ((m0 + (t * ε) * η0) * η0) • S.derivPM x (Du0 + (t * ε) • Dv0) (m0 + (t * ε) * η0)
  have hγ_cont : Continuous γ_line :=
    continuous_const.prodMk
      ((continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).prodMk
        (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)))
  have hcon_DMG : ContinuousOn (fun z : Euc d × Euc d × ℝ ↦
      η0 • S.gradP z.1 z.2.1 z.2.2 + z.2.2 • S.hessPP z.1 z.2.1 z.2.2 Dv0 +
        (z.2.2 * η0) • S.derivPM z.1 z.2.1 z.2.2) (posPhaseDomain d) :=
    (((continuousOn_const (c := η0)).smul
        (S.contDiffOn_gradP.continuousOn.mono (posPhaseDomain_subset P.E))).add
      ((continuous_snd.comp continuous_snd).continuousOn.smul
        ((continuousOn_hessPP_pos S).clm_apply (continuousOn_const (c := Dv0))))).add
      (((continuous_snd.comp continuous_snd).continuousOn.mul
        (continuousOn_const (c := η0))).smul (continuousOn_derivPM_pos S))
  have hg_int : IntervalIntegrable g volume 0 1 :=
    ((hcon_DMG.comp hγ_cont.continuousOn fun t ht ↦ ⟨trivial, trivial, hm_x t ht⟩).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_mul_gradP_along_line S x Du0 Dv0 m0 η0 hm_x t
      (by simpa [Set.uIcc_of_le zero_le_one] using ht)) (hg_int.smul ε)
  rw [intervalIntegral.integral_smul] at hftc
  have hsub : (m0 + ε * η0) • S.gradP x (Du0 + ε • Dv0) (m0 + ε * η0) -
      m0 • S.gradP x Du0 m0 =
      ((fun s ↦ (m0 + (s * ε) * η0) • S.gradP x (Du0 + (s * ε) • Dv0) (m0 + (s * ε) * η0)) 1 -
       (fun s ↦ (m0 + (s * ε) * η0) • S.gradP x (Du0 + (s * ε) • Dv0) (m0 + (s * ε) * η0)) 0) := by
    simp
  exact ⟨hsub.trans hftc.symm, hg_int⟩

private lemma algebra_evolLine_pt {d : ℕ}
    {mx mt ux utx η ηt v vt av ε H0 IH I1 a I2 : ℝ} {DuDut Dv Daη G0 IG : Euc d}
    (hI_H : (mx + ε * η - mt) * IH - (mx + ε * η - mt) * H0 = I1)
    (hI_G : ⟪DuDut + ε • Dv, IG⟫_ℝ - ⟪DuDut + ε • Dv, G0⟫_ℝ = I2) :
    (mx + ε * η - mt) * (ε * vt + a * (ε * av) - ε * IH) +
        (ux + ε * v - utx) * (ε * ηt) +
        ⟪DuDut + ε • Dv, ε • Daη + ε • IG⟫_ℝ =
      ε * (((mx - mt) * (vt + a * av - H0) + (ux - utx) * ηt +
          ⟪DuDut, Daη + G0⟫_ℝ) +
        ε * (η * (vt + a * av - H0) + v * ηt + ⟪Dv, Daη + G0⟫_ℝ) - I1 + I2) := by
  have hlin : ⟪DuDut + ε • Dv, ε • Daη + ε • IG⟫_ℝ =
      ε * ⟪DuDut + ε • Dv, Daη⟫_ℝ + ε * ⟪DuDut + ε • Dv, IG⟫_ℝ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [hlin, show ⟪DuDut + ε • Dv, IG⟫_ℝ = ⟪DuDut + ε • Dv, G0⟫_ℝ + I2 from by linarith]
  have h1 : ⟪DuDut + ε • Dv, Daη⟫_ℝ = ⟪DuDut, Daη⟫_ℝ + ε * ⟪Dv, Daη⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
  have h2 : ⟪DuDut + ε • Dv, G0⟫_ℝ = ⟪DuDut, G0⟫_ℝ + ε * ⟪Dv, G0⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
  have h3 : ⟪DuDut, Daη + G0⟫_ℝ = ⟪DuDut, Daη⟫_ℝ + ⟪DuDut, G0⟫_ℝ := inner_add_right _ _ _
  have h4 : ⟪Dv, Daη + G0⟫_ℝ = ⟪Dv, Daη⟫_ℝ + ⟪Dv, G0⟫_ℝ := inner_add_right _ _ _
  have hH_split : (mx + ε * η - mt) * (ε * IH) = ε * ((mx + ε * η - mt) * H0 + I1) := by
    calc (mx + ε * η - mt) * (ε * IH) = ε * ((mx + ε * η - mt) * IH) := by ring
      _ = ε * ((mx + ε * η - mt) * H0 + I1) := by congr 1; linarith [hI_H]
  have hL1 : (mx + ε * η - mt) * (ε * vt + a * (ε * av) - ε * IH) =
      (mx + ε * η - mt) * (ε * vt + a * (ε * av)) - (mx + ε * η - mt) * (ε * IH) := by ring
  rw [hL1, hH_split, h1, h2, h3, h4]
  ring

private lemma cylWeakLaplacian_add_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {p₁ p₂ : ℝ≥0∞}
    {u₁ u₂ : Euc d × ℝ → ℝ} (h₁ : MemCylinderSpaceW2p T p₁ u₁) (h₂ : MemCylinderSpaceW2p T p₂ u₂) :
    cylWeakLaplacian T (fun q ↦ u₁ q + u₂ q) =ᵐ[cylinderMeasure d T]
      fun q ↦ cylWeakLaplacian T u₁ q + cylWeakLaplacian T u₂ q := by
  have hadd := ((h₁.hasCylinderWeakHessian hT).add
    (h₂.hasCylinderWeakHessian hT)).cylWeakHessian_ae_eq hT
  filter_upwards [hadd] with q hq
  simp [cylWeakLaplacian, hq, Finset.sum_add_distrib]

private lemma cylLaplacian_const_mul {d : ℕ} {T : ℝ} {v : Euc d × ℝ → ℝ}
    (hv : IsCylinderContDiff T 2 v) (c : ℝ) (q : Euc d × ℝ) :
    cylLaplacian (fun p ↦ c * v p) q = c * cylLaplacian v q := by
  rcases q with ⟨x, t⟩
  rw [cylLaplacian, cylLaplacian]
  have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ v (y, t)) :=
    hv.1.comp (contDiff_id.prodMk contDiff_const)
  have hc_cd2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ c * v (y, t)) := contDiff_const.mul hcd2
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ v (y, t))) x :=
    (hcd2.fderiv_right (m := (1 : ℕ∞)) le_rfl).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ c * v (y, t))) x :=
    (hc_cd2.fderiv_right (m := (1 : ℕ∞)) le_rfl).differentiable (by simp) x
  rw [laplacian_eq_sum_partialDeriv hd2, laplacian_eq_sum_partialDeriv hd1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : partialDeriv i (fun y ↦ c * v (y, t)) =
      fun y ↦ c * partialDeriv i (fun z ↦ v (z, t)) y := by
    funext y
    change fderiv ℝ (fun z ↦ c * v (z, t)) y (EuclideanSpace.single i 1) =
      c * fderiv ℝ (fun z ↦ v (z, t)) y (EuclideanSpace.single i 1)
    rw [fderiv_const_mul (hcd2.differentiable (by simp) y)]
    rfl
  rw [hpi]
  have hcd1 : DifferentiableAt ℝ (partialDeriv i fun z ↦ v (z, t)) x := by
    change DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ v (z, t)) y
      (EuclideanSpace.single i 1)) x
    exact hd1.clm_apply (differentiableAt_const _)
  change fderiv ℝ (fun y ↦ c * partialDeriv i (fun z ↦ v (z, t)) y) x
      (EuclideanSpace.single i 1) =
    c * fderiv ℝ (partialDeriv i fun z ↦ v (z, t)) x (EuclideanSpace.single i 1)
  rw [fderiv_const_mul hcd1]
  rfl

/-- **Step 2 (`\eqref{eq:linT}`)**: along a strong solution `(m, u)` and weak solution `(m_t, u_t)`,
the evolutionary first-variation linearized form vanishes for every `C^2` spatially periodic test
pair `(η̄, v̄)` satisfying `η̄(·, 0) = 0` and `v̄(·, T) = 0`. -/
theorem evolutionary_linearized_identity {d : ℕ} {P : EvolutionaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u m_t u_t ηbar vbar : Euc d × ℝ → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : EvolAssump2_2 P m) (h4 : EvolAssump24 P r γ r₁ γ₁ m u)
    (h10 : EvolAssump210 P r γ m u) (h12 : EvolAssump212 P r γ m u)
    (hstrong : IsEvolutionaryStrongSol P r₁ γ₁ m u) (hw : IsEvolutionaryWeakSol P r γ m_t u_t)
    (hηbar : IsCylinderContDiff P.T 2 ηbar) (hηbar0 : ∀ x : Euc d, ηbar (x, 0) = 0)
    (hvbar : IsCylinderContDiff P.T 2 vbar) (hvbarT : ∀ x : Euc d, vbar (x, P.T) = 0) :
    evolLinForm P m u m_t u_t ηbar vbar = 0 := by
  let μ := cylinderMeasure d P.T
  let S := P.toStationary
  let r' := Real.conjExponent r
  let γ' := Real.conjExponent γ
  have hr : 1 < r := h1.1.1
  have hr1 : r ≤ r₁ := h1.1.2
  have hγ : 1 < γ := h1.2.1
  have hγ1 : γ ≤ γ₁ := h1.2.2
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hr1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr.le
  have hγ1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := ENNReal.one_le_ofReal.mpr hγ.le
  obtain ⟨c₀, hc₀, hm_c₀⟩ := id h2
  obtain ⟨hpar_u, _⟩ := evolutionary_strongSol_memParabolicW21p h1 h2 h4 h12 hstrong
  have hm_Lr : MemLp m (ENNReal.ofReal r) μ :=
    (hstrong.1.mono_exponent (ENNReal.ofReal_le_ofReal hr1)).memLp
  have hu_W1γ : MemCylinderSpaceW1p P.T (ENNReal.ofReal γ) u :=
    hstrong.2.1.memCylinderSpaceW1p.mono_exponent (ENNReal.ofReal_le_ofReal hγ1)
  obtain ⟨hgp0_r', hgp0_γ', hdm0_r', hhess0_γ', hdpm0_γ'⟩ :=
    memLp_evolDerivs_at_strongSol hr hγ h12 hm_Lr
  let Du := cylWeakGrad P.T u
  let Du_t := cylWeakGrad P.T u_t
  have hηc : Continuous ηbar := (hηbar.of_le bot_le).1.continuous
  have hvbar1 : IsCylinderContDiff P.T 1 vbar := hvbar.of_le (by simp)
  have hηbar1 : IsCylinderContDiff P.T 1 ηbar := hηbar.of_le (by simp)
  have hDvcd : IsCylinderContDiff P.T 0 (cylGrad vbar) :=
    (show IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) vbar from hvbar).grad.of_le bot_le
  have hDvc : Continuous (cylGrad vbar) := hDvcd.1.continuous
  have hvt_cd : IsCylinderContDiff P.T 0 (cylTimeDeriv vbar) :=
    (show IsCylinderContDiff P.T ((0 + 1 : ℕ) : WithTop ℕ∞) vbar from hvbar1).timeDeriv
  have hlap_v : IsCylinderContDiff P.T 0 (cylLaplacian vbar) :=
    (show IsCylinderContDiff P.T ((0 + 2 : ℕ) : WithTop ℕ∞) vbar from hvbar).laplacian
  have hηt_cd : IsCylinderContDiff P.T 0 (cylTimeDeriv ηbar) :=
    (show IsCylinderContDiff P.T ((0 + 1 : ℕ) : WithTop ℕ∞) ηbar from hηbar1).timeDeriv
  obtain ⟨Mη, hMη_nn, hη_bd⟩ := (hηbar.of_le bot_le).bounded_on_Icc
  obtain ⟨Mv, hMv_nn, hDv_bd⟩ := hDvcd.bounded_on_Icc
  let DH : ℝ → Euc d × ℝ → ℝ := fun s q ↦
    ⟪S.gradP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q), cylGrad vbar q⟫_ℝ +
      S.derivM q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) * ηbar q
  let DMG : ℝ → Euc d × ℝ → Euc d := fun s q ↦
    ηbar q • S.gradP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) +
      (m q + s * ηbar q) • S.hessPP q.1 (Du q + s • cylGrad vbar q)
        (m q + s * ηbar q) (cylGrad vbar q) +
      ((m q + s * ηbar q) * ηbar q) • S.derivPM q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q)
  have hDH0_Lp : MemLp (DH 0) (ENNReal.ofReal r') μ := by
    have h1 := (eLpNorm_toReal_le_of_mul_bound_cyl hMv_nn
      (continuous_inner.comp_aestronglyMeasurable
        (hgp0_r'.aestronglyMeasurable.prodMk hDvc.aestronglyMeasurable))
      (ae_cyl_snd_mem_Ioo.mono fun q hq ↦ by
        rw [Real.norm_eq_abs]
        let gp0 := S.gradP q.1 (Du q) (m q)
        exact (abs_real_inner_le_norm gp0 (cylGrad vbar q)).trans
          ((mul_le_mul_of_nonneg_left (hDv_bd q.1 q.2 ⟨hq.1.le, hq.2.le⟩)
            (norm_nonneg gp0)).trans_eq (mul_comm ‖gp0‖ _)))
      hgp0_r'.eLpNorm_lt_top).1
    have h2 := (memLp_bounded_smul_cyl hMη_nn hηc hη_bd hdm0_r').1
    have hfun : DH 0 = fun q ↦ ⟪S.gradP q.1 (Du q) (m q), cylGrad vbar q⟫_ℝ +
        ηbar q • S.derivM q.1 (Du q) (m q) := by
      funext q; dsimp [DH]; simp only [zero_smul, add_zero, zero_mul]; ring
    rw [hfun]; exact h1.add h2
  have hDMG0_Lp : MemLp (DMG 0) (ENNReal.ofReal γ') μ := by
    have h1 := (memLp_bounded_smul_cyl hMη_nn hηc hη_bd hgp0_γ').1
    have h2 := (memLp_bounded_clm_apply_cyl hMv_nn hDvc hDv_bd hhess0_γ').1
    have h3 := (memLp_bounded_smul_cyl hMη_nn hηc hη_bd hdpm0_γ').1
    have hfun : DMG 0 = fun q ↦ ηbar q • S.gradP q.1 (Du q) (m q) +
        (m q • S.hessPP q.1 (Du q) (m q)) (cylGrad vbar q) +
        ηbar q • (m q • S.derivPM q.1 (Du q) (m q)) := by
      funext q; dsimp [DMG]
      rw [zero_smul, add_zero, zero_mul, add_zero, smul_apply, mul_smul,
        smul_comm (m q) (ηbar q)]
    rw [hfun]; exact (h1.add h2).add h3
  have hη_Lr : MemLp ηbar (ENNReal.ofReal r) μ := (hηbar.of_le bot_le).memLp (ENNReal.ofReal r)
  have hDv_Lγ : MemLp (cylGrad vbar) (ENNReal.ofReal γ) μ := hDvcd.memLp (ENNReal.ofReal γ)
  have hlin_int : Integrable (fun q ↦
      (m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q - DH 0 q) +
      (u q - u_t q) * cylTimeDeriv ηbar q +
      ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) μ := by
    have h0 := integrable_evolLinForm_integrand hr hγ hm_Lr hw.1 hu_W1γ hw.2.1 hgp0_r' hgp0_γ'
      hdm0_r' hhess0_γ' hdpm0_γ' hηbar hvbar
    refine h0.congr (ae_of_all _ fun q ↦ ?_)
    dsimp [DH, DMG, Du, Du_t, S]
    simp only [zero_smul, add_zero, zero_mul, sub_sub, add_assoc]
  let Q_sq : Euc d × ℝ → ℝ := fun q ↦
    ηbar q * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q - DH 0 q) +
      vbar q * cylTimeDeriv ηbar q +
      ⟪cylGrad vbar q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ
  have hQ_sq_int : Integrable Q_sq μ := by
    have ha0 : IsCylinderContDiff P.T 0 (fun p : Euc d × ℝ ↦ P.a p.1) :=
      ⟨(P.ha.1.of_le bot_le).comp contDiff_fst, fun x t k ↦ P.ha.2 x k⟩
    have hB0 : MemLp (fun q ↦ cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q - DH 0 q)
        (ENNReal.ofReal r') μ := ((hvt_cd.add (ha0.mul hlap_v)).memLp _).sub hDH0_Lp
    have haη2 : IsCylinderContDiff P.T ((1 + 1 : ℕ) : WithTop ℕ∞) (fun p ↦ P.a p.1 * ηbar p) :=
      ⟨(P.ha.1.comp contDiff_fst).mul hηbar.1, fun x t k ↦ by simp [P.ha.2 x k, hηbar.2 x t k]⟩
    have hG0 : MemLp (fun q ↦ cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q)
        (ENNReal.ofReal γ') μ := ((haη2.grad.of_le bot_le).memLp _).add hDMG0_Lp
    exact ((integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hη_Lr hB0).add
      ((hvbar.of_le bot_le).mul hηt_cd).integrable).add
      (integrable_bilin_of_holder (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) hcγ hDv_Lγ hG0)
  let C_sq : ℝ := (∫ q in cylinderSet d P.T, ‖Q_sq q‖) + 1
  have hC_sq : 0 < C_sq := by
    have : 0 ≤ ∫ q in cylinderSet d P.T, ‖Q_sq q‖ := setIntegral_nonneg
      (MeasurableSet.prod (measurableSet_unitCube d) measurableSet_Ioo) fun _ _ ↦ norm_nonneg _
    linarith
  let M_m : ℝ := (eLpNorm (fun q ↦ m q - m_t q) (ENNReal.ofReal r) μ).toReal +
    (eLpNorm ηbar (ENNReal.ofReal r) μ).toReal + 1
  let M_Du : ℝ := (eLpNorm (fun q ↦ Du q - Du_t q) (ENNReal.ofReal γ) μ).toReal +
    (eLpNorm (cylGrad vbar) (ENNReal.ofReal γ) μ).toReal + 1
  have hM_m_pos : 0 < M_m := by positivity
  have hM_Du_pos : 0 < M_Du := by positivity
  refine eq_zero_of_abs_le_evol fun α hα ↦ ?_
  let δ_err : ℝ := α / (4 * (M_m * (Mv + Mη + 1) + M_Du * (Mη + Mv + Mη + 1) + 1))
  have hδ_err : 0 < δ_err := by positivity
  obtain ⟨epsBar, hepsBar, _, h10_1, h10_2, h10_3, h10_4, h10_5⟩ :=
    h10 ηbar vbar hηbar hηbar0 hvbar hvbarT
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
  let hηbar_W1 : MemCylinderW1p P.T (ENNReal.ofReal r₁) ηbar :=
    hηbar1.memCylinderW1p P.hT (ENNReal.ofReal r₁)
  let hvbar_W1 : MemCylinderW1p P.T (ENNReal.ofReal γ₁) vbar :=
    hvbar1.memCylinderW1p P.hT (ENNReal.ofReal γ₁)
  let C_w1 : ℝ := evolW1pNorm d P.T (ENNReal.ofReal r₁) ηbar +
    evolW1pNorm d P.T (ENNReal.ofReal γ₁) vbar + 1
  have hC_w1 : 0 < C_w1 := by
    linarith [evolW1pNorm_nonneg d P.T (ENNReal.ofReal r₁) ηbar,
      evolW1pNorm_nonneg d P.T (ENNReal.ofReal γ₁) vbar]
  let eps_star : ℝ := min 1 (min (c₀ / (2 * (Mη + 1))) (min (ε₄ / C_w1)
    (min (epsBar / 2) (min (δ_min / 2) (α / (4 * C_sq))))))
  have heps_star : 0 < eps_star := by positivity
  have hkey : ∀ ε : ℝ, |ε| = eps_star → 0 ≤ ε * evolLinForm P m u m_t u_t ηbar vbar + |ε| * α := by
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
        _ ≤ (c₀ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith))
            (by linarith)
        _ = c₀ / 2 := mul_one _
    have hm_line_pos : ∀ s : ℝ, |s| ≤ |ε| → ∀ᵐ q ∂μ, c₀ / 2 ≤ m q + s * ηbar q := by
      intro s hs
      filter_upwards [hm_c₀, ae_cyl_snd_mem_Ioo] with q hq hq_t
      have hbd_s : |s * ηbar q| ≤ c₀ / 2 := by
        calc |s * ηbar q| = |s| * ‖ηbar q‖ := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ |ε| * Mη := mul_le_mul hs (hη_bd q.1 q.2 ⟨hq_t.1.le, hq_t.2.le⟩)
              (norm_nonneg _) (abs_nonneg ε)
          _ ≤ (c₀ / (2 * (Mη + 1))) * Mη := mul_le_mul_of_nonneg_right hε_c0 hMη_nn
          _ ≤ c₀ / 2 := hbound_c0
      linarith [(abs_le.mp hbd_s).1]
    have hηε_W1 : MemCylinderW1p P.T (ENNReal.ofReal r₁) (fun q ↦ m q + ε * ηbar q) :=
      hstrong.1.add (hηbar_W1.smul ε)
    have hvε_W1 : MemCylinderW1p P.T (ENNReal.ofReal γ₁) (fun q ↦ u q + ε * vbar q) :=
      hstrong.2.1.add (hvbar_W1.smul ε)
    have hεc : IsCylinderContDiff P.T 2 (fun _ : Euc d × ℝ ↦ ε) :=
      ⟨contDiff_const, fun _ _ _ ↦ rfl⟩
    have hεv_par := (hεc.mul hvbar).memCylinderParabolicW21p P.hT (ENNReal.ofReal r')
    have hvε_W2 : MemCylinderParabolicW21p P.T (ENNReal.ofReal r') (fun q ↦ u q + ε * vbar q) :=
      ⟨hpar_u.1.add hεv_par.1, hpar_u.2.add hεv_par.2⟩
    have hηε_init : HasInitialTrace P.T (fun q ↦ m q + ε * ηbar q) P.m₀ :=
      (hstrong.2.2.2.2.2.1.add ((hηbar1.hasInitialTrace P.hT).smul ε)).congr_ae
        EventuallyEq.rfl (ae_of_all _ fun x ↦ by simp [hηbar0 x])
    have hvε_term : HasTerminalTrace P.T (fun q ↦ u q + ε * vbar q) P.uT :=
      (hstrong.2.2.2.2.2.2.1.add ((hvbar1.hasTerminalTrace P.hT).smul ε)).congr_ae
        EventuallyEq.rfl (ae_of_all _ fun x ↦ by simp [hvbarT x])
    have hnear_ε : evolW1pNorm d P.T (ENNReal.ofReal r₁) (fun q ↦ m q - (m q + ε * ηbar q)) +
        evolW1pNorm d P.T (ENNReal.ofReal γ₁) (fun q ↦ u q - (u q + ε * vbar q)) ≤ ε₄ := by
      rw [show (fun q ↦ m q - (m q + ε * ηbar q)) = fun q ↦ (-ε) * ηbar q from
          funext fun _ ↦ by ring,
        show (fun q ↦ u q - (u q + ε * vbar q)) = fun q ↦ (-ε) * vbar q from funext fun _ ↦ by ring,
        evolW1pNorm_const_mul P.hT (-ε) hηbar_W1,
        evolW1pNorm_const_mul P.hT (-ε) hvbar_W1, abs_neg]
      calc |ε| * evolW1pNorm d P.T (ENNReal.ofReal r₁) ηbar +
            |ε| * evolW1pNorm d P.T (ENNReal.ofReal γ₁) vbar
          = |ε| * (evolW1pNorm d P.T (ENNReal.ofReal r₁) ηbar +
              evolW1pNorm d P.T (ENNReal.ofReal γ₁) vbar) := by ring
        _ ≤ |ε| * C_w1 := mul_le_mul_of_nonneg_left (by dsimp [C_w1]; linarith) (abs_nonneg ε)
        _ ≤ (ε₄ / C_w1) * C_w1 := mul_le_mul_of_nonneg_right hε_w1 hC_w1.le
        _ = ε₄ := div_mul_cancel₀ _ hC_w1.ne'
    have hsub_ε := evol_subtracted_var_ineq h1 h2 h4 h12 hstrong hw hηε_W1 hvε_W1 hvε_W2
      ⟨c₀ / 2, half_pos hc₀, hm_line_pos ε le_rfl⟩ hηε_init hvε_term hnear_ε
    have hM_m_ε : (eLpNorm (fun q ↦ m q + ε * ηbar q - m_t q) (ENNReal.ofReal r) μ).toReal ≤
        M_m := by
      rw [show (fun q ↦ m q + ε * ηbar q - m_t q) = fun q ↦ (m q - m_t q) + ε * ηbar q from
        funext fun _ ↦ by ring]
      calc (eLpNorm (fun q ↦ (m q - m_t q) + ε * ηbar q) (ENNReal.ofReal r) μ).toReal
          ≤ (eLpNorm (fun q ↦ m q - m_t q) (ENNReal.ofReal r) μ).toReal +
            (eLpNorm (fun q ↦ ε * ηbar q) (ENNReal.ofReal r) μ).toReal :=
            eLpNorm_toReal_add_le_cyl hr1_le (hm_Lr.sub hw.1) (hη_Lr.const_mul ε)
        _ ≤ (eLpNorm (fun q ↦ m q - m_t q) (ENNReal.ofReal r) μ).toReal +
            1 * (eLpNorm ηbar (ENNReal.ofReal r) μ).toReal := by
            gcongr
            change (eLpNorm (ε • ηbar) (ENNReal.ofReal r) μ).toReal ≤ _
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
              ENNReal.toReal_ofReal (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right hε_le1 ENNReal.toReal_nonneg
        _ ≤ M_m := by dsimp [M_m]; linarith
    have hM_Du_ε : (eLpNorm (fun q ↦ Du q + ε • cylGrad vbar q - Du_t q) (ENNReal.ofReal γ)
        μ).toReal ≤ M_Du := by
      rw [show (fun q ↦ Du q + ε • cylGrad vbar q - Du_t q) =
          fun q ↦ (Du q - Du_t q) + ε • cylGrad vbar q from funext fun _ ↦ by abel]
      calc (eLpNorm (fun q ↦ (Du q - Du_t q) + ε • cylGrad vbar q) (ENNReal.ofReal γ) μ).toReal
          ≤ (eLpNorm (fun q ↦ Du q - Du_t q) (ENNReal.ofReal γ) μ).toReal +
            (eLpNorm (fun q ↦ ε • cylGrad vbar q) (ENNReal.ofReal γ) μ).toReal :=
            eLpNorm_toReal_add_le_cyl hγ1_le
              ((hu_W1γ.memLp_grad P.hT).sub (hw.2.1.memLp_grad P.hT)) (hDv_Lγ.const_smul ε)
        _ ≤ (eLpNorm (fun q ↦ Du q - Du_t q) (ENNReal.ofReal γ) μ).toReal +
            1 * (eLpNorm (cylGrad vbar) (ENNReal.ofReal γ) μ).toReal := by
            gcongr
            change (eLpNorm (ε • cylGrad vbar) (ENNReal.ofReal γ) μ).toReal ≤ _
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
              ENNReal.toReal_ofReal (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right hε_le1 ENNReal.toReal_nonneg
        _ ≤ M_Du := by dsimp [M_Du]; linarith
    have h10_s : ∀ s : ℝ, |s| ≤ |ε| →
        eLpNorm (fun q ↦ S.gradP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) -
            S.gradP q.1 (Du q) (m q)) (ENNReal.ofReal r') μ ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun q ↦ S.gradP q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) -
            S.gradP q.1 (Du q) (m q)) (ENNReal.ofReal γ') μ ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun q ↦ S.derivM q.1 (Du q + s • cylGrad vbar q) (m q + s * ηbar q) -
            S.derivM q.1 (Du q) (m q)) (ENNReal.ofReal r') μ ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun q ↦ (m q + s * ηbar q) • S.hessPP q.1 (Du q + s • cylGrad vbar q)
              (m q + s * ηbar q) - m q • S.hessPP q.1 (Du q) (m q))
          (ENNReal.ofReal γ') μ ≤ ENNReal.ofReal δ_err ∧
        eLpNorm (fun q ↦ (m q + s * ηbar q) • S.derivPM q.1 (Du q + s • cylGrad vbar q)
              (m q + s * ηbar q) - m q • S.derivPM q.1 (Du q) (m q))
          (ENNReal.ofReal γ') μ ≤ ENNReal.ofReal δ_err := by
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
    have hsl := evol_line_slice_bounds hr hγ hm_Lr hw.1 hu_W1γ hw.2.1 hgp0_r' hgp0_γ' hdm0_r'
      hhess0_γ' hdpm0_γ' hηbar hvbar hMη_nn hMv_nn hη_bd hDv_bd hM_m_ε hM_Du_ε hδ_err
      (fun s hs ↦ (hm_line_pos s hs).mono fun _ hq ↦ lt_of_lt_of_le (half_pos hc₀) hq) h10_s
    have hgrad_vε : cylWeakGrad P.T (fun q ↦ u q + ε * vbar q) =ᵐ[μ]
        fun q ↦ Du q + ε • cylGrad vbar q := by
      filter_upwards [cylWeakGrad_add_ae_eq P.hT hu_W1γ
          ((hvbar1.memCylinderSpaceW1p (ENNReal.ofReal γ)).smul ε),
        cylWeakGrad_smul_ae_eq P.hT ε (hvbar1.memCylinderSpaceW1p (ENNReal.ofReal γ)),
        isCylinderContDiff_cylWeakGrad_ae_eq P.hT hvbar1] with q hq4 hq2 hq3
      rw [hq4, hq2, hq3]
    have htd_vε : cylWeakTimeDeriv P.T (fun q ↦ u q + ε * vbar q) - cylWeakTimeDeriv P.T u
        =ᵐ[μ] fun q ↦ ε * cylTimeDeriv vbar q := by
      have hm1 := hvbar1.memCylinderW1p P.hT (ENNReal.ofReal r')
      filter_upwards [cylWeakTimeDeriv_add_ae_eq P.hT hpar_u.1 (hm1.smul ε),
        cylWeakTimeDeriv_smul_ae_eq P.hT ε hm1,
        isCylinderContDiff_cylWeakTimeDeriv_ae_eq P.hT hvbar1] with q hq1 hq2 hq3
      simp only [Pi.sub_apply]; rw [hq1, add_sub_cancel_left, hq2, hq3]
    have htd_ηε : cylWeakTimeDeriv P.T (fun q ↦ m q + ε * ηbar q) - cylWeakTimeDeriv P.T m
        =ᵐ[μ] fun q ↦ ε * cylTimeDeriv ηbar q := by
      have hm1 := hηbar1.memCylinderW1p P.hT (ENNReal.ofReal r₁)
      filter_upwards [cylWeakTimeDeriv_add_ae_eq P.hT hstrong.1 (hm1.smul ε),
        cylWeakTimeDeriv_smul_ae_eq P.hT ε hm1,
        isCylinderContDiff_cylWeakTimeDeriv_ae_eq P.hT hηbar1] with q hq1 hq2 hq3
      simp only [Pi.sub_apply]; rw [hq1, add_sub_cancel_left, hq2, hq3]
    have hlap_vε : cylWeakLaplacian P.T (fun q ↦ u q + ε * vbar q) - cylWeakLaplacian P.T u
        =ᵐ[μ] fun q ↦ ε * cylLaplacian vbar q := by
      filter_upwards [cylWeakLaplacian_add_ae_eq P.hT hpar_u.2 hεv_par.2,
        isCylinderContDiff_cylWeakLaplacian_ae_eq P.hT (hεc.mul hvbar)] with q hq1 hq2
      simp only [Pi.sub_apply]
      rw [hq1, add_sub_cancel_left, hq2, cylLaplacian_const_mul hvbar ε q]
    have hgrad_amε : cylWeakGrad P.T (fun q ↦ P.a q.1 * ((m q + ε * ηbar q) - m q))
        =ᵐ[μ] fun q ↦ ε • cylGrad (fun p ↦ P.a p.1 * ηbar p) q := by
      have heq_am : (fun q ↦ P.a q.1 * ((m q + ε * ηbar q) - m q)) =
          fun q ↦ ε * (P.a q.1 * ηbar q) := funext fun q ↦ by ring
      have haη : IsCylinderContDiff P.T 1 (fun p ↦ P.a p.1 * ηbar p) :=
        ⟨((P.ha.1.of_le (by simp)).comp contDiff_fst).mul hηbar1.1,
          fun x t k ↦ by simp [P.ha.2 x k, hηbar.2 x t k]⟩
      rw [heq_am]
      exact (haη.hasCylinderWeakGrad.smul ε).cylWeakGrad_ae_eq P.hT
    have hftc : ∀ᵐ q ∂μ,
        P.H q.1 (Du q + ε • cylGrad vbar q) (m q + ε * ηbar q) - P.H q.1 (Du q) (m q) =
          ε * ∫ t in (0 : ℝ)..1, DH (t * ε) q ∧
        (m q + ε * ηbar q) • S.gradP q.1 (Du q + ε • cylGrad vbar q) (m q + ε * ηbar q) -
            m q • S.gradP q.1 (Du q) (m q) =
          ε • ∫ t in (0 : ℝ)..1, DMG (t * ε) q ∧
        IntervalIntegrable (fun t ↦ DH (t * ε) q) volume 0 1 ∧
        IntervalIntegrable (fun t ↦ DMG (t * ε) q) volume 0 1 := by
      filter_upwards [hm_c₀, ae_cyl_snd_mem_Ioo] with q hq_c0 hq_t
      have hm_x : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < m q + (t * ε) * ηbar q := by
        intro t ht
        have hbd : |t * ε * ηbar q| ≤ c₀ / 2 := by
          rw [abs_mul, abs_mul, ← Real.norm_eq_abs (ηbar q), abs_of_nonneg ht.1]
          calc t * |ε| * ‖ηbar q‖ ≤ 1 * |ε| * Mη :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ε))
                (hη_bd q.1 q.2 ⟨hq_t.1.le, hq_t.2.le⟩) (norm_nonneg _) (by positivity)
            _ = |ε| * Mη := by rw [one_mul]
            _ ≤ (c₀ / (2 * (Mη + 1))) * Mη := mul_le_mul_of_nonneg_right hε_c0 hMη_nn
            _ ≤ c₀ / 2 := hbound_c0
        linarith [(abs_le.mp hbd).1]
      have hH := evolLine_H_ftc P q.1 (Du q) (cylGrad vbar q) (m q) (ηbar q) ε hm_x
      have hMG := evolLine_MG_ftc P q.1 (Du q) (cylGrad vbar q) (m q) (ηbar q) ε hm_x
      exact ⟨hH.1, hMG.1, hH.2, hMG.2⟩
    have hpt_eq : ∀ᵐ q ∂μ,
        ((m q + ε * ηbar q - m_t q) * ((cylWeakTimeDeriv P.T (fun p ↦ u p + ε * vbar p) q -
              cylWeakTimeDeriv P.T u q) +
            P.a q.1 * (cylWeakLaplacian P.T (fun p ↦ u p + ε * vbar p) q -
              cylWeakLaplacian P.T u q) -
            (P.H q.1 (cylWeakGrad P.T (fun p ↦ u p + ε * vbar p) q) (m q + ε * ηbar q) -
              P.H q.1 (Du q) (m q))) +
          ((u q + ε * vbar q) - u_t q) * (cylWeakTimeDeriv P.T (fun p ↦ m p + ε * ηbar p) q -
            cylWeakTimeDeriv P.T m q) +
          ⟪cylWeakGrad P.T (fun p ↦ u p + ε * vbar p) q - Du_t q,
            cylWeakGrad P.T (fun p ↦ P.a p.1 * ((m p + ε * ηbar p) - m p)) q +
              ((m q + ε * ηbar q) • S.gradP q.1
                  (cylWeakGrad P.T (fun p ↦ u p + ε * vbar p) q) (m q + ε * ηbar q) -
                m q • S.gradP q.1 (Du q) (m q))⟫_ℝ) =
        ε * (((m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q - DH 0 q) +
            (u q - u_t q) * cylTimeDeriv ηbar q +
            ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) +
          ε * Q_sq q -
          (∫ t in (0 : ℝ)..1, (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)) +
          (∫ t in (0 : ℝ)..1,
            ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ)) := by
      filter_upwards [hgrad_vε, htd_vε, htd_ηε, hlap_vε, hgrad_amε, hftc]
        with q hgv htv hth hlp hga ⟨hH, hMG, hDHii, hDMGii⟩
      have htv' : cylWeakTimeDeriv P.T (fun p ↦ u p + ε * vbar p) q - cylWeakTimeDeriv P.T u q =
          ε * cylTimeDeriv vbar q := by simpa only [Pi.sub_apply] using htv
      have hth' : cylWeakTimeDeriv P.T (fun p ↦ m p + ε * ηbar p) q - cylWeakTimeDeriv P.T m q =
          ε * cylTimeDeriv ηbar q := by simpa only [Pi.sub_apply] using hth
      have hlp' : cylWeakLaplacian P.T (fun p ↦ u p + ε * vbar p) q - cylWeakLaplacian P.T u q =
          ε * cylLaplacian vbar q := by simpa only [Pi.sub_apply] using hlp
      have hI_H : (m q + ε * ηbar q - m_t q) * (∫ t in (0 : ℝ)..1, DH (t * ε) q) -
          (m q + ε * ηbar q - m_t q) * DH 0 q =
          ∫ t in (0 : ℝ)..1, (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q) := by
        have hsub_eq : (∫ t in (0 : ℝ)..1, DH (t * ε) q) - DH 0 q =
            ∫ t in (0 : ℝ)..1, (DH (t * ε) q - DH 0 q) := by
          rw [intervalIntegral.integral_sub hDHii intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
        rw [← mul_sub, hsub_eq, intervalIntegral.integral_const_mul]
      have hI_G : ⟪Du q + ε • cylGrad vbar q - Du_t q, ∫ t in (0 : ℝ)..1, DMG (t * ε) q⟫_ℝ -
          ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG 0 q⟫_ℝ =
          ∫ t in (0 : ℝ)..1, ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ := by
        rw [← inner_sub_right]
        have hsub_eq : (∫ t in (0 : ℝ)..1, DMG (t * ε) q) - DMG 0 q =
            ∫ t in (0 : ℝ)..1, (DMG (t * ε) q - DMG 0 q) := by
          rw [intervalIntegral.integral_sub hDMGii intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
        rw [hsub_eq, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact (((innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ)
            (Du q + ε • cylGrad vbar q - Du_t q)).integral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (hDMGii.sub intervalIntegrable_const))).symm
      rw [hgv, htv', hth', hlp', hga, hH, hMG]
      rw [show Du q + ε • cylGrad vbar q - Du_t q = (Du q - Du_t q) + ε • cylGrad vbar q by abel]
        at hI_G ⊢
      dsimp only [Q_sq]
      exact algebra_evolLine_pt hI_H hI_G
    have hprod_meas := prod_aemeasurable_line_cyl hm_Lr.aestronglyMeasurable.aemeasurable
      (hu_W1γ.memLp_grad P.hT).aestronglyMeasurable.aemeasurable hηc hDvc ε
    have hprod_mem : ∀ᵐ p : ℝ × (Euc d × ℝ) ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ),
        ((p.2.1, Du p.2 + (p.1 * ε) • cylGrad vbar p.2, m p.2 + (p.1 * ε) * ηbar p.2),
          (cylGrad vbar p.2, ηbar p.2)) ∈ (posPhaseDomain d ×ˢ Set.univ) := by
      filter_upwards [ae_Ioc_prod_of_ae_cyl hm_c₀, ae_Ioc_prod_of_ae_cyl ae_cyl_snd_mem_Ioo]
        with p ⟨ht, hq_c0⟩ ⟨_, hq_t⟩
      refine ⟨⟨trivial, trivial, ?_⟩, trivial⟩
      have hbd : |p.1 * ε * ηbar p.2| ≤ c₀ / 2 := by
        rw [abs_mul, abs_mul, ← Real.norm_eq_abs (ηbar p.2), abs_of_nonneg ht.1.le]
        calc p.1 * |ε| * ‖ηbar p.2‖ ≤ 1 * |ε| * Mη :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg ε))
              (hη_bd p.2.1 p.2.2 ⟨hq_t.1.le, hq_t.2.le⟩) (norm_nonneg _) (by positivity)
          _ = |ε| * Mη := by rw [one_mul]
          _ ≤ (c₀ / (2 * (Mη + 1))) * Mη := mul_le_mul_of_nonneg_right hε_c0 hMη_nn
          _ ≤ c₀ / 2 := hbound_c0
      change 0 < m p.2 + (p.1 * ε) * ηbar p.2
      linarith [(abs_le.mp hbd).1, hq_c0, hc₀]
    have hG1_asm : AEStronglyMeasurable
        (fun p : ℝ × (Euc d × ℝ) ↦
          (m p.2 + ε * ηbar p.2 - m_t p.2) * (DH (p.1 * ε) p.2 - DH 0 p.2))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) :=
      (aestronglyMeasurable_prod_snd_cyl ((hm_Lr.add (hη_Lr.const_mul ε)).sub
        hw.1).aestronglyMeasurable).mul
        ((aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseProd d)
          (continuousOn_DH_pos_cyl S) hprod_meas hprod_mem).sub
          (aestronglyMeasurable_prod_snd_cyl hDH0_Lp.aestronglyMeasurable))
    have hG2_asm : AEStronglyMeasurable
        (fun p : ℝ × (Euc d × ℝ) ↦ ⟪Du p.2 + ε • cylGrad vbar p.2 - Du_t p.2,
          DMG (p.1 * ε) p.2 - DMG 0 p.2⟫_ℝ)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) :=
      continuous_inner.comp_aestronglyMeasurable
        ((aestronglyMeasurable_prod_snd_cyl (((hu_W1γ.memLp_grad P.hT).add
          (hDv_Lγ.const_smul ε)).sub (hw.2.1.memLp_grad P.hT)).aestronglyMeasurable).prodMk
          ((aestronglyMeasurable_comp_continuousOn_open (isOpen_posPhaseProd d)
            (continuousOn_DMG_pos_cyl S) hprod_meas hprod_mem).sub
            (aestronglyMeasurable_prod_snd_cyl hDMG0_Lp.aestronglyMeasurable)))
    obtain ⟨hI1_swap, hI1_int_q, hI1_bd⟩ := cyl_fubini_intervalIntegral_facts hG1_asm
      (fun t ht ↦ (hsl t ht).1.1) (fun t ht ↦ (hsl t ht).1.2)
    obtain ⟨hI2_swap, hI2_int_q, hI2_bd⟩ := cyl_fubini_intervalIntegral_facts hG2_asm
      (fun t ht ↦ (hsl t ht).2.1) (fun t ht ↦ (hsl t ht).2.2)
    have hsq_bd : |ε * (∫ q in cylinderSet d P.T, Q_sq q)| ≤ |ε| * C_sq := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
      have h1 : ‖∫ q, Q_sq q ∂μ‖ ≤ ∫ q, ‖Q_sq q‖ ∂μ := norm_integral_le_integral_norm Q_sq
      rw [Real.norm_eq_abs] at h1
      simp only [setIntegral_cylinderSet_eq_cylinder]
      linarith [show C_sq = (∫ q, ‖Q_sq q‖ ∂μ) + 1 by
        simp [C_sq, μ, setIntegral_cylinderSet_eq_cylinder]]
    have hlin_eq : evolLinForm P m u m_t u_t ηbar vbar =
        ∫ q in cylinderSet d P.T,
          ((m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q - DH 0 q) +
            (u q - u_t q) * cylTimeDeriv ηbar q +
            ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) := by
      refine setIntegral_congr_fun (MeasurableSet.prod (measurableSet_unitCube d) measurableSet_Ioo)
        fun q _ ↦ ?_
      dsimp [DH, DMG, Du, Du_t, S]
      simp only [zero_smul, add_zero, zero_mul, sub_sub, add_assoc]
    let R_val : ℝ := ε * (∫ q in cylinderSet d P.T, Q_sq q) -
      (∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d P.T,
        (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)) +
      (∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d P.T,
        ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ)
    have hsplit_int : ∫ q in cylinderSet d P.T,
          ε * (((m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q - DH 0 q) +
              (u q - u_t q) * cylTimeDeriv ηbar q +
              ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) +
            ε * Q_sq q -
            (∫ t in (0 : ℝ)..1, (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)) +
            (∫ t in (0 : ℝ)..1,
              ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ)) =
        ε * (evolLinForm P m u m_t u_t ηbar vbar + R_val) := by
      rw [setIntegral_cylinderSet_eq_cylinder, integral_const_mul]
      congr 1
      have h12 : Integrable (fun q ↦ ((m q - m_t q) * (cylTimeDeriv vbar q +
          P.a q.1 * cylLaplacian vbar q - DH 0 q) + (u q - u_t q) * cylTimeDeriv ηbar q +
          ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) +
          ε * Q_sq q) μ := hlin_int.add (hQ_sq_int.const_mul ε)
      have h12sub : Integrable (fun q ↦ (((m q - m_t q) * (cylTimeDeriv vbar q +
          P.a q.1 * cylLaplacian vbar q - DH 0 q) + (u q - u_t q) * cylTimeDeriv ηbar q +
          ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) +
          ε * Q_sq q) -
          (∫ t in (0 : ℝ)..1, (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q))) μ :=
        h12.sub hI1_int_q
      change ∫ q, ((((m q - m_t q) * (cylTimeDeriv vbar q + P.a q.1 * cylLaplacian vbar q -
          DH 0 q) + (u q - u_t q) * cylTimeDeriv ηbar q +
          ⟪Du q - Du_t q, cylGrad (fun p ↦ P.a p.1 * ηbar p) q + DMG 0 q⟫_ℝ) + ε * Q_sq q) -
          (∫ t in (0 : ℝ)..1, (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q))) +
          (∫ t in (0 : ℝ)..1,
            ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ) ∂μ = _
      rw [integral_add h12sub hI2_int_q, integral_sub h12 hI1_int_q,
        integral_add hlin_int (hQ_sq_int.const_mul ε), integral_const_mul]
      dsimp only [R_val]
      simp only [setIntegral_cylinderSet_eq_cylinder] at hlin_eq hI1_swap hI2_swap ⊢
      rw [hlin_eq, hI1_swap, hI2_swap]
      ring
    have hsub_ε' : 0 ≤ ε * (evolLinForm P m u m_t u_t ηbar vbar + R_val) := by
      rw [← hsplit_int]
      simp only [setIntegral_cylinderSet_eq_cylinder] at hsub_ε ⊢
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
      have hR_tri : |R_val| ≤ |ε * (∫ q in cylinderSet d P.T, Q_sq q)| +
          |∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d P.T,
            (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)| +
          |∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d P.T,
            ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ| := by
        calc |R_val| ≤ |ε * (∫ q in cylinderSet d P.T, Q_sq q) -
            ∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d P.T,
              (m q + ε * ηbar q - m_t q) * (DH (t * ε) q - DH 0 q)| +
            |∫ t in (0 : ℝ)..1, ∫ q in cylinderSet d P.T,
              ⟪Du q + ε • cylGrad vbar q - Du_t q, DMG (t * ε) q - DMG 0 q⟫_ℝ| :=
            abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_sub _ _
      linarith [hsq_bd, hI1_bd, hI2_bd]
    have hrem : ε * R_val ≤ |ε| * α :=
      (le_abs_self _).trans ((abs_mul ε R_val).le.trans (mul_le_mul_of_nonneg_left hR_bd
        (abs_nonneg ε)))
    linarith [show ε * (evolLinForm P m u m_t u_t ηbar vbar + R_val) =
      ε * evolLinForm P m u m_t u_t ηbar vbar + ε * R_val by ring]
  have hpos_test := hkey eps_star (abs_of_pos heps_star)
  have hneg_test := hkey (-eps_star) (by rw [abs_neg, abs_of_pos heps_star])
  rw [abs_of_pos heps_star] at hpos_test
  rw [abs_neg, abs_of_pos heps_star] at hneg_test
  have hL1 : -evolLinForm P m u m_t u_t ηbar vbar ≤ α :=
    le_of_mul_le_mul_left (by linarith :
      eps_star * (-evolLinForm P m u m_t u_t ηbar vbar) ≤ eps_star * α) heps_star
  have hL2 : evolLinForm P m u m_t u_t ηbar vbar ≤ α :=
    le_of_mul_le_mul_left (by linarith :
      eps_star * evolLinForm P m u m_t u_t ηbar vbar ≤ eps_star * α) heps_star
  exact abs_le.mpr ⟨by linarith, hL2⟩

end EvolutionaryStep2

end Papers.arxiv_2604_00681
