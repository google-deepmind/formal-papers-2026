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

public import Papers.arxiv_2604_00681.AdaptedMollifiers
public import Papers.arxiv_2604_00681.StationaryAssumptions

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Stationary Variational Comparison (`Section 3`, Step 1 / `\eqref{E4}`–`\eqref{Subtracted}`)

This module develops periodic calculus and
phase-space regularity helpers, and Step 1 variational comparison inequalities leading to
`\eqref{Subtracted}` for Problem 1 (`StationaryProblem`) in:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `stat_conj_gamma_lt_r`, `stat_conj_r_lt_gamma`, `integrable_triple_of_holder`,
  `integrable_quad_of_holder`, `exists_eLpNorm_conj_r_le_W1gamma`, `integral_diff_bilin_le`:
  superquadratic exponent relations and multi-factor Hölder bounds
  `\eqref{eq:linearized-product-bounds}`.
* `continuousOn_derivM_pos`, `continuousOn_hessPP_pos`, `continuousOn_derivPM_pos`,
  `aestronglyMeasurable_comp_continuousOn_open`, `hasDerivAt_H_along_line`,
  `hasDerivAt_mul_gradP_along_line`: phase-space derivative continuity and directional FTC lemmas.
* `weak_ineq_smooth` (`\eqref{E4}`), `strong_eq_extended` (`\eqref{E5}`), and
  `subtracted_var_ineq` (`\eqref{Subtracted}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 2. Calculus, Sobolev Difference, and Continuous On-Open Helpers -/

section StationaryCalculusHelpers

lemma spatialDiv_gradient_eq_laplacian {d : ℕ} {f : Euc d → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Euc d) : spatialDiv (∇ f) x = Δ f x := by
  rw [spatialDiv_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; funext y; exact gradient_apply_eq_partialDeriv f y i

lemma periodicW1pNorm_sub_self_eq_zero {d : ℕ} (p : ℝ≥0∞) (f : Euc d → ℝ) :
    periodicW1pNorm d p (fun x ↦ f x - f x) = 0 := by
  have hf0 : (fun x ↦ f x - f x) = 0 := funext fun _ ↦ sub_self _
  have hpg : periodicWeakGrad (0 : Euc d → ℝ) =ᵐ[torusMeasure d] 0 :=
    (hasPeriodicWeakGrad_const 0).periodicWeakGrad_ae_eq
  rw [periodicW1pNorm_def, hf0, eLpNorm_zero, ENNReal.toReal_zero, zero_add,
    eLpNorm_congr_ae hpg, eLpNorm_zero, ENNReal.toReal_zero]

lemma integrable_inner_periodicContDiff {d : ℕ} {g F : Euc d → Euc d}
    (hg : Integrable g (torusMeasure d)) (hF : IsPeriodicContDiff 0 F) :
    Integrable (fun x ↦ ⟪g x, F x⟫_ℝ) (torusMeasure d) := by
  obtain ⟨M, _, hM⟩ := hF.bounded
  have hsm : AEStronglyMeasurable (fun x ↦ ⟪g x, F x⟫_ℝ) (torusMeasure d) :=
    continuous_inner.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hF.1.continuous.aestronglyMeasurable)
  refine (hg.norm.const_mul M).mono' hsm (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, mul_comm M] using
    (abs_real_inner_le_norm (g x) (F x)).trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))

lemma periodicWeakGrad_sub_ae_eq {d : ℕ} {p₁ p₂ : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW1p p₁ u₁) (h₂ : MemPeriodicW1p p₂ u₂) :
    periodicWeakGrad (fun x ↦ u₁ x - u₂ x) =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakGrad u₁ x - periodicWeakGrad u₂ x :=
  (h₁.hasPeriodicWeakGrad.sub h₂.hasPeriodicWeakGrad).periodicWeakGrad_ae_eq

lemma periodicWeakGrad_add_ae_eq {d : ℕ} {p₁ p₂ : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW1p p₁ u₁) (h₂ : MemPeriodicW1p p₂ u₂) :
    periodicWeakGrad (fun x ↦ u₁ x + u₂ x) =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakGrad u₁ x + periodicWeakGrad u₂ x :=
  (h₁.hasPeriodicWeakGrad.add h₂.hasPeriodicWeakGrad).periodicWeakGrad_ae_eq

lemma periodicWeakGrad_smul_ae_eq {d : ℕ} {p : ℝ≥0∞} (c : ℝ) {u : Euc d → ℝ}
    (h : MemPeriodicW1p p u) :
    periodicWeakGrad (fun x ↦ c * u x) =ᵐ[torusMeasure d] fun x ↦ c • periodicWeakGrad u x :=
  (h.hasPeriodicWeakGrad.smul c).periodicWeakGrad_ae_eq

lemma periodicWeakLaplacian_add_ae_eq {d : ℕ} {p₁ p₂ : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW2p p₁ u₁) (h₂ : MemPeriodicW2p p₂ u₂) :
    periodicWeakLaplacian (fun x ↦ u₁ x + u₂ x) =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakLaplacian u₁ x + periodicWeakLaplacian u₂ x :=
  (h₁.hasPeriodicWeakHessian.add h₂.hasPeriodicWeakHessian).periodicWeakHessian_ae_eq.mono
    fun _ hx ↦ by simp only [periodicWeakLaplacian_def, hx, Finset.sum_add_distrib]

lemma periodicWeakLaplacian_sub_ae_eq {d : ℕ} {p₁ p₂ : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (h₁ : MemPeriodicW2p p₁ u₁) (h₂ : MemPeriodicW2p p₂ u₂) :
    periodicWeakLaplacian (fun x ↦ u₁ x - u₂ x) =ᵐ[torusMeasure d]
      fun x ↦ periodicWeakLaplacian u₁ x - periodicWeakLaplacian u₂ x :=
  (h₁.hasPeriodicWeakHessian.sub h₂.hasPeriodicWeakHessian).periodicWeakHessian_ae_eq.mono
    fun _ hx ↦ by simp only [periodicWeakLaplacian_def, hx, Finset.sum_sub_distrib]

lemma periodicWeakLaplacian_smul_ae_eq {d : ℕ} {p : ℝ≥0∞} (c : ℝ) {u : Euc d → ℝ}
    (h : MemPeriodicW2p p u) :
    periodicWeakLaplacian (fun x ↦ c * u x) =ᵐ[torusMeasure d]
      fun x ↦ c * periodicWeakLaplacian u x :=
  (h.hasPeriodicWeakHessian.smul c).periodicWeakHessian_ae_eq.mono fun _ hx ↦ by
    simp only [periodicWeakLaplacian_def, hx, Finset.mul_sum]

lemma isPeriodicContDiff_periodicWeakLaplacian_ae_eq {d : ℕ} {u : Euc d → ℝ}
    (hu : IsPeriodicContDiff 2 u) :
    periodicWeakLaplacian u =ᵐ[torusMeasure d] Δ u := by
  have hh := ((hu.memPeriodicW2p (p := 2)).hasPeriodicWeakHessian.ae_eq
    hu.hasPeriodicWeakHessian).symm
  have h1 := ((hu.memPeriodicW2p (p := 2)).hasPeriodicWeakHessian.periodicWeakHessian_ae_eq)
  filter_upwards [hh, h1] with x hx1 hx2
  rw [periodicWeakLaplacian_def, hx2]
  have heq : (fun i : Fin d ↦ periodicWeakHessian u x i i) =
      fun i : Fin d ↦ partialDeriv i (partialDeriv i u) x := by
    funext i; rw [← hx2]; exact congrArg (fun M ↦ M i i) hx1.symm
  rw [heq, laplacian_eq_sum_partialDeriv_of_contDiffAt hu.1.contDiffAt]

lemma eLpNorm_periodicWeakGrad_mul_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Euc d → ℝ}, MemPeriodicW1p p u →
      (eLpNorm (periodicWeakGrad (fun x ↦ a x * u x)) p (torusMeasure d)).toReal ≤
        C * periodicW1pNorm d p u := by
  obtain ⟨Ma, _, hMa⟩ := ha.bounded
  have hMa0 : 0 ≤ Ma := by linarith [hMa 0, norm_nonneg (a 0)]
  obtain ⟨Mga, _, hMga⟩ := ((ha.of_le (by simp)).gradient_of_one).bounded
  have hMga0 : 0 ≤ Mga := by linarith [hMga 0, norm_nonneg (∇ a 0)]
  let Ca := Ma + Mga
  refine ⟨Ca, add_nonneg hMa0 hMga0, fun {u} hu ↦ ?_⟩
  rw [eLpNorm_congr_ae (hu.hasPeriodicWeakGrad.contDiff_mul
    (ha.of_le (by simp))).periodicWeakGrad_ae_eq]
  have hu1 := memLp_smul_periodicContDiff hu.memLp ((ha.of_le (by simp)).gradient_of_one)
  have hu2 := memLp_periodicContDiff_smul (ha.of_le bot_le) hu.memLp_grad
  have h1 : (eLpNorm (fun x ↦ u x • ∇ a x) p (torusMeasure d)).toReal ≤
      Mga * (eLpNorm u p (torusMeasure d)).toReal := by
    have hpt : eLpNorm (fun x ↦ u x • ∇ a x) p (torusMeasure d) ≤
        ENNReal.ofReal Mga * eLpNorm u p (torusMeasure d) := by
      calc eLpNorm (fun x ↦ u x • ∇ a x) p (torusMeasure d)
          ≤ eLpNorm (fun x ↦ Mga * u x) p (torusMeasure d) :=
            eLpNorm_mono hu1.aestronglyMeasurable fun x ↦ by
              rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMga0]
              exact (mul_le_mul_of_nonneg_left (hMga x) (abs_nonneg (u x))).trans_eq
                (mul_comm _ _)
        _ = ENNReal.ofReal Mga * eLpNorm u p (torusMeasure d) := by
            rw [show (fun x ↦ Mga * u x) = Mga • u from rfl, eLpNorm_const_smul,
              ← ofReal_norm, Real.norm_of_nonneg hMga0]
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hu.memLp.eLpNorm_lt_top.ne) hpt
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMga0] at hr
  have h2 : (eLpNorm (fun x ↦ a x • periodicWeakGrad u x) p (torusMeasure d)).toReal ≤
      Ma * (eLpNorm (periodicWeakGrad u) p (torusMeasure d)).toReal := by
    have hpt : eLpNorm (fun x ↦ a x • periodicWeakGrad u x) p (torusMeasure d) ≤
        ENNReal.ofReal Ma * eLpNorm (periodicWeakGrad u) p (torusMeasure d) := by
      calc eLpNorm (fun x ↦ a x • periodicWeakGrad u x) p (torusMeasure d)
          ≤ eLpNorm (fun x ↦ Ma • periodicWeakGrad u x) p (torusMeasure d) :=
            eLpNorm_mono hu2.aestronglyMeasurable fun x ↦ by
              simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMa0]
              exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _)
        _ = ENNReal.ofReal Ma * eLpNorm (periodicWeakGrad u) p (torusMeasure d) := by
            rw [show (fun x ↦ Ma • periodicWeakGrad u x) = Ma • periodicWeakGrad u from rfl,
              eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMa0]
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hu.memLp_grad.eLpNorm_lt_top.ne) hpt
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMa0] at hr
  have hsum := (eLpNorm_toReal_add_le hp hu1 hu2).trans (add_le_add h1 h2)
  rw [periodicW1pNorm_def]
  have hle1 : Mga ≤ Ca := by dsimp [Ca]; linarith
  have hle2 : Ma ≤ Ca := by dsimp [Ca]; linarith
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm u p (torusMeasure d)),
    ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakGrad u) p (torusMeasure d))]

lemma eLpNorm_periodicWeakLaplacian_le_hessian {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p u) :
    (eLpNorm (periodicWeakLaplacian u) p (torusMeasure d)).toReal ≤
      (d : ℝ) * (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal := by
  have hsum : periodicWeakLaplacian u =
      ∑ i : Fin d, fun x ↦ periodicWeakHessian u x i i := by
    funext x; rw [periodicWeakLaplacian_def, Finset.sum_apply]
  rw [hsum]
  have hmem : ∀ i : Fin d, MemLp (fun x ↦ periodicWeakHessian u x i i) p (torusMeasure d) :=
    fun i ↦ memLp_hess_entry hu.memLp_hessian i i
  have hle : eLpNorm (∑ i : Fin d, fun x ↦ periodicWeakHessian u x i i) p (torusMeasure d) ≤
      ∑ i : Fin d, eLpNorm (fun x ↦ periodicWeakHessian u x i i) p (torusMeasure d) :=
    eLpNorm_sum_le hp
  have hne : (∑ i : Fin d, eLpNorm (fun x ↦ periodicWeakHessian u x i i) p
      (torusMeasure d)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ ↦ (hmem i).eLpNorm_lt_top.ne
  have hm := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_sum fun i _ ↦ (hmem i).eLpNorm_lt_top.ne] at hm
  refine hm.trans ?_
  calc ∑ i : Fin d, (eLpNorm (fun x ↦ periodicWeakHessian u x i i) p (torusMeasure d)).toReal
      ≤ ∑ _i : Fin d, (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.toReal_mono hu.memLp_hessian.eLpNorm_lt_top.ne
          (eLpNorm_mono (hmem i).aestronglyMeasurable fun x ↦ by
            simpa only [Real.norm_eq_abs] using norm_hessEntry_le (periodicWeakHessian u x) i i)
    _ = (d : ℝ) * (eLpNorm (periodicWeakHessian u) p (torusMeasure d)).toReal := by simp

/-- Open positive density phase-space domain `ℝ^d × ℝ^d × (0, ∞)`. -/
@[expose] def posPhaseDomain (d : ℕ) : Set (Euc d × Euc d × ℝ) :=
  (Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ Set.Ioi 0

lemma isOpen_posPhaseDomain (d : ℕ) : IsOpen (posPhaseDomain d) :=
  isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)

lemma posPhaseDomain_subset {d : ℕ} (E : DensityDomain) :
    posPhaseDomain d ⊆ (Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ E.set := by
  intro ⟨x, p, m⟩ ⟨_, _, hm⟩
  refine ⟨trivial, trivial, ?_⟩
  cases E <;> [exact hm; exact hm.le]

lemma continuousOn_derivM_pos {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦ P.derivM z.1 z.2.1 z.2.2) (posPhaseDomain d) := by
  have hU := isOpen_posPhaseDomain d
  have hfd : ContinuousOn (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2))
      (posPhaseDomain d) :=
    ((P.hH_cd.mono (posPhaseDomain_subset P.E)).fderivWithin hU.uniqueDiffOn (m := 1) le_rfl
      |>.continuousOn).congr fun z hz ↦ (fderivWithin_of_isOpen hU hz).symm
  refine ((ContinuousLinearMap.apply ℝ ℝ (0, 0, (1 : ℝ))).continuous.comp_continuousOn
    hfd).congr fun ⟨x, p, m⟩ hz ↦ ?_
  have hdf := ((P.contDiffAt_uncurryH_of_pos x p hz.2.2).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ ((x, p, s) : Euc d × Euc d × ℝ)) (0, 0, 1) m :=
    (hasDerivAt_const m x).prodMk ((hasDerivAt_const m p).prodMk (hasDerivAt_id m))
  exact (hdf.comp_hasDerivAt m hline).deriv

lemma continuousOn_hessPP_pos {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦ P.hessPP z.1 z.2.1 z.2.2) (posPhaseDomain d) := by
  have hU := isOpen_posPhaseDomain d
  have hcd := P.contDiffOn_gradP.mono (posPhaseDomain_subset P.E)
  have hfd : ContinuousOn (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2))
      (posPhaseDomain d) :=
    ((hcd.fderivWithin hU.uniqueDiffOn (m := 0) le_rfl).continuousOn).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  let inP : Euc d →L[ℝ] Euc d × Euc d × ℝ :=
    (0 : Euc d →L[ℝ] Euc d).prod ((ContinuousLinearMap.id ℝ (Euc d)).prod (0 : Euc d →L[ℝ] ℝ))
  let Φ : (Euc d × Euc d × ℝ →L[ℝ] Euc d) →L[ℝ] (Euc d →L[ℝ] Euc d) :=
    ContinuousLinearMap.compL ℝ (Euc d) (Euc d × Euc d × ℝ) (Euc d) |>.flip inP
  refine (Φ.continuous.comp_continuousOn hfd).congr fun ⟨x, p, m⟩ hz ↦ ?_
  have hdf := ((hcd.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasFDerivAt (fun q : Euc d ↦ (x, q, m)) inP p :=
    (hasFDerivAt_const x p).prodMk ((hasFDerivAt_id p).prodMk (hasFDerivAt_const m p))
  exact (hdf.comp p hline).fderiv

lemma continuousOn_derivPM_pos {d : ℕ} (P : StationaryProblem d) :
    ContinuousOn (fun z : Euc d × Euc d × ℝ ↦ P.derivPM z.1 z.2.1 z.2.2) (posPhaseDomain d) := by
  have hU := isOpen_posPhaseDomain d
  have hcd := P.contDiffOn_gradP.mono (posPhaseDomain_subset P.E)
  have hfd : ContinuousOn (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2))
      (posPhaseDomain d) :=
    ((hcd.fderivWithin hU.uniqueDiffOn (m := 0) le_rfl).continuousOn).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  refine ((ContinuousLinearMap.apply ℝ (Euc d)
      (0, 0, (1 : ℝ))).continuous.comp_continuousOn hfd).congr fun ⟨x, p, m⟩ hz ↦ ?_
  have hdf := ((hcd.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ ((x, p, s) : Euc d × Euc d × ℝ)) (0, 0, 1) m :=
    (hasDerivAt_const m x).prodMk ((hasDerivAt_const m p).prodMk (hasDerivAt_id m))
  exact (hdf.comp_hasDerivAt m hline).deriv

lemma aestronglyMeasurable_comp_continuousOn_open {α X Y : Type*}
    [MeasurableSpace α] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup Y] [SecondCountableTopology Y]
    {μ : Measure α} {U : Set X} (hU : IsOpen U) {F : X → Y} (hF : ContinuousOn F U)
    {g : α → X} (hg : AEMeasurable g μ) (hgU : ∀ᵐ a ∂μ, g a ∈ U) :
    AEStronglyMeasurable (fun a ↦ F (g a)) μ := by
  let _mY : MeasurableSpace Y := borel Y
  have _bY : BorelSpace Y := ⟨rfl⟩
  have hF_meas : Measurable (Set.indicator U F) := by
    refine measurable_of_isOpen fun V hV ↦ ?_
    rw [Set.indicator_preimage]
    refine MeasurableSet.union ?_ ?_
    · rw [Set.inter_comm]; exact (hF.isOpen_inter_preimage hU hV).measurableSet
    · have h0 : Measurable (fun _ : X ↦ (0 : Y)) := measurable_const
      exact (h0 hV.measurableSet).diff hU.measurableSet
  refine (hF_meas.comp_aemeasurable hg).aestronglyMeasurable.congr ?_
  filter_upwards [hgU] with a ha
  exact Set.indicator_of_mem ha F

lemma hasDerivAt_H_along_line {d : ℕ} (P : StationaryProblem d)
    (x p₀ v₀ : Euc d) (m₀ η₀ : ℝ) {ε : ℝ}
    (hm_pos : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 < m₀ + (t * ε) * η₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ P.H x (p₀ + (s * ε) • v₀) (m₀ + (s * ε) * η₀))
        (ε * (⟪P.gradP x (p₀ + (t * ε) • v₀) (m₀ + (t * ε) * η₀), v₀⟫_ℝ +
          P.derivM x (p₀ + (t * ε) • v₀) (m₀ + (t * ε) * η₀) * η₀)) t := by
  intro t ht
  let pt : Euc d := p₀ + (t * ε) • v₀
  let mt : ℝ := m₀ + (t * ε) * η₀
  have hdf := ((P.contDiffAt_uncurryH_of_pos x pt (hm_pos t ht)).differentiableAt
    (by simp)).hasFDerivAt
  have hp_der : HasDerivAt (fun s ↦ p₀ + (s * ε) • v₀) (ε • v₀) t := by
    simpa [one_smul] using (((hasDerivAt_id t).mul_const ε).smul_const v₀).const_add p₀
  have hm_der : HasDerivAt (fun s ↦ m₀ + (s * ε) * η₀) (ε * η₀) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s * ε) * η₀) (ε * η₀) t := by
      simpa [mul_assoc] using (hasDerivAt_id t).mul_const (ε * η₀)
    exact hs.const_add m₀
  have hline : HasDerivAt (fun s ↦ (x, p₀ + (s * ε) • v₀, m₀ + (s * ε) * η₀))
      ((0 : Euc d), ε • v₀, ε * η₀) t :=
    (hasDerivAt_const t x).prodMk (hp_der.prodMk hm_der)
  have hdf' : HasFDerivAt (fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2) (x, pt, mt))
      (x, p₀ + (t * ε) • v₀, m₀ + (t * ε) * η₀) := hdf
  have hcomp := hdf'.comp_hasDerivAt t hline
  have hsplit : (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2) (x, pt, mt))
      ((0 : Euc d), ε • v₀, ε * η₀) =
      ε * (⟪P.gradP x pt mt, v₀⟫_ℝ + P.derivM x pt mt * η₀) := by
    let D := fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2) (x, pt, mt)
    have hdecomp : ((0 : Euc d), ε • v₀, ε * η₀) =
        ε • ((0 : Euc d), v₀, 0) + (ε * η₀) • ((0 : Euc d), (0 : Euc d), (1 : ℝ)) := by
      ext <;> simp [smul_zero, add_zero, zero_add]
    have hp_val : D ((0 : Euc d), v₀, 0) = ⟪P.gradP x pt mt, v₀⟫_ℝ := by
      have hp_f : HasFDerivAt (fun q : Euc d ↦ ((x, q, mt) : Euc d × Euc d × ℝ))
          ((0 : Euc d →L[ℝ] Euc d).prod ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) pt :=
        (hasFDerivAt_const x pt).prodMk ((hasFDerivAt_id pt).prodMk (hasFDerivAt_const mt pt))
      have hqp : HasFDerivAt ((fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2) ∘
            fun q : Euc d ↦ (x, q, mt))
          (D.comp ((0 : Euc d →L[ℝ] Euc d).prod
            ((ContinuousLinearMap.id ℝ (Euc d)).prod 0))) pt := hdf.comp pt hp_f
      have hqp' : HasFDerivAt (fun q : Euc d ↦ P.H x q mt)
          (D.comp ((0 : Euc d →L[ℝ] Euc d).prod
            ((ContinuousLinearMap.id ℝ (Euc d)).prod 0))) pt := hqp
      have heq := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L v₀) hqp'.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] at heq
      rw [← heq, StationaryProblem.gradP, gradient, InnerProductSpace.toDual_symm_apply]
    have hm_val : D ((0 : Euc d), (0 : Euc d), (1 : ℝ)) = P.derivM x pt mt := by
      have hm_d : HasDerivAt (fun s : ℝ ↦ ((x, pt, s) : Euc d × Euc d × ℝ)) (0, 0, 1) mt :=
        (hasDerivAt_const mt x).prodMk ((hasDerivAt_const mt pt).prodMk (hasDerivAt_id mt))
      exact (hdf.comp_hasDerivAt mt hm_d).deriv.symm
    change D ((0 : Euc d), ε • v₀, ε * η₀) = _
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp_val, hm_val]; ring
  rwa [hsplit] at hcomp

lemma hasDerivAt_mul_gradP_along_line {d : ℕ} (P : StationaryProblem d)
    (x p₀ v₀ : Euc d) (m₀ η₀ : ℝ) {ε : ℝ}
    (hm_pos : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 < m₀ + (t * ε) * η₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (m₀ + (s * ε) * η₀) •
          P.gradP x (p₀ + (s * ε) • v₀) (m₀ + (s * ε) * η₀))
        (ε • (η₀ • P.gradP x (p₀ + (t * ε) • v₀) (m₀ + (t * ε) * η₀) +
          (m₀ + (t * ε) * η₀) •
            P.hessPP x (p₀ + (t * ε) • v₀) (m₀ + (t * ε) * η₀) v₀ +
          ((m₀ + (t * ε) * η₀) * η₀) •
            P.derivPM x (p₀ + (t * ε) • v₀) (m₀ + (t * ε) * η₀))) t := by
  intro t ht
  let pt : Euc d := p₀ + (t * ε) • v₀
  let mt : ℝ := m₀ + (t * ε) * η₀
  have hz : (x, pt, mt) ∈ posPhaseDomain d := ⟨Set.mem_univ x, Set.mem_univ pt, hm_pos t ht⟩
  have hgc := ((P.contDiffOn_gradP.mono (posPhaseDomain_subset P.E)).contDiffAt
    ((isOpen_posPhaseDomain d).mem_nhds hz))
  have hdf := (hgc.differentiableAt one_ne_zero).hasFDerivAt
  have hp_der : HasDerivAt (fun s ↦ p₀ + (s * ε) • v₀) (ε • v₀) t := by
    simpa [one_smul] using (((hasDerivAt_id t).mul_const ε).smul_const v₀).const_add p₀
  have hm_der : HasDerivAt (fun s ↦ m₀ + (s * ε) * η₀) (ε * η₀) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s * ε) * η₀) (ε * η₀) t := by
      simpa [mul_assoc] using (hasDerivAt_id t).mul_const (ε * η₀)
    exact hs.const_add m₀
  have hline : HasDerivAt (fun s ↦ (x, p₀ + (s * ε) • v₀, m₀ + (s * ε) * η₀))
      ((0 : Euc d), ε • v₀, ε * η₀) t :=
    (hasDerivAt_const t x).prodMk (hp_der.prodMk hm_der)
  have hdf' : HasFDerivAt (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2) (x, pt, mt))
      (x, p₀ + (t * ε) • v₀, m₀ + (t * ε) * η₀) := hdf
  have hgrad_der := hdf'.comp_hasDerivAt t hline
  have hgrad_val :
      (fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2) (x, pt, mt))
        ((0 : Euc d), ε • v₀, ε * η₀) =
        ε • (P.hessPP x pt mt v₀ + η₀ • P.derivPM x pt mt) := by
    let D := fderiv ℝ (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2) (x, pt, mt)
    have hdecomp : ((0 : Euc d), ε • v₀, ε * η₀) =
        ε • ((0 : Euc d), v₀, 0) + (ε * η₀) • ((0 : Euc d), (0 : Euc d), (1 : ℝ)) := by
      ext <;> simp [smul_zero, add_zero, zero_add]
    have hp_val : D ((0 : Euc d), v₀, 0) = P.hessPP x pt mt v₀ := by
      have hp_f : HasFDerivAt (fun q : Euc d ↦ ((x, q, mt) : Euc d × Euc d × ℝ))
          ((0 : Euc d →L[ℝ] Euc d).prod ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) pt :=
        (hasFDerivAt_const x pt).prodMk ((hasFDerivAt_id pt).prodMk (hasFDerivAt_const mt pt))
      have hqp : HasFDerivAt ((fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2) ∘
            fun q : Euc d ↦ (x, q, mt))
          (D.comp ((0 : Euc d →L[ℝ] Euc d).prod
            ((ContinuousLinearMap.id ℝ (Euc d)).prod 0))) pt := hdf.comp pt hp_f
      have hqp' : HasFDerivAt (fun q : Euc d ↦ P.gradP x q mt)
          (D.comp ((0 : Euc d →L[ℝ] Euc d).prod
            ((ContinuousLinearMap.id ℝ (Euc d)).prod 0))) pt := hqp
      have heq := congrArg (fun L : Euc d →L[ℝ] Euc d ↦ L v₀) hqp'.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] at heq
      rw [← heq]; rfl
    have hm_val : D ((0 : Euc d), (0 : Euc d), (1 : ℝ)) = P.derivPM x pt mt := by
      have hm_d : HasDerivAt (fun s : ℝ ↦ ((x, pt, s) : Euc d × Euc d × ℝ)) (0, 0, 1) mt :=
        (hasDerivAt_const mt x).prodMk ((hasDerivAt_const mt pt).prodMk (hasDerivAt_id mt))
      exact (hdf.comp_hasDerivAt mt hm_d).deriv.symm
    change D ((0 : Euc d), ε • v₀, ε * η₀) = _
    rw [hdecomp, map_add, map_smul, map_smul, hp_val, hm_val, mul_smul, smul_add]
  rw [hgrad_val] at hgrad_der
  have hder_eq : mt • (ε • (P.hessPP x pt mt v₀ + η₀ • P.derivPM x pt mt)) +
      (ε * η₀) • P.gradP x pt mt =
      ε • (η₀ • P.gradP x pt mt + mt • P.hessPP x pt mt v₀ +
        (mt * η₀) • P.derivPM x pt mt) := by
    simp only [smul_add, smul_smul]; rw [mul_comm mt ε, mul_left_comm mt ε η₀]; abel
  have hres : HasDerivAt (fun s ↦ (m₀ + (s * ε) * η₀) •
      P.gradP x (p₀ + (s * ε) • v₀) (m₀ + (s * ε) * η₀))
      (mt • (ε • (P.hessPP x pt mt v₀ + η₀ • P.derivPM x pt mt)) +
        (ε * η₀) • P.gradP x pt mt) t := hm_der.smul hgrad_der
  rwa [hder_eq] at hres

end StationaryCalculusHelpers

/-! ### 3. Step 1: Smooth Weak Inequality (`\eqref{E4}`), Extended Strong Identity (`\eqref{E5}`),
and Subtracted Variational Inequality (`\eqref{Subtracted}`) -/

section StationaryStep1

theorem weak_ineq_smooth {d : ℕ} {P : StationaryProblem d} {r γ : ℝ}
    (hr : 1 < r) (hγ : 1 < γ) {m_t u_t : Euc d → ℝ}
    (hw : IsStationaryWeakSol P r γ m_t u_t) {η v : Euc d → ℝ}
    (hη : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη_mem : ∀ x, η x ∈ P.E.set)
    (hv : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) v) :
    0 ≤ ∫ x in unitCube d,
      ((η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
       (v x - u_t x) * (η x - 1) +
       ⟪∇ v x - periodicWeakGrad u_t x,
         ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ) := by
  have h0 := hw.2.2.2 η v hη hη_mem hv
  have hγ_le : 1 ≤ ENNReal.ofReal γ := by simpa using ENNReal.ofReal_le_ofReal hγ.le
  have hr_le : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr.le
  have hv1 : IsPeriodicContDiff 1 v := hv.of_le (by simp)
  have hvu : MemPeriodicW1p (ENNReal.ofReal γ) (fun x ↦ v x - u_t x) :=
    (hv1.memPeriodicW1p _).sub hw.2.1
  have hvu_grad : HasPeriodicWeakGrad (fun x ↦ v x - u_t x)
      (fun x ↦ ∇ v x - periodicWeakGrad u_t x) :=
    hv1.hasPeriodicWeakGrad.sub hw.2.1.hasPeriodicWeakGrad
  have haη2 : IsPeriodicContDiff 2 (fun y ↦ P.a y * η y) := P.ha.mul (hη.of_le (by simp))
  have h11 : (1 : WithTop ℕ∞) + 1 = 2 := by rw [← Nat.cast_one, ← Nat.cast_add]; rfl
  have haη2_1 : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) (fun y ↦ P.a y * η y) := h11 ▸ haη2
  have hF₁ : IsPeriodicContDiff 1 (fun y ↦ ∇ (fun z ↦ P.a z * η z) y) :=
    haη2_1.gradient_periodic
  have hF₂ : IsPeriodicContDiff 1 (fun y ↦ η y • P.gradP y (∇ v y) (η y)) :=
    P.isPeriodicContDiff_comp_mul_gradP (hη.of_le (by simp)) hη_mem (hv.of_le (by simp))
  have hF := hF₁.add hF₂
  have hibp := hvu_grad.integral_inner_eq_neg_mul_spatialDiv hF
  have hdiv_eq : ∀ y : Euc d,
      spatialDiv (fun z ↦ ∇ (fun w ↦ P.a w * η w) z + η z • P.gradP z (∇ v z) (η z)) y =
        Δ (fun w ↦ P.a w * η w) y + spatialDiv (fun z ↦ η z • P.gradP z (∇ v z) (η z)) y := by
    intro y; rw [← spatialDiv_gradient_eq_laplacian haη2.1 y]
    simp only [spatialDiv_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_add i
      ((hF₁.proj i).1.differentiable one_ne_zero y)
      ((hF₂.proj i).1.differentiable one_ne_zero y)
  have hmt_int : Integrable (fun x ↦ η x - m_t x) (torusMeasure d) :=
    (((hη.of_le bot_le).memLp (ENNReal.ofReal r)).sub hw.1).integrable hr_le
  have hv_2 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) v := hv.of_le (by simp)
  have haη2_0 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) (fun y ↦ P.a y * η y) := by
    simpa using haη2
  have hHJ_coeff : IsPeriodicContDiff 0 (fun x ↦ -v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) :=
    ((hv.of_le bot_le).neg.add ((P.ha.of_le bot_le).mul hv_2.laplacian_periodic)).sub
      (P.isPeriodicContDiff_comp_H (hη.of_le (by simp)) hη_mem (hv.of_le (by simp)))
  have hA_int : Integrable (fun x ↦
      (η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x))) (torusMeasure d) := by
    simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hmt_int hHJ_coeff
  have hvu_int : Integrable (fun x ↦ v x - u_t x) (torusMeasure d) := hvu.memLp.integrable hγ_le
  have hB1_int : Integrable (fun x ↦ (v x - u_t x) * (η x - 1)) (torusMeasure d) := by
    simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hvu_int
      ((hη.of_le bot_le).sub ⟨contDiff_const, IsUnitPeriodic.const 1⟩)
  have hB2_int : Integrable (fun x ↦ (v x - u_t x) * (Δ (fun y ↦ P.a y * η y) x +
      spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) (torusMeasure d) := by
    simpa only [smul_eq_mul] using integrable_smul_periodicContDiff hvu_int
      (haη2_0.laplacian_periodic.add hF₂.spatialDiv_of_one)
  have hC_int : Integrable (fun x ↦ ⟪∇ v x - periodicWeakGrad u_t x,
      ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ) (torusMeasure d) :=
    integrable_inner_periodicContDiff ((hvu.memLp_grad.integrable hγ_le).congr
      hvu_grad.periodicWeakGrad_ae_eq) (hF.of_le bot_le)
  have hB12 : Integrable (fun x ↦ (v x - u_t x) * (η x - 1) -
      (v x - u_t x) * (Δ (fun y ↦ P.a y * η y) x +
        spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) (torusMeasure d) :=
    hB1_int.sub hB2_int
  have hB1C : Integrable (fun x ↦ (v x - u_t x) * (η x - 1) +
      ⟪∇ v x - periodicWeakGrad u_t x,
        ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ) (torusMeasure d) :=
    hB1_int.add hC_int
  have heq :
      ∫ x in unitCube d,
        ((η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
         (v x - u_t x) * (η x - 1 - Δ (fun y ↦ P.a y * η y) x -
           spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) =
      ∫ x in unitCube d,
        ((η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
         (v x - u_t x) * (η x - 1) +
         ⟪∇ v x - periodicWeakGrad u_t x,
           ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ) := by
    have hpt1 : ∀ x,
        ((η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
         (v x - u_t x) * (η x - 1 - Δ (fun y ↦ P.a y * η y) x -
           spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) =
        (η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
        ((v x - u_t x) * (η x - 1) -
          (v x - u_t x) * (Δ (fun y ↦ P.a y * η y) x +
            spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x)) := fun _ ↦ by ring
    have hpt2 : ∀ x,
        ((η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
         (v x - u_t x) * (η x - 1) +
         ⟪∇ v x - periodicWeakGrad u_t x,
           ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ) =
        (η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
        ((v x - u_t x) * (η x - 1) +
          ⟪∇ v x - periodicWeakGrad u_t x,
            ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ) := fun _ ↦ by ring
    simp_rw [hpt1, hpt2]
    change ∫ x, _ ∂torusMeasure d = ∫ x, _ ∂torusMeasure d
    rw [integral_add hA_int hB12, integral_sub hB1_int hB2_int,
      integral_add hA_int hB1C, integral_add hB1_int hC_int]
    have hibp' : -∫ x, (v x - u_t x) * (Δ (fun y ↦ P.a y * η y) x +
          spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x) ∂torusMeasure d =
        ∫ x, ⟪∇ v x - periodicWeakGrad u_t x,
          ∇ (fun y ↦ P.a y * η y) x + η x • P.gradP x (∇ v x) (η x)⟫_ℝ ∂torusMeasure d := by
      change -∫ x in unitCube d, _ = ∫ x in unitCube d, _; simp_rw [← hdiv_eq]; exact hibp.symm
    linarith
  linarith

theorem strong_eq_extended {d : ℕ} {P : StationaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u m_t u_t η v : Euc d → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : Assump2_2 m) (h4 : StatAssump24 P r γ r₁ γ₁ m u)
    (h9 : Assump29 d r γ) (h12 : StatAssump212 P r γ m u)
    (hstrong : IsStationaryStrongSol P r₁ γ₁ m u) (hw : IsStationaryWeakSol P r γ m_t u_t)
    (hη : MemPeriodicW1p (ENNReal.ofReal r₁) η) (hv : MemPeriodicW1p (ENNReal.ofReal γ₁) v) :
    ∫ x in unitCube d,
      ((η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x -
          P.H x (periodicWeakGrad u x) (m x)) +
       (v x - u_t x) * (m x - 1) +
       ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
         periodicWeakGrad (fun y ↦ P.a y * m y) x +
           m x • P.gradP x (periodicWeakGrad u x) (m x)⟫_ℝ) = 0 := by
  have hr := h1.1.1; have hr1 := h1.1.2; have hγ := h1.2.1; have hγ1 := h1.2.2
  have _hη_mem := hη.memLp
  have hγ'lt := stat_conj_gamma_lt_r hr hγ h12.1.1
  have hγ'1 := one_lt_conjExponent hγ
  have hr'1 := one_lt_conjExponent hr
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hγ_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := by simpa using ENNReal.ofReal_le_ofReal hγ.le
  have hr'_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.conjExponent r) := by
    simpa using ENNReal.ofReal_le_ofReal hr'1.le
  obtain ⟨_, hHJ_zero⟩ := stationary_strongSol_memPeriodicW2p h1 h2 h4 h9 hstrong
  have hv_W1γ := hv.mono_exponent (ENNReal.ofReal_le_ofReal hγ1)
  let w : Euc d → ℝ := fun x ↦ v x - u_t x
  have hw_W1γ := hv_W1γ.sub hw.2.1
  obtain ⟨_, _, hCsob⟩ := exists_eLpNorm_conj_r_le_W1gamma hr hγ h9
  have hw_Lr' := (hCsob w hw_W1γ).1
  have hm1_Lr : MemLp (fun x ↦ m x - 1) (ENNReal.ofReal r) (torusMeasure d) :=
    (hstrong.1.mono_exponent (ENNReal.ofReal_le_ofReal hr1)).memLp.sub (memLp_const 1)
  have ham_W1γ' : MemPeriodicW1p (ENNReal.ofReal (Real.conjExponent γ)) (fun y ↦ P.a y * m y) :=
    (hstrong.1.contDiff_mul (P.ha.of_le (by simp))).mono_exponent
      (ENNReal.ofReal_le_ofReal (hγ'lt.le.trans hr1))
  obtain ⟨ε₀, hε₀, h4_prop⟩ := h4
  have h4_self := h4_prop m u hstrong.1 hstrong.2.1 (by
    rw [periodicW1pNorm_sub_self_eq_zero, periodicW1pNorm_sub_self_eq_zero, add_zero]
    exact hε₀.le) h2
  let F : Euc d → Euc d := fun x ↦
    periodicWeakGrad (fun y ↦ P.a y * m y) x + m x • P.gradP x (periodicWeakGrad u x) (m x)
  have hF_Lγ' := ham_W1γ'.memLp_grad.add h4_self.2.1
  have h1_zero : ∫ x in unitCube d, (η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x -
      P.H x (periodicWeakGrad u x) (m x)) = 0 := by
    change ∫ x, _ ∂torusMeasure d = 0
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hHJ_zero] with x hx; simp [hx]
  have hFP_val : ∫ x in unitCube d, (w x * (m x - 1) + ⟪periodicWeakGrad w x, F x⟫_ℝ) = 0 := by
    let L : ℝ := ∫ x in unitCube d, (w x * (m x - 1) + ⟪periodicWeakGrad w x, F x⟫_ℝ)
    by_contra hL0
    let M₁ := (eLpNorm (fun x ↦ m x - 1) (ENNReal.ofReal r) (torusMeasure d)).toReal + 1
    let M₂ := (eLpNorm F (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal + 1
    let τ : ℝ := |L| / 4
    have hτ : 0 < τ := div_pos (abs_pos.mpr hL0) (by norm_num)
    obtain ⟨δ₁, hδ₁, hconv₁⟩ := tendsto_periodicMollify_eLpNorm hr'_le ENNReal.ofReal_ne_top hw_Lr'
      (ENNReal.ofReal (τ / M₁)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨δ₂, hδ₂, hconv₂⟩ := tendsto_periodicMollify_eLpNorm hγ_le ENNReal.ofReal_ne_top
      hw_W1γ.memLp_grad (ENNReal.ofReal (τ / M₂)) (ENNReal.ofReal_pos.mpr (by positivity))
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    let ψ := periodicMollify δ hδ w
    have hψ_cd := isPeriodicContDiff_periodicMollify hδ (hw_W1γ.memLp.integrable hγ_le)
    have hfp := hstrong.2.2.2.2.2.2 ψ hψ_cd
    have hibp := ham_W1γ'.hasPeriodicWeakGrad.integral_inner_eq_neg_mul_spatialDiv
      ((hψ_cd.of_le (by simp)).gradient_periodic)
    have hibp' : ∫ x, ⟪periodicWeakGrad (fun y ↦ P.a y * m y) x, ∇ ψ x⟫_ℝ ∂torusMeasure d =
        -∫ x, (P.a x * m x) * Δ ψ x ∂torusMeasure d := by
      change ∫ x in unitCube d, _ = -∫ x in unitCube d, _
      rw [hibp]; congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hsp := spatialDiv_gradient_eq_laplacian (hψ_cd.1.of_le (by simp)) x
      dsimp only [ψ]; rw [hsp]
    have hψ_Lr' : MemLp ψ (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
      (hψ_cd.of_le bot_le).memLp (ENNReal.ofReal (Real.conjExponent r))
    have hψg_Lγ : MemLp (∇ ψ) (ENNReal.ofReal γ) (torusMeasure d) :=
      ((hψ_cd.of_le (by simp)).gradient_of_one).memLp (ENNReal.ofReal γ)
    have hF_Lγ'' : MemLp F (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) := hF_Lγ'
    have hfp₁ : Integrable (fun x ↦ (m x - 1) * ψ x) (torusMeasure d) :=
      integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hm1_Lr hψ_Lr'
    have hfp₂ : Integrable (fun x ↦ ⟪F x, ∇ ψ x⟫_ℝ) (torusMeasure d) :=
      integrable_bilin_of_holder (innerSL ℝ) hcγ.symm hF_Lγ'' hψg_Lγ
    have hfp_sum : ∫ x in unitCube d, ((m x - 1) * ψ x + ⟪∇ ψ x, F x⟫_ℝ) = 0 := by
      have hψ_2 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) ψ := hψ_cd.of_le (by simp)
      have ha_m_int : Integrable (fun x ↦ (P.a x * m x) * Δ ψ x) (torusMeasure d) := by
        simpa only [smul_eq_mul] using integrable_smul_periodicContDiff
          (ham_W1γ'.memLp.integrable (by simpa using ENNReal.ofReal_le_ofReal hγ'1.le))
          hψ_2.laplacian_periodic
      have hgp_int : Integrable (fun x ↦ ⟪m x • P.gradP x (periodicWeakGrad u x) (m x),
          ∇ ψ x⟫_ℝ) (torusMeasure d) :=
        integrable_inner_periodicContDiff hstrong.2.2.2.2.1
          ((hψ_cd.of_le (by simp)).gradient_of_one)
      have hm_am_int : Integrable (fun x ↦ ⟪periodicWeakGrad (fun y ↦ P.a y * m y) x,
          ∇ ψ x⟫_ℝ) (torusMeasure d) :=
        integrable_inner_periodicContDiff (ham_W1γ'.memLp_grad.integrable (by
          simpa using ENNReal.ofReal_le_ofReal hγ'1.le)) ((hψ_cd.of_le (by simp)).gradient_of_one)
      have hfp_sub : Integrable (fun x ↦ (m x - 1) * ψ x - P.a x * m x * Δ ψ x)
          (torusMeasure d) := hfp₁.sub ha_m_int
      have hfp_in : Integrable (fun x ↦ ⟪periodicWeakGrad (fun y ↦ P.a y * m y) x, ∇ ψ x⟫_ℝ +
          ⟪m x • P.gradP x (periodicWeakGrad u x) (m x), ∇ ψ x⟫_ℝ) (torusMeasure d) :=
        hm_am_int.add hgp_int
      change ∫ x, ((m x - 1) * ψ x - P.a x * m x * Δ ψ x +
        ⟪m x • P.gradP x (periodicWeakGrad u x) (m x), ∇ ψ x⟫_ℝ) ∂torusMeasure d = 0 at hfp
      change ∫ x, ((m x - 1) * ψ x + ⟪∇ ψ x, F x⟫_ℝ) ∂torusMeasure d = 0
      rw [integral_add hfp_sub hgp_int, integral_sub hfp₁ ha_m_int] at hfp
      have hsum_F : (fun x ↦ (m x - 1) * ψ x + ⟪∇ ψ x, F x⟫_ℝ) =
          fun x ↦ (m x - 1) * ψ x + (⟪periodicWeakGrad (fun y ↦ P.a y * m y) x, ∇ ψ x⟫_ℝ +
            ⟪m x • P.gradP x (periodicWeakGrad u x) (m x), ∇ ψ x⟫_ℝ) := by
        funext x; dsimp [F]
        rw [inner_add_right, real_inner_comm (∇ ψ x), real_inner_comm (∇ ψ x)]
      rw [hsum_F, integral_add hfp₁ hfp_in, integral_add hm_am_int hgp_int]
      linarith
    have hL_eq : L = ((∫ x in unitCube d, (m x - 1) * w x) -
          (∫ x in unitCube d, (m x - 1) * ψ x)) +
        ((∫ x in unitCube d, ⟪periodicWeakGrad w x, F x⟫_ℝ) -
          (∫ x in unitCube d, ⟪∇ ψ x, F x⟫_ℝ)) := by
      have hw1 : Integrable (fun x ↦ (m x - 1) * w x) (torusMeasure d) :=
        integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hm1_Lr hw_Lr'
      have hw2 : Integrable (fun x ↦ ⟪periodicWeakGrad w x, F x⟫_ℝ) (torusMeasure d) :=
        integrable_bilin_of_holder (innerSL ℝ) hcγ hw_W1γ.memLp_grad hF_Lγ''
      have hp2' : Integrable (fun x ↦ ⟪∇ ψ x, F x⟫_ℝ) (torusMeasure d) := by
        simpa only [real_inner_comm] using hfp₂
      change ∫ x, (w x * (m x - 1) + ⟪periodicWeakGrad w x, F x⟫_ℝ) ∂torusMeasure d =
        ((∫ x, (m x - 1) * w x ∂torusMeasure d) - (∫ x, (m x - 1) * ψ x ∂torusMeasure d)) +
        ((∫ x, ⟪periodicWeakGrad w x, F x⟫_ℝ ∂torusMeasure d) -
          (∫ x, ⟪∇ ψ x, F x⟫_ℝ ∂torusMeasure d))
      have h1 : (fun x ↦ w x * (m x - 1) + ⟪periodicWeakGrad w x, F x⟫_ℝ) =
          fun x ↦ (m x - 1) * w x + ⟪periodicWeakGrad w x, F x⟫_ℝ := funext fun _ ↦ by ring
      change ∫ x, ((m x - 1) * ψ x + ⟪∇ ψ x, F x⟫_ℝ) ∂torusMeasure d = 0 at hfp_sum
      rw [integral_add hfp₁ hp2'] at hfp_sum
      rw [h1, integral_add hw1 hw2]; linarith
    have hb1 : |(∫ x in unitCube d, (m x - 1) * w x) - (∫ x in unitCube d, (m x - 1) * ψ x)| ≤
        M₁ * (τ / M₁) := by
      have hbd := integral_diff_bilin_le (ContinuousLinearMap.mul ℝ ℝ) hcr hm1_Lr hm1_Lr
        hw_Lr' hψ_Lr'
      have hz : (eLpNorm (fun x ↦ (m x - 1) - (m x - 1)) (ENNReal.ofReal r)
          (torusMeasure d)).toReal = 0 := by
        rw [show (fun x ↦ (m x - 1) - (m x - 1)) = 0 from funext fun _ ↦ sub_self _,
          eLpNorm_zero, ENNReal.toReal_zero]
      have hdiff : (eLpNorm (fun x ↦ w x - ψ x) (ENNReal.ofReal (Real.conjExponent r))
          (torusMeasure d)).toReal ≤ τ / M₁ := by
        have hlt : δ < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hconv₁ δ hδ hlt)
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        rw [show (fun x ↦ w x - ψ x) = -(ψ - w) from by funext _; simp [ψ], eLpNorm_neg]
        exact h
      have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      have hnorm : (eLpNorm (fun x ↦ m x - 1) (ENNReal.ofReal r) (torusMeasure d)).toReal ≤ M₁ := by
        dsimp [M₁]; linarith
      rw [hz, mul_zero, zero_mul, zero_add] at hbd
      have ht2 : ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          (eLpNorm (fun x ↦ m x - 1) (ENNReal.ofReal r) (torusMeasure d)).toReal *
          (eLpNorm (fun x ↦ w x - ψ x) (ENNReal.ofReal (Real.conjExponent r))
            (torusMeasure d)).toReal ≤ 1 * M₁ * (τ / M₁) :=
        mul_le_mul (mul_le_mul hmul hnorm ENNReal.toReal_nonneg zero_le_one)
          hdiff ENNReal.toReal_nonneg (by positivity)
      exact hbd.trans (ht2.trans (by ring_nf; exact le_rfl))
    have hb2 : |(∫ x in unitCube d, ⟪periodicWeakGrad w x, F x⟫_ℝ) -
          (∫ x in unitCube d, ⟪∇ ψ x, F x⟫_ℝ)| ≤ (τ / M₂) * M₂ := by
      have hbd := integral_diff_bilin_le (innerSL ℝ) hcγ hw_W1γ.memLp_grad hψg_Lγ hF_Lγ'' hF_Lγ''
      have hz : (eLpNorm (fun x ↦ F x - F x) (ENNReal.ofReal (Real.conjExponent γ))
          (torusMeasure d)).toReal = 0 := by
        rw [show (fun x ↦ F x - F x) = 0 from funext fun _ ↦ sub_self _,
          eLpNorm_zero, ENNReal.toReal_zero]
      have hdiff : (eLpNorm (fun x ↦ periodicWeakGrad w x - ∇ ψ x) (ENNReal.ofReal γ)
          (torusMeasure d)).toReal ≤ τ / M₂ := by
        have hlt : δ < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hconv₂ δ hδ hlt)
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        rw [show (fun x ↦ periodicWeakGrad w x - ∇ ψ x) =
            -(periodicMollify δ hδ (periodicWeakGrad w) - periodicWeakGrad w) from by
          funext x; dsimp [ψ]; rw [gradient_periodicMollify_eq hδ hw_W1γ.hasPeriodicWeakGrad]
          abel, eLpNorm_neg]
        exact h
      have hnorm : (eLpNorm F (ENNReal.ofReal (Real.conjExponent γ))
          (torusMeasure d)).toReal ≤ M₂ := by dsimp [M₂]; linarith
      rw [hz, mul_zero, add_zero] at hbd
      have ht1 : ‖innerSL ℝ (E := Euc d)‖ *
          (eLpNorm (fun x ↦ periodicWeakGrad w x - ∇ ψ x) (ENNReal.ofReal γ)
            (torusMeasure d)).toReal *
          (eLpNorm F (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal ≤
          1 * (τ / M₂) * M₂ :=
        mul_le_mul (mul_le_mul (opNorm_innerSL_le (Euc d)) hdiff ENNReal.toReal_nonneg zero_le_one)
          hnorm ENNReal.toReal_nonneg (by positivity)
      exact hbd.trans (ht1.trans (by ring_nf; exact le_rfl))
    rw [mul_div_cancel₀ _ (by positivity)] at hb1
    rw [div_mul_cancel₀ _ (by positivity)] at hb2
    have hL_le : |L| ≤ 2 * τ := by rw [hL_eq]; exact (abs_add_le _ _).trans (by linarith)
    dsimp [τ] at hL_le
    linarith [abs_pos.mpr hL0]
  have h1_int : Integrable (fun x ↦ (η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x -
      P.H x (periodicWeakGrad u x) (m x))) (torusMeasure d) := by
    refine (integrable_zero _ _ (torusMeasure d)).congr ?_
    filter_upwards [hHJ_zero] with x hx; simp [hx]
  have h2_int : Integrable (fun x ↦ w x * (m x - 1)) (torusMeasure d) := by
    have h2_int' := integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hm1_Lr hw_Lr'
    change Integrable (fun x ↦ (m x - 1) * w x) (torusMeasure d) at h2_int'
    simpa only [mul_comm (w _)] using h2_int'
  have h3_int := integrable_bilin_of_holder (innerSL ℝ) hcγ hw_W1γ.memLp_grad hF_Lγ'
  have h23_int : Integrable (fun x ↦ w x * (m x - 1) + ⟪periodicWeakGrad w x, F x⟫_ℝ)
      (torusMeasure d) := h2_int.add h3_int
  have hconc :
      ∫ x in unitCube d,
        ((η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x -
            P.H x (periodicWeakGrad u x) (m x)) +
         (v x - u_t x) * (m x - 1) +
         ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
           periodicWeakGrad (fun y ↦ P.a y * m y) x +
             m x • P.gradP x (periodicWeakGrad u x) (m x)⟫_ℝ) =
      (∫ x in unitCube d, (η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x -
          P.H x (periodicWeakGrad u x) (m x))) +
      (∫ x in unitCube d, (w x * (m x - 1) + ⟪periodicWeakGrad w x, F x⟫_ℝ)) := by
    change ∫ x, _ ∂torusMeasure d = (∫ x, _ ∂torusMeasure d) + (∫ x, _ ∂torusMeasure d)
    rw [← integral_add h1_int h23_int]
    refine integral_congr_ae ?_
    filter_upwards [(periodicWeakGrad_sub_ae_eq hv_W1γ hw.2.1)] with x hx
    simp only [w, F, hx, add_assoc]
  rw [hconc, h1_zero, hFP_val, add_zero]

private lemma integral_diff_bilin_le_two_mul {d : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f₁ f₀ : Euc d → E₁} {g₁ g₀ : Euc d → E₂}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) (torusMeasure d))
    (hf₀ : MemLp f₀ (ENNReal.ofReal p) (torusMeasure d))
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) (torusMeasure d))
    (hg₀ : MemLp g₀ (ENNReal.ofReal q) (torusMeasure d))
    {M eps : ℝ} (hB : ‖B‖ ≤ 1) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hdf : (eLpNorm (fun x ↦ f₁ x - f₀ x) (ENNReal.ofReal p) (torusMeasure d)).toReal ≤ eps)
    (hdg : (eLpNorm (fun x ↦ g₁ x - g₀ x) (ENNReal.ofReal q) (torusMeasure d)).toReal ≤ eps)
    (hbg : (eLpNorm g₁ (ENNReal.ofReal q) (torusMeasure d)).toReal ≤ M)
    (hbf : (eLpNorm f₀ (ENNReal.ofReal p) (torusMeasure d)).toReal ≤ M) :
    |(∫ x in unitCube d, B (f₁ x) (g₁ x)) - (∫ x in unitCube d, B (f₀ x) (g₀ x))| ≤
      2 * M * eps := by
  have hbd := integral_diff_bilin_le B hpq hf₁ hf₀ hg₁ hg₀
  have t1 : ‖B‖ * (eLpNorm (fun x ↦ f₁ x - f₀ x) (ENNReal.ofReal p) (torusMeasure d)).toReal *
      (eLpNorm g₁ (ENNReal.ofReal q) (torusMeasure d)).toReal ≤ 1 * eps * M :=
    mul_le_mul (mul_le_mul hB hdf ENNReal.toReal_nonneg zero_le_one)
      hbg ENNReal.toReal_nonneg (by positivity)
  have t2 : ‖B‖ * (eLpNorm f₀ (ENNReal.ofReal p) (torusMeasure d)).toReal *
      (eLpNorm (fun x ↦ g₁ x - g₀ x) (ENNReal.ofReal q) (torusMeasure d)).toReal ≤ 1 * M * eps :=
    mul_le_mul (mul_le_mul hB hbf ENNReal.toReal_nonneg zero_le_one)
      hdg ENNReal.toReal_nonneg (by positivity)
  exact hbd.trans (by linarith)

private lemma integral_add3 {d : ℕ} {f g h : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (hh : Integrable h (torusMeasure d)) :
    ∫ x in unitCube d, (f x + g x + h x) =
      (∫ x in unitCube d, f x) + (∫ x in unitCube d, g x) + (∫ x in unitCube d, h x) := by
  have hfg : Integrable (fun x ↦ f x + g x) (torusMeasure d) := hf.add hg
  change ∫ x, _ ∂torusMeasure d =
    (∫ x, _ ∂torusMeasure d) + (∫ x, _ ∂torusMeasure d) + (∫ x, _ ∂torusMeasure d)
  rw [integral_add hfg hh, integral_add hf hg]

theorem subtracted_var_ineq {d : ℕ} {P : StationaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u m_t u_t η v : Euc d → ℝ}
    (h1 : Assump2_1 r γ r₁ γ₁) (h2 : Assump2_2 m) (h4 : StatAssump24 P r γ r₁ γ₁ m u)
    (h9 : Assump29 d r γ) (h12 : StatAssump212 P r γ m u)
    (hstrong : IsStationaryStrongSol P r₁ γ₁ m u) (hw : IsStationaryWeakSol P r γ m_t u_t)
    (hη : MemPeriodicW1p (ENNReal.ofReal r₁) η) (hv : MemPeriodicW1p (ENNReal.ofReal γ₁) v)
    (hv2 : MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r)) v)
    (hcη : ∃ cη > 0, ∀ᵐ x ∂torusMeasure d, cη ≤ η x)
    (hnear : periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ m x - η x) +
        periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ u x - v x) ≤ Classical.choose h4) :
    0 ≤ ∫ x in unitCube d,
      ((η x - m_t x) * (u x - v x + P.a x * (periodicWeakLaplacian v x -
          periodicWeakLaplacian u x) -
          (P.H x (periodicWeakGrad v x) (η x) - P.H x (periodicWeakGrad u x) (m x))) +
       (v x - u_t x) * (η x - m x) +
       ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
         periodicWeakGrad (fun y ↦ P.a y * (η y - m y)) x +
           (η x • P.gradP x (periodicWeakGrad v x) (η x) -
             m x • P.gradP x (periodicWeakGrad u x) (m x))⟫_ℝ) := by
  have hr := h1.1.1; have hr1 := h1.1.2; have hγ := h1.2.1; have hγ1 := h1.2.2
  have _hη_mem := hη.memLp
  have hγ'lt := stat_conj_gamma_lt_r hr hγ h12.1.1
  have hγ'1 := one_lt_conjExponent hγ
  have hr'1 := one_lt_conjExponent hr
  have hcr := holderConjugate_conjExponent hr
  have hcγ := holderConjugate_conjExponent hγ
  have hr_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr.le
  have hr'_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.conjExponent r) := by
    simpa using ENNReal.ofReal_le_ofReal hr'1.le
  have hγ'_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.conjExponent γ) := by
    simpa using ENNReal.ofReal_le_ofReal hγ'1.le
  have h4_spec := Classical.choose_spec h4
  have hε₀ := h4_spec.1
  have h4_prop := h4_spec.2
  obtain ⟨hH_Lp, hDp_Lp, ηk, vk, hkm, hηk_lim, hvk_lim, hvk2_lim, hHk_lim, hDpk_lim⟩ :=
    h4_prop η v hη hv hnear hcη
  have hvk2_lim' := hvk2_lim hv2
  obtain ⟨hH_0, hDp_0, _⟩ := h4_prop m u hstrong.1 hstrong.2.1 (by
    rw [periodicW1pNorm_sub_self_eq_zero, periodicW1pNorm_sub_self_eq_zero, add_zero]
    exact hε₀.le) h2
  obtain ⟨hu_W2, _⟩ := stationary_strongSol_memPeriodicW2p h1 h2 h4 h9 hstrong
  obtain ⟨_, _, hCsob⟩ := exists_eLpNorm_conj_r_le_W1gamma hr hγ h9
  obtain ⟨Ca, hCa0, hCa⟩ := eLpNorm_periodicWeakGrad_mul_le (d := d) hγ'_le P.ha
  have hη_Lr : MemLp η (ENNReal.ofReal r) (torusMeasure d) :=
    (hη.mono_exponent (ENNReal.ofReal_le_ofReal hr1)).memLp
  have hm_Lr : MemLp m (ENNReal.ofReal r) (torusMeasure d) :=
    (hstrong.1.mono_exponent (ENNReal.ofReal_le_ofReal hr1)).memLp
  have hv_W1γ := hv.mono_exponent (ENNReal.ofReal_le_ofReal hγ1)
  have hη_W1γ' : MemPeriodicW1p (ENNReal.ofReal (Real.conjExponent γ)) η :=
    hη.mono_exponent (ENNReal.ofReal_le_ofReal (hγ'lt.le.trans hr1))
  have hm_W1γ' : MemPeriodicW1p (ENNReal.ofReal (Real.conjExponent γ)) m :=
    hstrong.1.mono_exponent (ENNReal.ofReal_le_ofReal (hγ'lt.le.trans hr1))
  let A0 : Euc d → ℝ := fun x ↦ η x - m_t x
  let B0 : Euc d → ℝ := fun x ↦
    -v x + P.a x * periodicWeakLaplacian v x - P.H x (periodicWeakGrad v x) (η x)
  let C0 : Euc d → ℝ := fun x ↦ v x - u_t x
  let D0 : Euc d → ℝ := fun x ↦ η x - 1
  let E0 : Euc d → Euc d := fun x ↦ periodicWeakGrad v x - periodicWeakGrad u_t x
  let G0 : Euc d → Euc d := fun x ↦
    periodicWeakGrad (fun y ↦ P.a y * η y) x + η x • P.gradP x (periodicWeakGrad v x) (η x)
  have hA0 : MemLp A0 (ENNReal.ofReal r) (torusMeasure d) := hη_Lr.sub hw.1
  have hB0 : MemLp B0 (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
    (hv2.memLp.neg.add (memLp_periodicContDiff_smul (P.ha.of_le bot_le)
      hv2.memLp_laplacian)).sub hH_Lp
  have hC0 : MemLp C0 (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
    (hCsob C0 (hv_W1γ.sub hw.2.1)).1
  have hD0 : MemLp D0 (ENNReal.ofReal r) (torusMeasure d) := hη_Lr.sub (memLp_const 1)
  have hE0 : MemLp E0 (ENNReal.ofReal γ) (torusMeasure d) :=
    hv_W1γ.memLp_grad.sub hw.2.1.memLp_grad
  have hG0 : MemLp G0 (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) :=
    (hη_W1γ'.contDiff_mul (P.ha.of_le (by simp))).memLp_grad.add hDp_Lp
  let mA := (eLpNorm A0 (ENNReal.ofReal r) (torusMeasure d)).toReal
  let mD := (eLpNorm D0 (ENNReal.ofReal r) (torusMeasure d)).toReal
  let mE := (eLpNorm E0 (ENNReal.ofReal γ) (torusMeasure d)).toReal
  let mB := (eLpNorm B0 (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal
  let mC := (eLpNorm C0 (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal
  let mG := (eLpNorm G0 (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)).toReal
  let L_weak : ℝ := ∫ x in unitCube d, (A0 x * B0 x + C0 x * D0 x + ⟪E0 x, G0 x⟫_ℝ)
  have hL_weak_nonneg : 0 ≤ L_weak := by
    by_contra hneg
    push Not at hneg
    let τ : ℝ := (-L_weak) / 2
    have hτ : 0 < τ := div_pos (neg_pos.mpr hneg) (by norm_num)
    obtain ⟨Ma, _, hMa⟩ := P.ha.bounded
    let M₁ := max mA (max mD (max mE (max mB (max mC mG)))) + 1
    let eps := min 1 (τ / (6 * (M₁ + 2)))
    have hM₁_ge1 : 1 ≤ M₁ := by
      have hmG : 0 ≤ mG := ENNReal.toReal_nonneg
      have hgm : mG ≤ max mA (max mD (max mE (max mB (max mC mG)))) :=
        le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_right mC mG))))
      dsimp [M₁]; linarith
    have heps : 0 < eps := by positivity
    have hMa0 : 0 ≤ Ma := by linarith [hMa 0, norm_nonneg (P.a 0)]
    have hrad1 : 0 < min eps (eps / (2 * (Ca + 1))) := by positivity
    have e1 : ∀ᶠ k in atTop,
        periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ ηk k x - η x) <
          min eps (eps / (2 * (Ca + 1))) :=
      (hηk_lim.eventually (Metric.ball_mem_nhds 0 hrad1)).mono fun k hk ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (periodicW1pNorm_nonneg _ _ _)] at hk
    have e2 : ∀ᶠ k in atTop,
        periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ vk k x - v x) < eps :=
      (hvk_lim.eventually (Metric.ball_mem_nhds 0 heps)).mono fun k hk ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (periodicW1pNorm_nonneg _ _ _)] at hk
    have hrad3 : 0 < min eps (eps / (2 * (1 + Ma * (d : ℝ) + 1))) := by positivity
    have e3 : ∀ᶠ k in atTop,
        periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r)) (fun x ↦ vk k x - v x) <
          min eps (eps / (2 * (1 + Ma * (d : ℝ) + 1))) :=
      (hvk2_lim'.eventually (Metric.ball_mem_nhds 0 hrad3)).mono fun k hk ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (periodicW2pNorm_nonneg _ _ _)] at hk
    have e4 : ∀ᶠ k in atTop,
        eLpNorm (fun x ↦ P.H x (∇ (vk k) x) (ηk k x) - P.H x (periodicWeakGrad v x) (η x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) < ENNReal.ofReal (eps / 2) :=
      hHk_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos heps)))
    have e5 : ∀ᶠ k in atTop,
        eLpNorm (fun x ↦ ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
            η x • P.gradP x (periodicWeakGrad v x) (η x))
          (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) < ENNReal.ofReal (eps / 2) :=
      hDpk_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos heps)))
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
    let Ak : Euc d → ℝ := fun x ↦ ηk k x - m_t x
    let Bk : Euc d → ℝ := fun x ↦ -vk k x + P.a x * Δ (vk k) x - P.H x (∇ (vk k) x) (ηk k x)
    let Ck : Euc d → ℝ := fun x ↦ vk k x - u_t x
    let Dk : Euc d → ℝ := fun x ↦ ηk k x - 1
    let Ek : Euc d → Euc d := fun x ↦ ∇ (vk k) x - periodicWeakGrad u_t x
    let Gk : Euc d → Euc d := fun x ↦
      ∇ (fun y ↦ P.a y * ηk k y) x + ηk k x • P.gradP x (∇ (vk k) x) (ηk k x)
    have hηk_mem : ∀ x, ηk k x ∈ P.E.set := fun x ↦ by
      have := (hkm k).2.1 x; cases P.E <;> [exact this; exact this.le]
    have hwk := weak_ineq_smooth hr hγ hw (hkm k).1 hηk_mem (hkm k).2.2
    have hvk_W2 : MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r)) (vk k) :=
      ((hkm k).2.2.of_le (by simp)).memPeriodicW2p
    have hvk_2 : IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) (vk k) := (hkm k).2.2.of_le (by simp)
    have hvk_lap : IsPeriodicContDiff 0 (Δ (vk k)) := hvk_2.laplacian_periodic
    have hAk : MemLp Ak (ENNReal.ofReal r) (torusMeasure d) :=
      (((hkm k).1.of_le bot_le).memLp (ENNReal.ofReal r)).sub hw.1
    have hBk : MemLp Bk (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
      ((((hkm k).2.2.of_le bot_le).memLp _).neg.add (memLp_periodicContDiff_smul
        (P.ha.of_le bot_le) (hvk_lap.memLp _))).sub
        ((P.isPeriodicContDiff_comp_H ((hkm k).1.of_le (by simp)) hηk_mem
          ((hkm k).2.2.of_le (by simp))).memLp _)
    have hCk : MemLp Ck (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
      have heq : Ck = fun x ↦ (vk k x - v x) + C0 x := funext fun x ↦ by dsimp [Ck, C0]; ring
      rw [heq]; exact (hvk_W2.sub hv2).memLp.add hC0
    have hDk : MemLp Dk (ENNReal.ofReal r) (torusMeasure d) :=
      (((hkm k).1.of_le bot_le).memLp (ENNReal.ofReal r)).sub (memLp_const 1)
    have hEk : MemLp Ek (ENNReal.ofReal γ) (torusMeasure d) :=
      (((hkm k).2.2.of_le (by simp)).gradient_of_one.memLp
        (ENNReal.ofReal γ)).sub hw.2.1.memLp_grad
    have hGk : MemLp Gk (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) :=
      ((P.ha.mul ((hkm k).1.of_le (by simp))).of_le (by simp) |>.gradient_of_one |>.memLp _).add
        ((P.isPeriodicContDiff_comp_mul_gradP ((hkm k).1.of_le (by simp)) hηk_mem
          ((hkm k).2.2.of_le (by simp))).of_le bot_le |>.memLp _)
    have hη_diff : (eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal r) (torusMeasure d)).toReal ≤
        eps := by
      have hm_diff := (((hkm k).1.of_le bot_le).memLp (ENNReal.ofReal r₁)).sub hη.memLp
      have hm := ENNReal.toReal_mono hm_diff.eLpNorm_lt_top.ne
        (eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal hr1)
          hm_diff.aestronglyMeasurable)
      have hm_w1 : (eLpNorm (fun x ↦ ηk k x - η x) (ENNReal.ofReal r₁) (torusMeasure d)).toReal ≤
          periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ ηk k x - η x) := by
        rw [periodicW1pNorm_def]
        exact le_add_of_nonneg_right ENNReal.toReal_nonneg
      exact ((hm.trans hm_w1).trans hk1.le).trans (min_le_left _ _)
    have hAd : (eLpNorm (fun x ↦ Ak x - A0 x) (ENNReal.ofReal r) (torusMeasure d)).toReal ≤
        eps := by
      simpa only [show (fun x ↦ Ak x - A0 x) = fun x ↦ ηk k x - η x from funext fun _ ↦ by
        dsimp [Ak, A0]; ring] using hη_diff
    have hDd : (eLpNorm (fun x ↦ Dk x - D0 x) (ENNReal.ofReal r) (torusMeasure d)).toReal ≤
        eps := by
      simpa only [show (fun x ↦ Dk x - D0 x) = fun x ↦ ηk k x - η x from funext fun _ ↦ by
        dsimp [Dk, D0]; ring] using hη_diff
    have hCd : (eLpNorm (fun x ↦ Ck x - C0 x) (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ eps := by
      have heq : (fun x ↦ Ck x - C0 x) = fun x ↦ vk k x - v x := funext fun _ ↦ by
        dsimp [Ck, C0]; ring
      rw [heq]
      exact (show (eLpNorm (fun x ↦ vk k x - v x) (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r))
          (fun x ↦ vk k x - v x) by
        rw [periodicW2pNorm_def, periodicW1pNorm_def]
        linarith [ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakGrad (fun x ↦ vk k x - v x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)),
          ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakHessian (fun x ↦ vk k x - v x))
            (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d))]).trans
        (hk3.le.trans (min_le_left _ _))
    have hEd : (eLpNorm (fun x ↦ Ek x - E0 x) (ENNReal.ofReal γ) (torusMeasure d)).toReal ≤
        eps := by
      have hvk_w1 : MemPeriodicW1p (ENNReal.ofReal γ₁) (vk k) :=
        ((hkm k).2.2.of_le (by simp)).memPeriodicW1p _
      have hae : (fun x ↦ Ek x - E0 x) =ᵐ[torusMeasure d]
          periodicWeakGrad (fun x ↦ vk k x - v x) := by
        filter_upwards [((hkm k).2.2.of_le (by simp)).periodicWeakGrad_ae_eq,
          periodicWeakGrad_sub_ae_eq hvk_w1 hv] with x h1x h2x
        dsimp [Ek, E0]; rw [h2x, ← h1x]; abel
      rw [eLpNorm_congr_ae hae]
      have hmono := ENNReal.toReal_mono (hvk_w1.sub hv).memLp_grad.eLpNorm_lt_top.ne
        (eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal hγ1)
          (hvk_w1.sub hv).memLp_grad.aestronglyMeasurable)
      have hmono_w1 : (eLpNorm (periodicWeakGrad (fun x ↦ vk k x - v x)) (ENNReal.ofReal γ₁)
          (torusMeasure d)).toReal ≤
          periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ vk k x - v x) := by
        rw [periodicW1pNorm_def]
        exact le_add_of_nonneg_left ENNReal.toReal_nonneg
      exact (hmono.trans hmono_w1).trans hk2.le
    have hBd : (eLpNorm (fun x ↦ Bk x - B0 x) (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ eps := by
      have hdiff_W2 := hvk_W2.sub hv2
      have hlap_ae : (fun x ↦ Δ (vk k) x - periodicWeakLaplacian v x) =ᵐ[torusMeasure d]
          periodicWeakLaplacian (fun x ↦ vk k x - v x) :=
        (Filter.EventuallyEq.sub (isPeriodicContDiff_periodicWeakLaplacian_ae_eq
          ((hkm k).2.2.of_le (by simp))).symm EventuallyEq.rfl).trans
          (periodicWeakLaplacian_sub_ae_eq hvk_W2 hv2).symm
      have hsplit : (fun x ↦ Bk x - B0 x) = fun x ↦
          (-(vk k x - v x)) + P.a x * (Δ (vk k) x - periodicWeakLaplacian v x) -
            (P.H x (∇ (vk k) x) (ηk k x) - P.H x (periodicWeakGrad v x) (η x)) := funext fun x ↦ by
        dsimp [Bk, B0]; ring
      rw [hsplit]
      have m1 : MemLp (fun x ↦ -(vk k x - v x)) (ENNReal.ofReal (Real.conjExponent r))
          (torusMeasure d) := hdiff_W2.memLp.neg
      have m2a : MemLp (fun x ↦ P.a x * Δ (vk k) x)
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
        simpa only [smul_eq_mul] using memLp_periodicContDiff_smul (P.ha.of_le bot_le)
          (hvk_lap.memLp _)
      have m2b : MemLp (fun x ↦ P.a x * periodicWeakLaplacian v x)
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
        simpa only [smul_eq_mul] using memLp_periodicContDiff_smul (P.ha.of_le bot_le)
          hv2.memLp_laplacian
      have m2' : MemLp (fun x ↦ P.a x * Δ (vk k) x - P.a x * periodicWeakLaplacian v x)
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := m2a.sub m2b
      have m2 : MemLp (fun x ↦ P.a x * (Δ (vk k) x - periodicWeakLaplacian v x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
        simpa only [mul_sub] using m2'
      have m3 : MemLp (fun x ↦ P.H x (∇ (vk k) x) (ηk k x) -
          P.H x (periodicWeakGrad v x) (η x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
        ((P.isPeriodicContDiff_comp_H ((hkm k).1.of_le (by simp)) hηk_mem
          ((hkm k).2.2.of_le (by simp))).memLp (ENNReal.ofReal (Real.conjExponent r))).sub hH_Lp
      have ht := (eLpNorm_toReal_add_le hr'_le (m1.add m2) m3.neg).trans
        (add_le_add (eLpNorm_toReal_add_le hr'_le m1 m2) (by rw [eLpNorm_neg]))
      have hm1_r : (eLpNorm (fun x ↦ -(vk k x - v x)) (ENNReal.ofReal (Real.conjExponent r))
          (torusMeasure d)).toReal ≤
          periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r)) (fun x ↦ vk k x - v x) := by
        change (eLpNorm (-(fun x ↦ vk k x - v x)) (ENNReal.ofReal (Real.conjExponent r))
          (torusMeasure d)).toReal ≤ _
        rw [eLpNorm_neg, periodicW2pNorm_def, periodicW1pNorm_def]
        linarith [ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakGrad (fun x ↦ vk k x - v x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)),
          ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakHessian (fun x ↦ vk k x - v x))
            (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d))]
      have hm2_r : (eLpNorm (fun x ↦ P.a x * (Δ (vk k) x - periodicWeakLaplacian v x))
          (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal ≤
          Ma * (d : ℝ) *
            periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r)) (fun x ↦ vk k x - v x) := by
        have hmul_meas : AEStronglyMeasurable (fun x ↦
            P.a x * periodicWeakLaplacian (fun x ↦ vk k x - v x) x) (torusMeasure d) :=
          (memLp_periodicContDiff_smul (P.ha.of_le bot_le)
            hdiff_W2.memLp_laplacian).aestronglyMeasurable
        have ha_lap_ae : (fun x ↦ P.a x * (Δ (vk k) x - periodicWeakLaplacian v x))
            =ᵐ[torusMeasure d]
            fun x ↦ P.a x * periodicWeakLaplacian (fun x ↦ vk k x - v x) x := by
          filter_upwards [hlap_ae] with x hx; simp only [hx]
        have hp_le : eLpNorm (fun x ↦ P.a x * (Δ (vk k) x - periodicWeakLaplacian v x))
            (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ≤
            ENNReal.ofReal Ma * eLpNorm (periodicWeakLaplacian (fun x ↦ vk k x - v x))
              (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) := by
          rw [eLpNorm_congr_ae ha_lap_ae]
          calc eLpNorm (fun x ↦ P.a x * periodicWeakLaplacian (fun x ↦ vk k x - v x) x) _ _
              ≤ eLpNorm (fun x ↦ Ma * periodicWeakLaplacian (fun x ↦ vk k x - v x) x) _ _ :=
                eLpNorm_mono hmul_meas fun x ↦ by
                  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hMa0] using
                    mul_le_mul_of_nonneg_right (hMa x) (abs_nonneg _)
            _ = ENNReal.ofReal Ma * eLpNorm (periodicWeakLaplacian (fun x ↦ vk k x - v x)) _ _ := by
                rw [show (fun x ↦ Ma * periodicWeakLaplacian (fun x ↦ vk k x - v x) x) =
                  Ma • periodicWeakLaplacian (fun x ↦ vk k x - v x) from rfl,
                  eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMa0]
        have hr_m := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          hdiff_W2.memLp_laplacian.eLpNorm_lt_top.ne) hp_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMa0] at hr_m
        have hlap := eLpNorm_periodicWeakLaplacian_le_hessian hr'_le hdiff_W2
        have hw2h : (eLpNorm (periodicWeakHessian (fun x ↦ vk k x - v x))
            (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal ≤
            periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r)) (fun x ↦ vk k x - v x) := by
          rw [periodicW2pNorm_def]
          linarith [periodicW1pNorm_nonneg d (ENNReal.ofReal (Real.conjExponent r))
            (fun x ↦ vk k x - v x)]
        calc _ ≤ Ma * ((d : ℝ) * (eLpNorm (periodicWeakHessian (fun x ↦ vk k x - v x))
              (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal) :=
              hr_m.trans (mul_le_mul_of_nonneg_left hlap hMa0)
          _ ≤ Ma * ((d : ℝ) * periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r))
                (fun x ↦ vk k x - v x)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2h (by positivity)) hMa0
          _ = _ := by ring
      have hm3_r : (eLpNorm (fun x ↦ P.H x (∇ (vk k) x) (ηk k x) -
          P.H x (periodicWeakGrad v x) (η x)) (ENNReal.ofReal (Real.conjExponent r))
          (torusMeasure d)).toReal ≤ eps / 2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk4.le
        rwa [ENNReal.toReal_ofReal (half_pos heps).le] at h
      have h12_bd : (1 + Ma * (d : ℝ)) *
          periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r)) (fun x ↦ vk k x - v x) ≤
          eps / 2 := by
        have hle := mul_le_mul (by linarith : (1 + Ma * (d : ℝ)) ≤ 1 + Ma * (d : ℝ) + 1)
          (hk3.le.trans (min_le_right _ _)) (periodicW2pNorm_nonneg _ _ _) (by positivity)
        have hden : 1 + Ma * (d : ℝ) + 1 ≠ 0 := by positivity
        calc _ ≤ (1 + Ma * (d : ℝ) + 1) * (eps / (2 * (1 + Ma * (d : ℝ) + 1))) := hle
          _ = eps / 2 := by field_simp
      change (eLpNorm (fun x ↦ (-(vk k x - v x)) +
          P.a x * (Δ (vk k) x - periodicWeakLaplacian v x) +
          -(P.H x (∇ (vk k) x) (ηk k x) - P.H x (periodicWeakGrad v x) (η x)))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal ≤ _
      exact ht.trans (by linarith)
    have hGd : (eLpNorm (fun x ↦ Gk x - G0 x) (ENNReal.ofReal (Real.conjExponent γ))
        (torusMeasure d)).toReal ≤ eps := by
      have hae : (fun x ↦ ∇ (fun y ↦ P.a y * ηk k y) x -
          periodicWeakGrad (fun y ↦ P.a y * η y) x) =ᵐ[torusMeasure d]
          periodicWeakGrad (fun y ↦ P.a y * (ηk k y - η y)) := by
        have hsm1 := ((P.ha.mul ((hkm k).1.of_le (by simp))).of_le (by simp)).periodicWeakGrad_ae_eq
        have hsm2 := periodicWeakGrad_sub_ae_eq
          (((P.ha.mul ((hkm k).1.of_le (by simp))).of_le (by simp)).memPeriodicW1p
            (ENNReal.ofReal (Real.conjExponent γ)))
          (hη_W1γ'.contDiff_mul (P.ha.of_le (by simp)))
        filter_upwards [hsm1, hsm2] with x hx1 hx2
        rw [show (fun y ↦ P.a y * (ηk k y - η y)) = fun y ↦ P.a y * ηk k y - P.a y * η y from
          funext fun _ ↦ mul_sub _ _ _, hx2, ← hx1]
      have m1 : MemLp (fun x ↦ ∇ (fun y ↦ P.a y * ηk k y) x -
          periodicWeakGrad (fun y ↦ P.a y * η y) x) (ENNReal.ofReal (Real.conjExponent γ))
          (torusMeasure d) :=
        (((P.ha.mul ((hkm k).1.of_le (by simp))).of_le (by simp)).gradient_of_one.memLp
          (ENNReal.ofReal (Real.conjExponent γ))).sub (hη_W1γ'.contDiff_mul
          (P.ha.of_le (by simp))).memLp_grad
      have m2 : MemLp (fun x ↦ ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
          η x • P.gradP x (periodicWeakGrad v x) (η x)) (ENNReal.ofReal (Real.conjExponent γ))
          (torusMeasure d) :=
        ((P.isPeriodicContDiff_comp_mul_gradP ((hkm k).1.of_le (by simp)) hηk_mem
          ((hkm k).2.2.of_le (by simp))).of_le bot_le |>.memLp _).sub hDp_Lp
      have hsplit : (fun x ↦ Gk x - G0 x) = fun x ↦
          (∇ (fun y ↦ P.a y * ηk k y) x - periodicWeakGrad (fun y ↦ P.a y * η y) x) +
            (ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
              η x • P.gradP x (periodicWeakGrad v x) (η x)) := funext fun x ↦ by
        dsimp [Gk, G0]; rw [add_sub_add_comm]
      rw [hsplit]
      have ht := eLpNorm_toReal_add_le hγ'_le m1 m2
      have hm1_r : (eLpNorm (fun x ↦ ∇ (fun y ↦ P.a y * ηk k y) x -
          periodicWeakGrad (fun y ↦ P.a y * η y) x) (ENNReal.ofReal (Real.conjExponent γ))
          (torusMeasure d)).toReal ≤ eps / 2 := by
        rw [eLpNorm_congr_ae hae]
        have hdiff_w1 := (((hkm k).1.of_le (by simp)).memPeriodicW1p (ENNReal.ofReal r₁)).sub hη
        have hmono_w1 : periodicW1pNorm d (ENNReal.ofReal (Real.conjExponent γ))
            (fun x ↦ ηk k x - η x) ≤
            periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ ηk k x - η x) := by
          rw [periodicW1pNorm_def, periodicW1pNorm_def]
          exact add_le_add (ENNReal.toReal_mono hdiff_w1.memLp.eLpNorm_lt_top.ne
            (eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal (hγ'lt.le.trans hr1))
              hdiff_w1.memLp.aestronglyMeasurable))
            (ENNReal.toReal_mono hdiff_w1.memLp_grad.eLpNorm_lt_top.ne
              (eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal (hγ'lt.le.trans hr1))
                hdiff_w1.memLp_grad.aestronglyMeasurable))
        have h1 := hCa (hdiff_w1.mono_exponent (ENNReal.ofReal_le_ofReal (hγ'lt.le.trans hr1)))
        have hden : Ca + 1 ≠ 0 := by positivity
        exact (h1.trans (mul_le_mul_of_nonneg_left (hmono_w1.trans (hk1.le.trans
          (min_le_right _ _))) hCa0)).trans (by
            calc Ca * (eps / (2 * (Ca + 1))) ≤ (Ca + 1) * (eps / (2 * (Ca + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg heps.le (by positivity))
              _ = eps / 2 := by field_simp)
      have hm2_r : (eLpNorm (fun x ↦ ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
          η x • P.gradP x (periodicWeakGrad v x) (η x)) (ENNReal.ofReal (Real.conjExponent γ))
          (torusMeasure d)).toReal ≤ eps / 2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk5.le
        rwa [ENNReal.toReal_ofReal (half_pos heps).le] at h
      linarith
    have hm_le : mA ≤ M₁ - 1 ∧ mD ≤ M₁ - 1 ∧ mE ≤ M₁ - 1 ∧ mB ≤ M₁ - 1 ∧
        mC ≤ M₁ - 1 ∧ mG ≤ M₁ - 1 := by
      dsimp [M₁]; rw [add_sub_cancel_right]
      refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))),
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))),
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))⟩
    have heps_le1 : eps ≤ 1 := min_le_left 1 (τ / (6 * (M₁ + 2)))
    have hb_Bk : (eLpNorm Bk (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ M₁ :=
      (eLpNorm_toReal_tri_le hr'_le hBk hB0).trans (by change _ + mB ≤ M₁; linarith [hm_le.2.2.2.1])
    have hb_Dk : (eLpNorm Dk (ENNReal.ofReal r) (torusMeasure d)).toReal ≤ M₁ :=
      (eLpNorm_toReal_tri_le hr_le hDk hD0).trans (by change _ + mD ≤ M₁; linarith [hm_le.2.1])
    have hb_Gk : (eLpNorm Gk (ENNReal.ofReal (Real.conjExponent γ))
        (torusMeasure d)).toReal ≤ M₁ :=
      (eLpNorm_toReal_tri_le hγ'_le hGk hG0).trans (by
        change _ + mG ≤ M₁; linarith [hm_le.2.2.2.2.2])
    have hb_A0 : (eLpNorm A0 (ENNReal.ofReal r) (torusMeasure d)).toReal ≤ M₁ := by
      change mA ≤ M₁; linarith [hm_le.1]
    have hb_C0 : (eLpNorm C0 (ENNReal.ofReal (Real.conjExponent r))
        (torusMeasure d)).toReal ≤ M₁ := by change mC ≤ M₁; linarith [hm_le.2.2.2.2.1]
    have hb_E0 : (eLpNorm E0 (ENNReal.ofReal γ) (torusMeasure d)).toReal ≤ M₁ := by
      change mE ≤ M₁; linarith [hm_le.2.2.1]
    have hmul_le : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have hin_le : ‖innerSL ℝ (E := Euc d)‖ ≤ 1 := opNorm_innerSL_le (Euc d)
    have hM₁0 : 0 ≤ M₁ := by linarith
    have h1_abs := integral_diff_bilin_le_two_mul (ContinuousLinearMap.mul ℝ ℝ) hcr
      hAk hA0 hBk hB0 hmul_le heps.le hM₁0 hAd hBd hb_Bk hb_A0
    have h2_abs := integral_diff_bilin_le_two_mul (ContinuousLinearMap.mul ℝ ℝ) hcr.symm
      hCk hC0 hDk hD0 hmul_le heps.le hM₁0 hCd hDd hb_Dk hb_C0
    have h3_abs := integral_diff_bilin_le_two_mul (innerSL ℝ) hcγ
      hEk hE0 hGk hG0 hin_le heps.le hM₁0 hEd hGd hb_Gk hb_E0
    change |(∫ x in unitCube d, Ak x * Bk x) - (∫ x in unitCube d, A0 x * B0 x)| ≤ _ at h1_abs
    change |(∫ x in unitCube d, Ck x * Dk x) - (∫ x in unitCube d, C0 x * D0 x)| ≤ _ at h2_abs
    change |(∫ x in unitCube d, ⟪Ek x, Gk x⟫_ℝ) - (∫ x in unitCube d, ⟪E0 x, G0 x⟫_ℝ)| ≤
      _ at h3_abs
    have hsplit_k : ∫ x in unitCube d, (Ak x * Bk x + Ck x * Dk x + ⟪Ek x, Gk x⟫_ℝ) =
        (∫ x in unitCube d, Ak x * Bk x) + (∫ x in unitCube d, Ck x * Dk x) +
          (∫ x in unitCube d, ⟪Ek x, Gk x⟫_ℝ) := integral_add3
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hAk hBk)
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr.symm hCk hDk)
      (integrable_bilin_of_holder (innerSL ℝ) hcγ hEk hGk)
    have hsplit_0 : L_weak = (∫ x in unitCube d, A0 x * B0 x) +
        (∫ x in unitCube d, C0 x * D0 x) + (∫ x in unitCube d, ⟪E0 x, G0 x⟫_ℝ) := integral_add3
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hA0 hB0)
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr.symm hC0 hD0)
      (integrable_bilin_of_holder (innerSL ℝ) hcγ hE0 hG0)
    have h6 : 6 * M₁ * eps ≤ τ := by
      have hden : M₁ + 2 ≠ 0 := by positivity
      calc 6 * M₁ * eps ≤ 6 * (M₁ + 2) * (τ / (6 * (M₁ + 2))) :=
            mul_le_mul (by linarith) (min_le_right 1 _) heps.le (by positivity)
        _ = τ := by field_simp
    have hτ_eq : 2 * τ = -L_weak := by dsimp [τ]; ring
    have hsum2 : 2 * M₁ * eps + 2 * M₁ * eps + 2 * M₁ * eps = 6 * M₁ * eps := by ring
    have hwk' : 0 ≤ ∫ x in unitCube d, (Ak x * Bk x + Ck x * Dk x + ⟪Ek x, Gk x⟫_ℝ) := hwk
    linarith [abs_le.mp h1_abs, abs_le.mp h2_abs, abs_le.mp h3_abs]
  have hst := strong_eq_extended h1 h2 h4 h9 h12 hstrong hw hη hv
  have hst_B0 : MemLp (fun x ↦ -u x + P.a x * periodicWeakLaplacian u x -
      P.H x (periodicWeakGrad u x) (m x)) (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) :=
    (hu_W2.memLp.neg.add (memLp_periodicContDiff_smul (P.ha.of_le bot_le)
      hu_W2.memLp_laplacian)).sub hH_0
  have hst_D0 : MemLp (fun x ↦ m x - 1) (ENNReal.ofReal r) (torusMeasure d) :=
    hm_Lr.sub (memLp_const 1)
  have hst_G0 : MemLp (fun x ↦ periodicWeakGrad (fun y ↦ P.a y * m y) x +
      m x • P.gradP x (periodicWeakGrad u x) (m x)) (ENNReal.ofReal (Real.conjExponent γ))
      (torusMeasure d) := (hm_W1γ'.contDiff_mul (P.ha.of_le (by simp))).memLp_grad.add hDp_0
  have hi_weak : Integrable (fun x ↦ A0 x * B0 x + C0 x * D0 x + ⟪E0 x, G0 x⟫_ℝ)
      (torusMeasure d) :=
    ((integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hA0 hB0).add
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr.symm hC0 hD0)).add
      (integrable_bilin_of_holder (innerSL ℝ) hcγ hE0 hG0)
  have hi_strong : Integrable (fun x ↦ (η x - m_t x) * (-u x + P.a x * periodicWeakLaplacian u x -
        P.H x (periodicWeakGrad u x) (m x)) + (v x - u_t x) * (m x - 1) +
      ⟪periodicWeakGrad v x - periodicWeakGrad u_t x, periodicWeakGrad (fun y ↦ P.a y * m y) x +
        m x • P.gradP x (periodicWeakGrad u x) (m x)⟫_ℝ) (torusMeasure d) :=
    ((integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr hA0 hst_B0).add
      (integrable_bilin_of_holder (ContinuousLinearMap.mul ℝ ℝ) hcr.symm hC0 hst_D0)).add
      (integrable_bilin_of_holder (innerSL ℝ) hcγ hE0 hst_G0)
  have hsub_eq : L_weak - 0 = ∫ x in unitCube d,
      ((η x - m_t x) * (u x - v x + P.a x * (periodicWeakLaplacian v x -
          periodicWeakLaplacian u x) -
          (P.H x (periodicWeakGrad v x) (η x) - P.H x (periodicWeakGrad u x) (m x))) +
       (v x - u_t x) * (η x - m x) +
       ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
         periodicWeakGrad (fun y ↦ P.a y * (η y - m y)) x +
           (η x • P.gradP x (periodicWeakGrad v x) (η x) -
             m x • P.gradP x (periodicWeakGrad u x) (m x))⟫_ℝ) := by
    conv_lhs => rw [← hst]
    change (∫ x, _ ∂torusMeasure d) - (∫ x, _ ∂torusMeasure d) = ∫ x, _ ∂torusMeasure d
    rw [← integral_sub hi_weak hi_strong]
    refine integral_congr_ae ?_
    have hgrad_am : periodicWeakGrad (fun y ↦ P.a y * (η y - m y)) =ᵐ[torusMeasure d] fun y ↦
        periodicWeakGrad (fun z ↦ P.a z * η z) y - periodicWeakGrad (fun z ↦ P.a z * m z) y := by
      have h1a := hη_W1γ'.contDiff_mul (P.ha.of_le (by simp))
      have h2a := hm_W1γ'.contDiff_mul (P.ha.of_le (by simp))
      simpa only [show (fun y ↦ P.a y * (η y - m y)) = fun y ↦ P.a y * η y - P.a y * m y from
        funext fun _ ↦ mul_sub _ _ _] using periodicWeakGrad_sub_ae_eq h1a h2a
    filter_upwards [hgrad_am] with x hx
    dsimp [A0, B0, C0, D0, E0, G0]
    have hinner : ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
          periodicWeakGrad (fun y ↦ P.a y * η y) x +
            η x • P.gradP x (periodicWeakGrad v x) (η x)⟫_ℝ -
        ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
          periodicWeakGrad (fun y ↦ P.a y * m y) x +
            m x • P.gradP x (periodicWeakGrad u x) (m x)⟫_ℝ =
        ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
          periodicWeakGrad (fun y ↦ P.a y * (η y - m y)) x +
            (η x • P.gradP x (periodicWeakGrad v x) (η x) -
              m x • P.gradP x (periodicWeakGrad u x) (m x))⟫_ℝ := by
      rw [hx, ← inner_sub_right, add_sub_add_comm]
    rw [add_sub_add_comm, hinner]; ring
  linarith

end StationaryStep1

end Papers.arxiv_2604_00681
