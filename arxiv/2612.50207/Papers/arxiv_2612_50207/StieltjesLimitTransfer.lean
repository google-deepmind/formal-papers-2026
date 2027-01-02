/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StieltjesContinuation
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-! # Finite tests for continuation of bounded spectral sums -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter Metric Topology

/-- Finitely many comparisons above one control a bounded linear functional of an analytic kernel. -/
theorem finite_tests_of_analytic_kernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → E} {f : ℝ → ℝ} {b e t M ε : ℝ}
    (hK : AnalyticOnNhd ℝ K (Ioi b)) (hf : AnalyticOnNhd ℝ f (Ioi e))
    (htb : b < t) (hte : e < t) (hε : 0 < ε) :
    ∃ U : Finset ({s : ℝ // 1 < s} × {η : ℝ // 0 < η}),
      ∀ L : StrongDual ℝ E, ‖L‖ ≤ M →
        (∀ z ∈ U, dist (L (K z.1.val)) (f z.1.val) < z.2.val) →
        dist (L (K t)) (f t) < ε := by
  classical
  let ball : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) M
  let bad := ball ∩ {L : WeakDual ℝ E | ε ≤ dist (L (K t)) (f t)}
  have hc : IsCompact bad := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) M).inter_right
    (isClosed_le continuous_const ((WeakDual.continuous_eval continuous_id (K t)).dist continuous_const))
  let U (z : {s : ℝ // 1 < s} × {η : ℝ // 0 < η}) :=
    {L : WeakDual ℝ E | z.2.val < dist (L (K z.1.val)) (f z.1.val)}
  have hu (z) : IsOpen (U z) := isOpen_lt continuous_const
    ((WeakDual.continuous_eval continuous_id (K z.1.val)).dist continuous_const)
  have hcover : bad ⊆ ⋃ z, U z := by
    intro L hL
    have hdis : ∃ s : ℝ, 1 < s ∧ L (K s) ≠ f s := by
      by_contra! h
      let a := max 1 (max b e) + 1
      have ha₁ : 1 < a := lt_of_le_of_lt (le_max_left ..) (lt_add_one _)
      have ha₂ : max b e < a := lt_of_le_of_lt (le_max_right ..) (lt_add_one _)
      have hleft : AnalyticOnNhd ℝ (fun s ↦ L (K s)) (Ioi (max b e)) := by
        intro s hs
        exact (L.toStrongDual.analyticAt _).comp (hK _ (lt_of_le_of_lt (le_max_left ..) hs))
      have hright : AnalyticOnNhd ℝ f (Ioi (max b e)) :=
        fun s hs ↦ hf s (lt_of_le_of_lt (le_max_right ..) hs)
      have heq := hleft.eqOn_of_preconnected_of_eventuallyEq hright isPreconnected_Ioi ha₂
        ((lt_mem_nhds ha₁).mono fun s hs ↦ h s hs)
      have hbad : ε ≤ dist (L (K t)) (f t) := hL.2
      have het : L (K t) = f t := heq (show t ∈ Ioi (max b e) from max_lt htb hte)
      rw [het, dist_self] at hbad
      exact (not_le_of_gt hε) hbad
    obtain ⟨s, hs, hne⟩ := hdis
    have hd := dist_pos.mpr hne
    exact mem_iUnion.mpr ⟨(⟨s,hs⟩, ⟨_,half_pos hd⟩), half_lt_self hd⟩
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover U hu hcover
  refine ⟨S, ?_⟩
  intro L hM htest
  by_contra! h
  have hb : L.toWeakDual ∈ ball := by
    simpa [ball, Metric.mem_closedBall] using hM
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hS (show L.toWeakDual ∈ bad from ⟨hb,h⟩))
  obtain ⟨hzS, hfail⟩ := mem_iUnion.mp hz
  exact (lt_asymm (htest z hzS)) hfail

private theorem sum_evaluations_norm_le {A J : Type*} [TopologicalSpace A] [CompactSpace A]
    [Fintype J] (d : J → A) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ‖∑ j, w j • (ContinuousMap.evalCLM ℝ (d j) : StrongDual ℝ C(A, ℝ))‖ ≤ ∑ j, w j := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦ hw j)
  intro g
  simp only [sum_apply, smul_apply,
    ContinuousMap.evalCLM_apply, smul_eq_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hw j)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (hw j)

/-- On a fixed interval above the sample roots, agreement at finitely many
shifts above one controls the error at a prescribed shift. The tests and
tolerances depend only on the target, confinement interval, mass bound, and
requested accuracy, and apply to every finite sample size. -/
theorem finite_spectral_trace_tests {b e t M ε : ℝ} {f : ℝ → ℝ}
    (hb : b < 1) (htb : b < t) (hte : e < t) (hf : AnalyticOnNhd ℝ f (Ioi e))
    (hε : 0 < ε) :
    ∃ U : Finset ({s : ℝ // 1 < s} × {η : ℝ // 0 < η}),
      ∀ {J : Type} [Fintype J] (d w : J → ℝ), (∀ j, d j ∈ Icc (-1) b) →
        (∀ j, 0 ≤ w j) → (∑ j, w j) ≤ M →
        (∀ z ∈ U, dist (∑ j, w j / (z.1.val - d j)) (f z.1.val) < z.2.val) →
        dist (∑ j, w j / (t - d j)) (f t) < ε := by
  classical
  obtain ⟨U,hU⟩ := finite_tests_of_analytic_kernel (M := M)
    (K := stieltjesKernel b) (fun _ hs ↦ analyticAt_stieltjesKernel hs) hf htb hte hε
  refine ⟨U, ?_⟩
  intro J _ d w hd hw hM hclose
  let r (j : J) : Icc (-1 : ℝ) b := ⟨d j, hd j⟩
  let L : StrongDual ℝ C(Icc (-1 : ℝ) b, ℝ) := ∑ j, w j • ContinuousMap.evalCLM ℝ (r j)
  have hL (s : ℝ) (hs : b < s) :
      L (stieltjesKernel b s) = ∑ j, w j / (s-d j) := by
    simp [L, stieltjesKernel_apply hs, div_eq_mul_inv, r]
  rw [← hL t htb]
  apply hU L ((sum_evaluations_norm_le r w hw).trans hM)
  intro z hz
  rw [hL _ (hb.trans z.1.property)]
  exact hclose z hz

end Papers.arxiv_2612_50207.SphericalDesign
