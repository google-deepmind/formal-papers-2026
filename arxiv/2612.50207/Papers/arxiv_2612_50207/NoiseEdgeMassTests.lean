/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

/-! # Finitely many exterior trace comparisons control a spectral cutoff integral -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open MeasureTheory Set
open scoped Topology NNReal

private abbrev RootInterval := Icc (-1 : ℝ) 1
private abbrev Probe := {s : ℝ // 1 < s} × {a : ℝ // 0 < a}

/-- Suppose every candidate measure whose Stieltjes transform agrees with
`f` above one gives zero mass to the positive cutoff. On a set of measures
of bounded total mass, finitely many comparisons above one control that cutoff
integral to any prescribed positive tolerance. -/
theorem finite_noise_measure_tests (M : ℝ≥0) {e ε : ℝ} (f : ℝ → ℝ) (hε : 0 < ε)
    (hzero : ∀ μ : FiniteMeasure (Icc (-1 : ℝ) 1), μ.mass ≤ M →
      (∀ s > 1, (∫ a, (s - (a : ℝ))⁻¹ ∂(μ : Measure (Icc (-1 : ℝ) 1))) = f s) →
      (∫ a, max ((a : ℝ)-e) 0 ∂(μ : Measure (Icc (-1 : ℝ) 1))) = 0) :
    ∃ U : Finset ({s : ℝ // 1 < s} × {a : ℝ // 0 < a}),
      ∀ μ : FiniteMeasure (Icc (-1 : ℝ) 1), μ.mass ≤ M →
        (∀ z ∈ U, dist (∫ a, (z.1.val - (a : ℝ))⁻¹ ∂(μ : Measure (Icc (-1 : ℝ) 1)))
          (f z.1.val) < z.2.val) →
        (∫ a, max ((a : ℝ)-e) 0 ∂(μ : Measure (Icc (-1 : ℝ) 1))) < ε := by
  classical
  let cut : C(RootInterval, ℝ) := ⟨fun a ↦ max ((a : ℝ)-e) 0,
    (continuous_subtypeVal.sub continuous_const).max continuous_const⟩
  let K (s : {s : ℝ // 1 < s}) : C(RootInterval, ℝ) := ⟨fun a ↦ (s.val - (a : ℝ))⁻¹,
    (continuous_const.sub continuous_subtypeVal).inv₀ fun a ↦
      sub_ne_zero.mpr (a.property.2.trans_lt s.property).ne'⟩
  let bad := {μ : FiniteMeasure RootInterval | μ.mass ≤ M} ∩ {μ | ε ≤ ∫ a, cut a ∂μ}
  have hc : IsCompact bad :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace RootInterval M).inter_right
      (isClosed_le continuous_const (FiniteMeasure.continuous_integral_of_compactSpace cut))
  let U (z : Probe) :=
    {μ : FiniteMeasure RootInterval | z.2.val < dist (∫ a, K z.1 a ∂μ) (f z.1.val)}
  have hu (z) : IsOpen (U z) := isOpen_lt continuous_const
    ((FiniteMeasure.continuous_integral_of_compactSpace (K z.1)).dist continuous_const)
  have hcover : bad ⊆ ⋃ z, U z := by
    intro μ hμ
    have hdis : ∃ s : {s : ℝ // 1 < s}, (∫ a, K s a ∂μ) ≠ f s.val := by
      by_contra! h
      have hz := hzero μ hμ.1 (fun s hs ↦ h ⟨s,hs⟩)
      exact (not_lt_of_ge hμ.2) (show (∫ a, cut a ∂μ) < ε from hz.trans_lt hε)
    obtain ⟨s,hs⟩ := hdis
    have hd := dist_pos.mpr hs
    exact mem_iUnion.mpr ⟨(s, ⟨_, half_pos hd⟩), half_lt_self hd⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover U hu hcover
  refine ⟨S, ?_⟩
  intro μ hM htests
  by_contra! hfail
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hS (show μ ∈ bad from ⟨hM,hfail⟩))
  obtain ⟨hzS,hbad⟩ := mem_iUnion.mp hz
  exact lt_asymm (htests z hzS) hbad

end Papers.arxiv_2612_50207.SphericalDesign
