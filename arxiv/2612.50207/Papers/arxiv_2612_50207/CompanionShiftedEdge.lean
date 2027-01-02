/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionHatCriticalPoint
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Variational formula for the population shifted edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set Filter
open scoped Topology

/-- The population edge of the signed covariance model at a fixed level, with the
first-view ridge shift added. Its interior domain is `0 < t < √h₊`. -/
noncomputable def companionShiftedEdge (γx γy x y t : ℝ) : ℝ :=
  t*x + hatLimitMap (companionHatLaw γy y) γx t (companionSchurCriticalPoint γx γy y t)

/-- Before the first pole the integrand in the inverse Stieltjes map is bounded
on the support interval and integrable. -/
theorem hatMapKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {H t u : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) :
    Integrable (fun s ↦ (t-s/t)/(1+u*(t-s/t))) μ := by
  have hc : ContinuousOn (fun s : ℝ ↦ (t-s/t)/(1+u*(t-s/t))) (Icc 0 H) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact (hatDen_pos ht hH hu hs.2).ne')
  have hi := hc.integrableOn_compact (μ := μ) isCompact_Icc
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] using hi

/-- The selected stationary point maximizes the inverse Stieltjes map over the whole
interval before its first pole. -/
theorem companionHatMap_le_at_criticalPoint {γx γy y t v : ℝ}
    (hγx : 0 < γx) (hγy : 0 < γy) (hy : 0 < y) (ht : 0 < t)
    (hH : t^2 < companionHatEdge γy y) (hv : v ∈ Ioo 0 (t/(companionHatEdge γy y-t^2))) :
    hatLimitMap (companionHatLaw γy y) γx t v ≤
      hatLimitMap (companionHatLaw γy y) γx t (companionSchurCriticalPoint γx γy y t) := by
  let μ := companionHatLaw γy y
  let H := companionHatEdge γy y
  let p := t/(H-t^2)
  let u := companionSchurCriticalPoint γx γy y t
  let z := hatLimitMap μ γx t
  change z v ≤ z u
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H :=
    ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem γy hγy)
  obtain ⟨hu,hroot⟩ : u ∈ Ioo 0 p ∧ hatLimitEquation μ t u = γx :=
    companionSchurCriticalPoint_spec hγx hγy hy ht hH
  obtain ⟨hlo,hhi⟩ := hatLimitEquation_crossing μ hs ht hH hγx hu hroot
  have hd {w : ℝ} (hw : w ∈ Ioo 0 p) : HasDerivAt z ((γx-hatLimitEquation μ t w)/w^2) w :=
    hatLimitMap_hasDerivAt μ γx hs ht hH hw
  have hm {a b : ℝ} (ha : 0 < a) (hb : b < p) (hab : a < b) :
      ∃ w ∈ Ioo a b, deriv z w = (z b-z a)/(b-a) :=
    exists_deriv_eq_slope z hab
      (fun w hw ↦ (hd ⟨ha.trans_le hw.1,hw.2.trans_lt hb⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ (hd ⟨ha.trans hw.1,hw.2.trans hb⟩).differentiableAt.differentiableWithinAt)
  rcases lt_trichotomy v u with hvu | heq | huv
  · obtain ⟨w,hw,hslope⟩ := hm hv.1 hu.2 hvu
    have hdpos := div_pos (sub_pos.mpr (hlo w ⟨hv.1.trans hw.1,hw.2⟩))
      (sq_pos_of_pos (hv.1.trans hw.1))
    rw [← (hd ⟨hv.1.trans hw.1,hw.2.trans hu.2⟩).deriv,hslope] at hdpos
    exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hvu)).mp hdpos)).le
  · rw [heq]
  · obtain ⟨w,hw,hslope⟩ := hm hu.1 hv.2 huv
    have hdneg := div_neg_of_neg_of_pos (sub_neg.mpr (hhi w ⟨hw.1,hw.2.trans hv.2⟩))
      (sq_pos_of_pos (hu.1.trans hw.1))
    rw [← (hd ⟨hu.1.trans hw.1,hw.2.trans hv.2⟩).deriv,hslope] at hdneg
    have hdiff := (div_lt_iff₀ (sub_pos.mpr huv)).mp hdneg
    rw [zero_mul] at hdiff
    exact (sub_neg.mp hdiff).le

end Papers.arxiv_2612_50207
