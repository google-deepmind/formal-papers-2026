/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # The positive interior solution of the population hat equation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory
open scoped Topology

/-- The population edge equation starts at zero for every hat law. -/
theorem hatLimitEquation_zero (μ : Measure ℝ) (t : ℝ) : hatLimitEquation μ t 0 = 0 := by
  simp [hatLimitEquation]

/-- Below the pole, the kernel is bounded and jointly continuous on each compact
parameter interval times the spectral support, including at parameter zero. -/
theorem hatLimitEquation_continuousOn_prePole (μ : Measure ℝ) [IsFiniteMeasure μ] {t H : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H) :
    ContinuousOn (hatLimitEquation μ t) (Ico 0 (t / (H - t^2))) := by
  let p := t / (H - t^2)
  let F (z : ℝ × ℝ) := (z.1*(t-z.2/t)/(1 + z.1*(t-z.2/t)))^2
  have den {w s : ℝ} (hw : w ∈ Ico 0 p) (hs : s ≤ H) : 0 < 1 + w*(t-s/t) := by
    have h₁ := (lt_div_iff₀ (sub_pos.mpr hH)).mp hw.2
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hs (t^2)) hw.1
    have he : 1+w*(t-s/t) = (t-w*(s-t^2))/t := by field_simp [ht.ne']; ring
    rw [he]
    exact div_pos (sub_pos.mpr (h₂.trans_lt h₁)) ht
  intro u hu
  obtain ⟨v, huv, hv⟩ := exists_between hu.2
  let R : Set (ℝ × ℝ) := Icc 0 v ×ˢ Icc 0 H
  have hc : ContinuousOn F R := by
    unfold F
    apply ContinuousOn.pow
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      exact (den ⟨hz.1.1, hz.1.2.trans_lt hv⟩ hz.2.2).ne'
  have hcompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hcompact.bddAbove_image hc.norm
  apply continuousWithinAt_of_dominated (F := fun w s ↦ F (w,s)) (bound := fun _ ↦ M)
  · filter_upwards with w
    apply Measurable.aestronglyMeasurable
    unfold F
    fun_prop
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds huv).filter_mono nhdsWithin_le_nhds] with w hw hwb
    filter_upwards [hμ] with s hs
    exact hM (mem_image_of_mem _ (show (w,s) ∈ R from ⟨⟨hw.1, hwb.le⟩, hs⟩))
  · exact integrable_const M
  · filter_upwards [hμ] with s hs
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := first | exact ht.ne' | exact (den hu hs.2).ne')

/-- Divergence at the first pole gives a positive interior solution. The strict
crossing of the limiting equation at any positive solution makes it unique. -/
theorem hatLimitEquation_existsUnique_of_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    {t H γ : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H) (hγ : 0 < γ)
    (hp : Tendsto (hatLimitEquation μ t) (𝓝[<] (t/(H-t^2))) atTop) :
    ∃! u : ℝ, u ∈ Ioo 0 (t/(H-t^2)) ∧ hatLimitEquation μ t u = γ := by
  let p := t / (H - t^2)
  have hp₀ : 0 < p := div_pos ht (sub_pos.mpr hH)
  have hpre : ∀ᶠ v in 𝓝[<] p, v ∈ Ioo 0 p := Ioo_mem_nhdsLT hp₀
  obtain ⟨v, hv, hγv⟩ := (hpre.and (hp.eventually_gt_atTop γ)).exists
  have hc := (hatLimitEquation_continuousOn_prePole μ hμ ht hH).mono
    (show Icc 0 v ⊆ Ico 0 p from fun w hw ↦ ⟨hw.1, hw.2.trans_lt hv.2⟩)
  obtain ⟨u, huv, huγ⟩ := intermediate_value_Ioo hv.1.le hc
    (show γ ∈ Ioo (hatLimitEquation μ t 0) (hatLimitEquation μ t v) from
      ⟨(hatLimitEquation_zero μ t).symm ▸ hγ, hγv⟩)
  have hu : u ∈ Ioo 0 p := ⟨huv.1, huv.2.trans hv.2⟩
  refine ⟨u, ⟨hu, huγ⟩, ?_⟩
  rintro w ⟨hw, hwγ⟩
  have hcross := hatLimitEquation_crossing μ hμ ht hH hγ hu huγ
  rcases lt_trichotomy w u with h | h | h
  · exact ((hcross.1 w ⟨hw.1, h⟩).ne hwγ).elim
  · exact h
  · exact ((hcross.2 w ⟨h, hw.2⟩).ne' hwγ).elim

end Papers.arxiv_2612_50207
