/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! # Uniform logarithm bounds for a positive limit on a compact set -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set

/-- On a compact set where a continuous limit is positive, a uniform approximation to
the limit is positive and approximates its logarithm, with one tolerance for all points. -/
theorem exists_uniform_pos_log_of_isCompact {J : Set (ℝ × ℝ)} {s : ℝ × ℝ → ℝ}
    (hJ : IsCompact J) (hs : ContinuousOn s J) (hpos : ∀ z ∈ J, 0 < s z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ), z ∈ J → |F z - s z| < δ →
      0 < F z ∧ |Real.log (F z) - Real.log (s z)| < ε := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ hz ↦ hz.elim⟩
  obtain ⟨a, ha, hmin⟩ := hJ.exists_isMinOn hne hs
  obtain ⟨b, _, hmax⟩ := hJ.exists_isMaxOn hne hs
  have hm := hpos a ha
  let I := Icc (s a / 2) (s b + 1)
  have hc : ContinuousOn Real.log I := Real.continuousOn_log.mono
    fun _ hx ↦ ((half_pos hm).trans_le hx.1).ne'
  obtain ⟨d, hd, hlog⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min d (min (s a / 2) 1), lt_min hd (lt_min (half_pos hm) one_pos), ?_⟩
  intro F z hz hF
  obtain ⟨hFd, hFlow, hFhigh⟩ := (lt_min_iff.mp hF).imp_right lt_min_iff.mp
  have hzlo : s a ≤ s z := hmin hz
  have hzhi : s z ≤ s b := hmax hz
  have hFmem : F z ∈ I := ⟨by linarith only [(abs_lt.mp hFlow).1, hzlo],
    by linarith only [(abs_lt.mp hFhigh).2, hzhi]⟩
  have hzmem : s z ∈ I := ⟨(half_le_self hm.le).trans hzlo, by linarith only [hzhi]⟩
  exact ⟨(half_pos hm).trans_le hFmem.1, by
    simpa only [Real.dist_eq] using hlog _ hFmem _ hzmem (by rwa [Real.dist_eq])⟩

end Papers.arxiv_2612_50207
