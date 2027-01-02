/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ContinuousScoreLimits
import Mathlib.Tactic

/-! # Limiting score covariance and squared correlation near the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

/-- The leading root lies strictly above the bulk edge exactly when the signal exceeds
the detection threshold. -/
theorem candidateEdge_lt_fullRootLimit_iff {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    (candidateEdgeValues g k z).1 < fullRootLimit g k ρ z ↔
      scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z) < ρ^2 := by
  constructor
  · intro h
    by_contra! hsub
    rw [fullRootLimit,performanceCoordinate_eq_stationary hsub] at h
    exact (lt_irrefl _ h)
  · intro hsup
    obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
    exact (outlier_schur_signs hg hk hx hy hw hr).1

/-- Uniformly on a compact set of positive penalties, a sufficiently small gap between
the leading root and the edge forces both limiting score quantities to be small. -/
theorem limiting_scores_small_of_weak_gap {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : |ρ| < 1) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hp : K ⊆ Ioi 0 ×ˢ Ioi 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ z ∈ K, fullRootLimit g k ρ z - (candidateEdgeValues g k z).1 ≤ d →
      |limitingScoreCovariance g k ρ z| < ε ∧ |limitingScoreCorrSq g k ρ z| < ε := by
  let gap (z : ℝ × ℝ) := fullRootLimit g k ρ z - (candidateEdgeValues g k z).1
  let score (z : ℝ × ℝ) := max |limitingScoreCovariance g k ρ z| |limitingScoreCorrSq g k ρ z|
  let S := K ∩ score ⁻¹' Ici ε
  have hscore : ContinuousOn score K := by
    intro z hz
    obtain ⟨hx,hy⟩ := hp hz
    exact ((limitingScoreCovariance_continuousAt (ρ := ρ) hg hk hx hy).abs.sup
      (limitingScoreCorrSq_continuousAt hg hk hx hy hρ).abs).continuousWithinAt
  have hS : IsCompact S := hK.of_isClosed_subset
    (hscore.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  have hgap : ContinuousOn gap S := by
    intro z hz
    obtain ⟨hx,hy⟩ := hp hz.1
    exact ((fullRootLimit_continuousAt (ρ := ρ) hg hk hx hy).sub
      (candidateEdgeValues_analyticOnNhd hg hk z ⟨hx,hy⟩).continuousAt.fst).continuousWithinAt
  have hpos (z : ℝ × ℝ) (hz : z ∈ S) : 0 < gap z := by
    obtain ⟨hx,hy⟩ := hp hz.1
    apply sub_pos.mpr
    apply (candidateEdge_lt_fullRootLimit_iff hg hk hx hy).mpr
    by_contra! hsub
    have hlarge : ε ≤ score z := hz.2
    simp [score, limitingScoreCovariance_of_le_critical hsub,
      limitingScoreCorrSq_eq_zero_of_le_critical hsub, hε.not_ge] at hlarge
  obtain ⟨m,hm,hlower⟩ := hS.exists_forall_le' hgap hpos
  refine ⟨m/2, half_pos hm, ?_⟩
  intro z hz hsmall
  apply max_lt_iff.mp
  change score z < ε
  by_contra! hlarge
  exact (half_lt_self hm).not_ge ((hlower z ⟨hz,hlarge⟩).trans hsmall)

end Papers.arxiv_2612_50207.SphericalDesign
