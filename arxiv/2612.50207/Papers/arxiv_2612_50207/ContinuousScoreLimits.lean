/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ContinuousScoreCovariance
public import Papers.arxiv_2612_50207.ContinuousScoreVariance
public import Papers.arxiv_2612_50207.InformativeVariancePositive
import Mathlib.Tactic.FinCases

/-! # Continuity of the population performance limits in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set

/-- The limiting population covariance matrix of the two fitted scores. -/
noncomputable def limitingScoreMatrix (g k ρ : ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let c := limitingScoreCovariance g k ρ p
  !![explicitScoreVariance false g k ρ p,c; c,explicitScoreVariance true g k ρ p]

/-- The limit of the squared correlation on a fresh observation at penalties `p`. -/
noncomputable def limitingScoreCorrSq (g k ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (limitingScoreCovariance g k ρ p)^2 /
    (explicitScoreVariance false g k ρ p * explicitScoreVariance true g k ρ p)

/-- All four entries of the limiting covariance matrix are jointly continuous in the penalties. -/
theorem limitingScoreMatrix_continuousAt {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    ContinuousAt (limitingScoreMatrix g k ρ) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact explicitScoreVariance_continuousAt false hg hk hx hy
  · exact limitingScoreCovariance_continuousAt hg hk hx hy
  · exact limitingScoreCovariance_continuousAt hg hk hx hy
  · exact explicitScoreVariance_continuousAt true hg hk hx hy

/-- Positive limiting variances give continuity of the squared correlation at all positive
penalties, including pairs exactly at the detection threshold. -/
theorem limitingScoreCorrSq_continuousAt {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hρ : |ρ| < 1) :
    ContinuousAt (limitingScoreCorrSq g k ρ) p :=
  ((limitingScoreCovariance_continuousAt hg hk hx hy).pow 2).div
    ((explicitScoreVariance_continuousAt false hg hk hx hy).mul
      (explicitScoreVariance_continuousAt true hg hk hx hy))
    (mul_pos (explicitScoreVariance_pos false hg hk hx hy hρ)
      (explicitScoreVariance_pos true hg hk hx hy hρ)).ne'

/-- Below threshold and at equality the squared-correlation limit is zero. -/
theorem limitingScoreCorrSq_eq_zero_of_le_critical {g k ρ : ℝ} {p : ℝ × ℝ}
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p)) :
    limitingScoreCorrSq g k ρ p = 0 := by
  simp [limitingScoreCorrSq, limitingScoreCovariance_of_le_critical hsub]

/-- The covariance matrix and squared correlation in Proposition A.2 are continuous on
the entire positive penalty quadrant. -/
theorem limitingScoreLimits_continuousOn {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : |ρ| < 1) :
    ContinuousOn (limitingScoreMatrix g k ρ) (Ioi 0 ×ˢ Ioi 0) ∧
      ContinuousOn (limitingScoreCorrSq g k ρ) (Ioi 0 ×ˢ Ioi 0) :=
  ⟨fun _ hp ↦ (limitingScoreMatrix_continuousAt hg hk hp.1 hp.2).continuousWithinAt,
    fun _ hp ↦ (limitingScoreCorrSq_continuousAt hg hk hp.1 hp.2 hρ).continuousWithinAt⟩

/-- The two limiting score variances have a common positive lower bound on every
compact set of positive penalty pairs. -/
theorem exists_pos_le_limitingScoreVariances {g k ρ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hρ : |ρ| < 1) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ m > 0, ∀ p ∈ K, m ≤ explicitScoreVariance false g k ρ p ∧
      m ≤ explicitScoreVariance true g k ρ p := by
  let a := explicitScoreVariance false g k ρ
  let b := explicitScoreVariance true g k ρ
  have ha : ContinuousOn a K := fun _ h ↦
    (explicitScoreVariance_continuousAt false hg hk (hp h).1 (hp h).2).continuousWithinAt
  have hb : ContinuousOn b K := fun _ h ↦
    (explicitScoreVariance_continuousAt true hg hk (hp h).1 (hp h).2).continuousWithinAt
  have hc : ContinuousOn (fun p ↦ min (a p) (b p)) K := fun p h ↦
    Filter.Tendsto.min (ha p h) (hb p h)
  obtain ⟨m,hm,lower⟩ := hK.exists_forall_le' hc (fun _ h ↦
    lt_min (explicitScoreVariance_pos false hg hk (hp h).1 (hp h).2 hρ)
      (explicitScoreVariance_pos true hg hk (hp h).1 (hp h).2 hρ))
  exact ⟨m,hm,fun p h ↦ le_min_iff.mp (lower p h)⟩

end Papers.arxiv_2612_50207.SphericalDesign
