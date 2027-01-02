/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ContinuousScoreLimits
public import Papers.arxiv_2612_50207.Population
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform control of squared correlation from the fitted-score covariance entries -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set

/-- On a compact set of positive penalties, one entrywise tolerance suffices to approximate
the limiting squared correlation by the ratio computed from any perturbed score matrix. -/
theorem limitingScoreCorrSq_stability_on_compact {g k ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hρ : |ρ| < 1) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ H : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, |H i j - limitingScoreMatrix g k ρ p i j| < δ) →
      |covarianceCorrSq H - limitingScoreCorrSq g k ρ p| < ε := by
  let entries (H : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2 × Fin 2) := H i.1 i.2
  let M (p : ℝ × ℝ) := entries (limitingScoreMatrix g k ρ p)
  let ratio (v : Fin 2 × Fin 2 → ℝ) := v (0,1)^2 / (v (0,0) * v (1,1))
  have hM : ContinuousOn M K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have hc := limitingScoreMatrix_continuousAt (ρ := ρ) hg hk (hpos p hp).1 (hpos p hp).2
    exact continuousAt_pi.mp (continuousAt_pi.mp hc i.1) i.2
  have hratio : ∀ v ∈ M '' K, ContinuousAt ratio v := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hx,hy⟩ := hpos p hp
    exact ((continuous_apply (0,1)).continuousAt.pow 2).div
      ((continuous_apply (0,0)).mul (continuous_apply (1,1))).continuousAt
      (mul_pos (explicitScoreVariance_pos false hg hk hx hy hρ)
        (explicitScoreVariance_pos true hg hk hx hy hρ)).ne'
  obtain ⟨δ,hδ,hclose⟩ := Metric.mem_uniformity_dist.mp
    ((hK.image_of_continuousOn hM).uniformContinuousAt_of_continuousAt ratio hratio
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ,hδ,fun p hp H hH ↦ ?_⟩
  have hd : dist (entries H) (M p) < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    exact fun i ↦ hH i.1 i.2
  have hd' : dist (M p) (entries H) < δ := (dist_comm (M p) (entries H)).symm ▸ hd
  have h : dist (ratio (M p)) (ratio (entries H)) < ε := hclose hd' (mem_image_of_mem M hp)
  rw [dist_comm, Real.dist_eq] at h
  exact h

end Papers.arxiv_2612_50207.SphericalDesign
