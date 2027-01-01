module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.GrainInterior
public import Papers.sandpile_density.GrainTest
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# From weak convergence to a local density

Choose continuous lower and upper tests before taking the large-pile
limit. Their integrated gap controls the difference between the mass
in the finite window and its limiting value.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- At every window of positive volume and negligible boundary inside
the limiting ball the normalized total number of grains tends to ρ. -/
theorem tendsto_grain_window {d : ℕ} {ω : Config d} {o : Site d} {u : ℕ → Site d → ℕ}
    (ho : o ∈ infiniteCluster ω) (hu : ∀ᶠ n in atTop, IsOdometer ω o n (u n))
    {ρ R : ℝ} (hρ : 0 < ρ)
    (ht : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n (u n) x : ℝ) * φ (scaledPosition d o n x))
      atTop (𝓝 (ρ * ∫ X in Metric.ball 0 R, φ X)))
    {J : Set (Space d)} (hJ : IsCompact J) (hb : volume (frontier J) = 0)
    (hsub : J ⊆ Metric.ball (0 : Space d) R) (hvol : 0 < volume.real J)
    {U : ℕ → Finset (Site d)}
    (hU : ∀ n x, x ∈ U n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ J) :
    Tendsto (fun n : ℕ => (∑ x ∈ U n, ((heights ω o n (u n) x).toNat : ℝ)) /
      (n * volume.real J)) atTop (𝓝 ρ) := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      (∑ x ∈ U n, ((heights ω o n (u n) x).toNat : ℝ))) atTop (𝓝 (ρ * volume.real J)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let δ := ε / (ρ + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    have he : δ + ρ * δ = ε := by
      unfold δ
      field_simp
      ring
    obtain ⟨f, g, hlo, hhi, hfi, hgi⟩ := grain_cutoffs hJ hb hsub hδ
    filter_upwards [hu, Metric.tendsto_nhds.mp (ht f) δ hδ,
      Metric.tendsto_nhds.mp (ht g) δ hδ] with n hn hf hg
    have hl := grain_test_mono ho hn hlo
    have hh := grain_test_mono ho hn hhi
    rw [grain_indicator_sum hn (hU n)] at hl hh
    rw [Real.dist_eq, abs_lt] at hf hg ⊢
    exact ⟨by linarith only [hf.1, hl, mul_le_mul_of_nonneg_left hfi hρ.le, he],
      by linarith only [hg.2, hh, mul_le_mul_of_nonneg_left hgi hρ.le, he]⟩
  have h := hm.div_const (volume.real J)
  rw [mul_div_cancel_right₀ _ hvol.ne'] at h
  refine h.congr fun n => ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SandpileIntegration

end

end Papers.sandpile_density
