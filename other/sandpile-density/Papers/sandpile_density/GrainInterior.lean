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

public import Papers.sandpile_density.BoxCutoffs
public import Papers.sandpile_density.Foundations.PercolationBasic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Continuous bounds for grain counts in an interior window

The limit measure integrates only over the open ball. Restricting the
lower test to this ball can only increase its integral, since the test
is nonpositive outside the window. The upper test is nonnegative.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- Approximate the indicator of a window inside the limiting ball by
bounded continuous tests, controlling both integrals over that ball. -/
theorem grain_cutoffs {d : ℕ} {R : ℝ} {J : Set (Space d)}
    (hJ : IsCompact J) (hb : volume (frontier J) = 0)
    (hsub : J ⊆ Metric.ball (0 : Space d) R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f g : Space d →ᵇ ℝ,
      (∀ x, f x ≤ J.indicator (fun _ => (1 : ℝ)) x) ∧
      (∀ x, J.indicator (fun _ => (1 : ℝ)) x ≤ g x) ∧
      volume.real J - δ ≤ (∫ x in Metric.ball 0 R, f x) ∧
      (∫ x in Metric.ball 0 R, g x) ≤ volume.real J + δ := by
  obtain ⟨f, g, hf, hfs, hg, hgs, hlo, hhi, hfi, hgi⟩ := box_cutoffs hJ hb hδ
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (hfs.isCompact_range hf).isBounded
  obtain ⟨D, hD⟩ := Metric.isBounded_range_iff.mp (hgs.isCompact_range hg).isBounded
  refine ⟨mkOfBound ⟨f, hf⟩ C hC, mkOfBound ⟨g, hg⟩ D hD, hlo, hhi, ?_, ?_⟩
  · have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hfs
    change volume.real J - δ ≤ ∫ x in Metric.ball 0 R, f x
    rw [← integral_indicator measurableSet_ball]
    refine hfi.trans (integral_mono hi (hi.indicator measurableSet_ball) ?_)
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space d) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simpa only [Set.indicator_of_notMem (mt (@hsub x) hx)] using hlo x
  · have hi : Integrable g volume := hg.integrable_of_hasCompactSupport hgs
    change (∫ x in Metric.ball 0 R, g x) ≤ volume.real J + δ
    rw [← integral_indicator measurableSet_ball]
    refine (integral_mono (hi.indicator measurableSet_ball) hi ?_).trans hgi
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space d) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hhi x)

end SandpileIntegration

end

end Papers.sandpile_density
