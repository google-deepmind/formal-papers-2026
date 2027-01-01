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

public import Papers.sandpile_density.BallWindow
public import Papers.sandpile_density.BoxCounts

/-!
# Untoppled sites in a window around a fixed source

The number of sites that have never toppled is bounded by the total
number of cluster vertices in the window. The same probability-one
event therefore controls this ratio for every sequence of odometers.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

/-- A fixed source eventually lies within one scale of the origin. -/
theorem fixed_source_scale {d : ℕ} (hd : 2 ≤ d) (o : Site d) :
    ∀ᶠ n : ℕ in atTop, ‖toEuclidean o‖ ≤ 1 * scale d n := by
  simpa only [one_mul] using
    (tendsto_scale_atTop (d := d) (by omega)).eventually_ge_atTop ‖toEuclidean o‖

/-- The density of sites in the box where the odometer vanishes is bounded
above almost surely, simultaneously for all fixed sources and all boxes
of positive volume. -/
theorem ae_bounded_untoppled {d : ℕ} (hd : 2 ≤ d) (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ (o : Site d) (u : ℕ → Site d → ℕ) (a b : Fin d → ℝ),
      (∀ i, a i < b i) → IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
        (((boxCluster ω a b o n).filter (fun x => u n x = 0)).card : ℝ) /
          (n * volume.real (axisBox a b))) := by
  filter_upwards [ae_cluster_box_count (d := d) (by omega) p] with ω hw
  intro o u a b hab
  refine ⟨percolationProbability d p + 1, ?_⟩
  change ∀ᶠ n : ℕ in atTop,
    (((boxCluster ω a b o n).filter (fun x => u n x = 0)).card : ℝ) /
      (n * volume.real (axisBox a b)) ≤ percolationProbability d p + 1
  filter_upwards [fixed_source_scale hd o, hw a b hab 1 1 zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n ho hn hn'
  have he : {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b} =
      ↑(boxCluster ω a b o n) := by
    ext x
    exact (mem_boxCluster hn').symm
  have hc := (abs_le.mp (hn o ho)).2
  rw [he, Set.ncard_coe_finset] at hc
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)) ?_
  linarith only [hc]

end SandpileIntegration

end

end Papers.sandpile_density
