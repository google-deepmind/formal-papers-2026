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

public import Papers.sandpile_density.BallEvents
public import Papers.sandpile_density.BallCounts
public import Papers.sandpile_density.PortShellTotals

/-!
# The three spatial limits for complete attachments

For a single percolation realization, one common observation window is
used for all the oriented attachment types, the stable capacity and the
internal open edges. The starting points may depend on the realization.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology MeasureTheory SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

variable {d : ℕ}

theorem percolating_box (ω : Config d) (a b : Fin d → ℝ) (o : Site d) (n : ℕ) :
    Shell.percolatingSites ((readShell d).symm ω) (boxSites a b o n) =
      boxCluster ω a b o n :=
  (boxCluster_eq_filter ω a b o n).symm

theorem ae_ball_bulk (hd : 2 ≤ d) (p : unitInterval) (hpc : criticalProbability d < p) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ (C : ℝ) (o : ℕ → Site d), (∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) →
      (∀ i : Shell.AttachmentIndex d,
        Tendsto (fun n : ℕ =>
          ((Shell.completeSites ((readShell d).symm ω) (boxSites a b (o n) n) i).ncard : ℝ) /
            (n * volume.real (axisBox a b))) atTop
          (𝓝 ((Shell.iidBonds (Shell.Bond d) p).real i.atOrigin))) ∧
      Tendsto (fun n : ℕ =>
          ((∑ x ∈ Shell.percolatingSites ((readShell d).symm ω) (boxSites a b (o n) n),
            Shell.openCapacity ((readShell d).symm ω) x : ℕ) : ℝ) /
            (n * volume.real (axisBox a b))) atTop
        (𝓝 (Shell.escape p (0 : Site d) ∅ * (2 * clusterHalfDegree d p - 1))) ∧
      Tendsto (fun n : ℕ =>
          (Shell.openEdgesOn ((readShell d).symm ω)
            (Shell.percolatingSites ((readShell d).symm ω) (boxSites a b (o n) n)) : ℝ) /
            (n * volume.real (axisBox a b))) atTop
        (𝓝 (Shell.escape p (0 : Site d) ∅ * clusterHalfDegree d p)) := by
  filter_upwards [ae_ball_complete_box (d := d) (by omega) p, ae_ball_counts hd p hpc]
    with ω hf hk
  intro a b hab C o ho
  refine ⟨fun i => hf i.offsets a b hab C o ho, ?_⟩
  simp only [percolating_box]
  exact hk a b hab C o ho

end SandpileIntegration

end

end Papers.sandpile_density
