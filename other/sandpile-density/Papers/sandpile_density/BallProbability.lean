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

public import Papers.sandpile_density.BallShell
public import Papers.sandpile_density.BallMean
public import Papers.sandpile_density.BallWindow

/-!
# Cluster vertices in a finite lattice window

Filtering the finite lattice window by the infinite-reach event in
unordered coordinates yields exactly the upstream cluster window.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell meanHalfDeg_eq_shell shellMeanHalfDeg)

namespace SandpileIntegration

variable {d : ℕ}

open scoped Classical in
theorem boxCluster_eq_filter (ω : Config d) (a b : Fin d → ℝ) (o : Site d) (n : ℕ) :
    boxCluster ω a b o n = (boxSites a b o n).filter
      (fun x => (readShell d).symm ω ∈ Shell.infiniteReach Shell.opens Set.univ x) := by
  ext x
  simp only [boxCluster, Finset.mem_filter, shell_ball_infinite]

theorem ball_half_degree_shell (d : ℕ) (p : unitInterval) :
    clusterHalfDegree d p = shellMeanHalfDeg d p :=
  (ball_half_degree d p).trans (meanHalfDeg_eq_shell d p)

end SandpileIntegration

end

end Papers.sandpile_density
