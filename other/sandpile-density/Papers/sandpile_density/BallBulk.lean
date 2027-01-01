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

public import Papers.sandpile_density.BallRun
public import Papers.sandpile_density.BallShell
public import Papers.sandpile_density.PortShellTotals

/-!
# Finite-window bounds for the upstream sandpile

The legal list supplies a run on the infinite-cluster subtype. Forgetting the
subtype gives an injective labelling by lattice sites. All the quantities in
the two bounds are thus determined by the configuration and the odometer.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

variable {d : ℕ} {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- The two inequalities for any finite window away from the source.
The last term charges d grains for each site that did not topple. -/
theorem odometer_window_bounds (hd : 2 ≤ d) (ho : o ∈ infiniteCluster ω)
    (hu : IsOdometer ω o n u) (W : Finset (Site d)) (hoW : o ∉ W) :
    let σ := (readShell d).symm ω
    let U := Shell.percolatingSites σ W
    let H := fun x => (heights ω o n u x).toNat
    (∑ x ∈ U, H x) + (∑ i ∈ Shell.completePlacements σ W, i.1.deficit) ≤
      ∑ x ∈ U, Shell.openCapacity σ x ∧
    Shell.openEdgesOn σ U + (∑ i ∈ Shell.completePlacements σ W, i.1.excess) ≤
      (∑ x ∈ U, H x) + d * (U.filter (fun x => u x = 0)).card := by
  let σ := (readShell d).symm ω
  let U := Shell.percolatingSites σ W
  let H := fun x => (heights ω o n u x).toNat
  have hmem {z : Site d} (hz : z ∈ U) : z ∈ infiniteCluster ω :=
    (shell_ball_infinite ω z).mp (Shell.mem_percolatingSites.mp hz).2
  obtain ⟨t, hrun⟩ := hu.tip_run ho
  refine Shell.run_complete_window_bounds (G := tipGraph ω)
    (Z := U.filter (fun x => u x = 0)) (ω := σ) (W := W) (H := H)
    (Subtype.val : ↥(infiniteCluster ω) → Site d) hd Subtype.val_injective
    (tipGraph_nodup ω) hrun hu.tip_stable ?_ ?_ ?_ ?_
  · intro x y
    exact (tipGraph_mem ω x y).trans (shell_ball_adj ω x.val y.val).symm
  · intro z hz
    exact ⟨⟨z, hmem hz⟩, rfl, rfl⟩
  · exact fun hz => hoW (Shell.mem_percolatingSites.mp hz).1
  · intro z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hu0⟩
      refine ⟨hz, fun x hx => ?_⟩
      exact (congrArg u hx).trans hu0
    · rintro ⟨hz, hh⟩
      exact ⟨hz, hh ⟨z, hmem hz⟩ rfl⟩

end SandpileIntegration

end

end Papers.sandpile_density
