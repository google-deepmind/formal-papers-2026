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

public import Papers.sandpile_density.BallBond
public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.PortShellEdges

/-!
# Open paths in the two bond descriptions

Changing from unordered bonds to positive coordinate labels preserves
every adjacency, and hence the whole reachable set from each site.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell readShell_adj)

namespace SandpileIntegration

variable {d : ℕ}

theorem readShell_openAdj (ω : Shell.Bond d → Bool) (x y : Site d) :
    OpenAdj (readShell d ω) x y ↔ Shell.bondAdj ω x y := by
  rw [ball_openAdj, readShell_adj]
  exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩

theorem readShell_infinite_mem (ω : Shell.Bond d → Bool) (x : Site d) :
    x ∈ infiniteCluster (readShell d ω) ↔
      ω ∈ Shell.infiniteReach Shell.opens Set.univ x := by
  change (cluster (readShell d ω) x).Infinite ↔
    {z | Relation.ReflTransGen (Shell.linked Shell.opens ω Set.univ) x z}.Infinite
  rw [ball_cluster, show Sandpile.ClusterExpansion.OpenAdj (readShell d ω) =
      Shell.linked Shell.opens ω Set.univ from
    funext fun a => funext fun b => propext (readShell_adj ω a b)]

theorem shell_ball_adj (ω : Config d) (x y : Site d) :
    Shell.bondAdj ((readShell d).symm ω) x y ↔ OpenAdj ω x y := by
  rw [← readShell_openAdj, MeasurableEquiv.apply_symm_apply]

theorem shell_ball_infinite (ω : Config d) (x : Site d) :
    (readShell d).symm ω ∈ Shell.infiniteReach Shell.opens Set.univ x ↔
      x ∈ infiniteCluster ω := by
  rw [← readShell_infinite_mem, MeasurableEquiv.apply_symm_apply]

end SandpileIntegration

end

end Papers.sandpile_density
