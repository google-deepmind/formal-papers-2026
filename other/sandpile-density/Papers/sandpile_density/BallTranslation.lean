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
public import Papers.sandpile_density.PortShellRead

/-!
# Translating the observation site

The upstream shift at x reads old bonds at their labels plus x.
The permutation action on unordered bonds uses the inverse permutation,
so the corresponding translation of the configuration is by minus x.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall MeasureTheory Sandpile.Density
open Sandpile.ClusterExpansion (readShell readShell_preserving readShell_event_real
  readShell_translate readShell_symm_translate theta_eq_escape)

namespace SandpileIntegration

variable {d : ℕ}

theorem ball_read_shift (x : Site d) (ω : Shell.Bond d → Bool) :
    readShell d (Shell.configTranslate (-x) ω) = shiftConfig x (readShell d ω) :=
  readShell_translate x ω

theorem ball_shift_read (x : Site d) (ω : Config d) :
    (readShell d).symm (shiftConfig x ω) = Shell.configTranslate (-x) ((readShell d).symm ω) :=
  readShell_symm_translate x ω

theorem ball_shell_law (d : ℕ) (p : unitInterval) :
    MeasurePreserving (readShell d) (Shell.iidBonds (Shell.Bond d) p) (percolation d p) := by
  rw [ball_percolation]
  exact readShell_preserving d p

theorem ball_event_real (p : unitInterval) (A : Set (Shell.Bond d → Bool)) :
    (percolation d p).real ((readShell d).symm ⁻¹' A) =
      (Shell.iidBonds (Shell.Bond d) p).real A := by
  rw [ball_percolation, readShell_event_real]

theorem ball_escape (d : ℕ) (p : unitInterval) :
    percolationProbability d p = Shell.escape p (0 : Site d) ∅ := by
  rw [ball_theta, theta_eq_escape]

end SandpileIntegration

end

end Papers.sandpile_density
