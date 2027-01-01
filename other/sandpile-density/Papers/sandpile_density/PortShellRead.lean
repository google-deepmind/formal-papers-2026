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

public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.PortShellTranslation

/-!
# Reading bonds from a translated root

In the positive-direction coordinates a shift by `x` reads each bond
at its old label plus `x`. Translating the unordered configuration by
`-x` has the same effect because that action uses the inverse translation.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory Sandpile.Density

variable {d : ℕ}

/-- The configuration seen from the site `x`. -/
def shiftConfig (x : Site d) (ω : Config d) : Config d :=
  fun e => ω (e.1 + x, e.2)

theorem shellBond_translate (x : Site d) (e : Bond d) :
    Shell.bondTranslate x (shellBond e) = shellBond (e.1 + x, e.2) := by
  apply Subtype.ext
  change Sym2.map (fun v => v + x) s(e.1, e.1 + unitVec e.2) =
    s(e.1 + x, e.1 + x + unitVec e.2)
  rw [Sym2.map_mk, add_right_comm e.1 (unitVec e.2) x]

theorem readShell_translate (x : Site d) (ω : Shell.Bond d → Bool) :
    readShell d (Shell.configTranslate (-x) ω) = shiftConfig x (readShell d ω) := by
  funext e
  simp only [readShell_apply, Shell.configTranslate, Function.comp_apply,
    neg_neg, shellBond_translate, shiftConfig]

theorem readShell_symm_translate (x : Site d) (ω : Config d) :
    (readShell d).symm (shiftConfig x ω) =
      Shell.configTranslate (-x) ((readShell d).symm ω) := by
  apply (readShell d).injective
  rw [readShell_translate, MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

/-- The translated cluster at the origin is infinite exactly when the
unordered configuration connects `x` to infinity. -/
theorem readShell_shift_infinite (x : Site d) (ω : Shell.Bond d → Bool) :
    shiftConfig x (readShell d ω) ∈ InfClusterEvent d ↔
      ω ∈ Shell.infiniteReach Shell.opens Set.univ x := by
  rw [← readShell_translate]
  change Shell.configTranslate (-x) ω ∈ readShell d ⁻¹' InfClusterEvent d ↔ _
  rw [readShell_infinite]
  simpa using Shell.infiniteReach_translate (-x) x ∅ ω

/-- The two product measures agree on corresponding events. A measurable
equivalence allows the statement for arbitrary sets. -/
theorem readShell_event_real (p : unitInterval) (A : Set (Shell.Bond d → Bool)) :
    (bernoulliPercolation d p).real ((readShell d).symm ⁻¹' A) =
      (Shell.iidBonds (Shell.Bond d) p).real A := by
  have hm := (MeasurePreserving.symm (readShell d) (readShell_preserving d p)).map_eq
  rw [measureReal_def, measureReal_def, ← hm, (readShell d).symm.measurableEmbedding.map_apply]

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
