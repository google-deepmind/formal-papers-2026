module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Obligatory Triple Systems: An Alternative Proof and Lean Verification",
Hexagon 2611.00563v1 (2026), https://hexagonmath.org/2611.00563v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5
Shared proof architecture credited to Eric Li (arXiv:2606.24882).
-/

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftEmbeddedSourceBridge
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftChromatic

/-!
# Missing-bridge obstruction in the sequence lift

A finite linear source whose isolated reduction is missing an incident Levi
bridge cannot be obligatory: the one-apex sequence lift of any graph without
a countable colouring is an uncountably chromatic witness which avoids it.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}
variable {X I : Type u} {F : TripleSystem X I}

/-- A missing Levi bridge in the isolated reduction of a finite linear source
is witnessed against obligatoriness by the uncountably chromatic sequence
lift. -/
theorem not_isObligatory_of_linear_of_not_isolatedReduction_bridgeAtEveryEdge
    [Finite I]
    (hG : ¬ Nonempty (G.Coloring ℕ))
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.BridgeAtEveryEdge) :
    ¬ F.IsObligatory := by
  classical
  intro hF
  exact not_nonempty_embedding_of_not_isolatedReduction_bridgeAtEveryEdge
    hlinear hno
    (hF _ _ (system G) (aleph0_lt_chromaticCardinal hG))

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
