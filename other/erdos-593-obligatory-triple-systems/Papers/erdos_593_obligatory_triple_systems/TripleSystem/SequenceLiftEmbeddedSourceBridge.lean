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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.FiniteLiftGeneratedBridge
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftEmbeddedSourceEndpoints

/-!
# Bridge obstruction for finite linear sources embedded in a sequence lift

The finite lift-generation endpoint already gives the isolated reduction of a
finite linear embedded source. The generic finite-lift bridge invariant then
turns that into the structural bridge-at-every-edge witness used by the
classical classification obstruction side.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}
variable {X I : Type u} {F : TripleSystem X I}

/-- The isolated reduction of a finite linear source embedded in a sequence
lift has a Levi bridge incident to every hyperedge. -/
theorem isolatedReduction_bridgeAtEveryEdge_of_linear_of_embedding
    [Finite I]
    (f : F.Embedding (system G)) (hlinear : F.Linear) :
    F.isolatedReduction.BridgeAtEveryEdge := by
  exact TripleSystem.FiniteLiftGenerated.bridgeAtEveryEdge G
    (isolatedReduction_finiteLiftGenerated_of_linear_of_embedding f hlinear)

/-- A finite linear source whose isolated reduction has no Levi bridge
incident to some hyperedge cannot embed into a sequence lift. -/
theorem not_nonempty_embedding_of_not_isolatedReduction_bridgeAtEveryEdge
    [Finite I]
    (hlinear : F.Linear)
    (hno : Not F.isolatedReduction.BridgeAtEveryEdge) :
    Not (Nonempty (F.Embedding (system G))) := by
  intro h
  cases h with
  | intro f =>
      exact hno (isolatedReduction_bridgeAtEveryEdge_of_linear_of_embedding f hlinear)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
