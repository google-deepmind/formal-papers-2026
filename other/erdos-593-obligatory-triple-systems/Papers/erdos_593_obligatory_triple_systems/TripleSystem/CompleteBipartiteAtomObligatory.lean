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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ObligatoryAtoms
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.PositiveAtomClassical

/-!
# The all-parameter balanced expansion atom theorem

This module packages the zero-size atom and the positive-size classical
endpoint into the single natural-number statement used by downstream results.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace TripleSystem

/-- Every balanced complete-bipartite private-vertex-expansion atom is
obligatory. -/
theorem completeBipartiteExpansionAtom_isObligatory (n : Nat) :
    (completeBipartiteExpansionAtom.{u} n).IsObligatory := by
  cases n with
  | zero => exact completeBipartiteExpansionAtom_zero_isObligatory
  | succ n =>
      exact completeBipartiteExpansionAtom_positive_isObligatory n.succ n.succ_pos

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
