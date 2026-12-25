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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.EdgeRestriction
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Isolated
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Isomorph

/-!
# The full edge restriction

If every vertex is incident with an edge, restricting to the full edge-index
set changes only the representation: its supported-vertex and edge subtypes are
canonically equivalent to the original types.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Under the no-isolated-points hypothesis, every vertex belongs to the
support of the full edge-index set. -/
theorem mem_edgeSupportSet_univ (hF : F.HasNoIsolatedPoints) (x : V) :
    x ∈ F.edgeSupportSet Set.univ := by
  rcases F.not_isolated_iff_exists_inc.mp (hF x) with ⟨e, hxe⟩
  exact ⟨e, Set.mem_univ e, hxe⟩

/-- The exact restriction to every edge is isomorphic to the original system
when the latter has no isolated vertices. -/
def edgeRestrictionUnivIso (hF : F.HasNoIsolatedPoints) :
    Iso (F.edgeRestriction Set.univ) F where
  vertexEquiv :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, F.mem_edgeSupportSet_univ hF x⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  edgeEquiv :=
    { toFun := Subtype.val
      invFun := fun e => ⟨e, Set.mem_univ e⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  map_inc_iff := fun _ _ => Iff.rfl

end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
