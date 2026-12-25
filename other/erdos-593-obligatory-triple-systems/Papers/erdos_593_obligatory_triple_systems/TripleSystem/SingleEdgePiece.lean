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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Embedding

/-!
# Canonical one-edge pieces

Hyperedge-nodes isolated after bridge deletion still contribute a one-edge
piece.  This module packages the edge as a triple system on its three incident
points and embeds that piece back into the ambient system.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- A universe-polymorphic singleton edge-index type.  Keeping this in the
vertex universe lets a one-edge piece participate in the universe-uniform
constructive class. -/
abbrev SingleEdgeIndex : Type u := ULift.{u} Unit

/-- The one-edge subsystem carried by a selected hyperedge. -/
def singleEdgePiece (e : E) :
    TripleSystem (F.edgeSet e) SingleEdgeIndex where
  edgeSet _ := {x | True}
  edge_ncard := by
    intro d
    rw [show {x : F.edgeSet e | True} =
        {x : F.edgeSet e | (x.val : V) ∈ (Set.univ : Set V)} by simp]
    rw [Set.ncard_subtype, Set.univ_inter]
    exact F.edge_ncard e
  simple := by
    intro a b _
    exact Subsingleton.elim a b

/-- The canonical embedding of a one-edge subsystem into its ambient triple
system. -/
def singleEdgePieceEmbedding (e : E) : (F.singleEdgePiece e).Embedding F where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge _ := e
  map_edge := by
    intro d
    cases d
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩

end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
