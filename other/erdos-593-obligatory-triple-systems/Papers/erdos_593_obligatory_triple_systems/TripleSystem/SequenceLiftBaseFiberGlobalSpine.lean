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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberExpansion
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportIndex

/-!
# Finite fibre-local expansion spine for sequence lifts

This module packages the canonical finite partition of a selected edge family
into active base fibres together with the already-established factor and
private-vertex-expansion data for each individual fibre.

It deliberately does not glue the fibre factors, identify the selected system
with a disjoint union of the fibre restrictions, or make any global atom or
constructibility assertion: distinct base fibres need not have disjoint vertex
supports or disjoint base-letter images.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite linear selected family has a canonical finite family of nonempty,
pairwise edge-disjoint base fibres whose union is the selected family.  Each
fibre carries its own finite base-letter-subgraph factor into the host graph
and is isomorphic to that factor's private-vertex expansion.

The conclusion is intentionally fibre-indexed.  It supplies no global gluing
of the local graph factors or triple-system isomorphisms. -/
theorem finite_baseFiberExpansionFactorSpine_of_linear
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    Finite (activeBaseNodeIndex S) ∧
      (⋃ q : activeBaseNodeIndex S, baseFiber S q.val) = S ∧
      Set.PairwiseDisjoint Set.univ
        (fun q : activeBaseNodeIndex S => baseFiber S q.val) ∧
      (∀ q : activeBaseNodeIndex S, (baseFiber S q.val).Nonempty) ∧
      ∀ q : activeBaseNodeIndex S,
        Exists (fun _ : Fintype
          (baseLetterSubgraph G (baseLetter '' baseFiber S q.val)).verts =>
          And
            (Nonempty (Erdos593.SimpleGraph.NonInducedFactor
              (baseLetterSubgraph G (baseLetter '' baseFiber S q.val)).coe G))
            (Nonempty (TripleSystem.Iso
              (TripleSystem.privateVertexExpansion
                (baseLetterSubgraph G (baseLetter '' baseFiber S q.val)).coe)
              ((system G).edgeRestriction (baseFiber S q.val))))) := by
  refine ⟨finite_activeBaseNodeIndex hS,
    iUnion_baseFiber_activeBaseNodeIndex S,
    pairwiseDisjoint_baseFiber_activeBaseNodeIndex S, ?_, ?_⟩
  · intro q
    exact baseFiber_nonempty_activeBaseNodeIndex S q
  · intro q
    exact exists_fintype_baseFiberLetterSubgraphFactorExpansionIso_of_linear
      hS q.val hlinear

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
