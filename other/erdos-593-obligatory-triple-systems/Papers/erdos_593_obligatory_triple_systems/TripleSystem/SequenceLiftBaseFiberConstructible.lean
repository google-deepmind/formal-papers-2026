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
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Constructive

/-!
# Constructible linear sequence-lift base fibres

This module records the exact conditional bridge from the local graph-side
description of a linear sequence-lift base fibre to constructibility.  The
extra two-colourability hypothesis is explicit: linearity alone does not make
the canonical base-letter subgraph bipartite.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite linear base fibre is constructible when the graph selected by its
canonical base letters is two-colourable. -/
theorem baseFiber_constructible_of_linear_of_colorable
    {S : Set (Edge G)} (hS : S.Finite) (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hcolor : (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe.Colorable 2) :
    TripleSystem.Constructible ((system G).edgeRestriction (baseFiber S q)) := by
  classical
  let : Finite (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts :=
    Set.finite_coe_iff.mpr <|
      baseLetterSubgraph_finite_verts G <|
        (hS.subset (baseFiber_subset S q)).image baseLetter
  let : Fintype (baseLetterSubgraph G (baseLetter '' baseFiber S q)).verts :=
    Fintype.ofFinite _
  exact TripleSystem.Constructible.ofIso
    (TripleSystem.Constructible.ofExpansion
      (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe hcolor)
    (baseFiberPrivateVertexExpansionIsoOfLinear q hlinear)

/-- A finite linear base fibre is constructible whenever its ambient host
graph is two-colourable.  The required local colouring is pulled back through
the canonical non-induced factor of the selected base-letter subgraph. -/
theorem baseFiber_constructible_of_linear_of_hostColorable
    {S : Set (Edge G)} (hS : S.Finite) (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hG : G.Colorable 2) :
    TripleSystem.Constructible ((system G).edgeRestriction (baseFiber S q)) :=
  baseFiber_constructible_of_linear_of_colorable hS q hlinear
    (_root_.SimpleGraph.Colorable.of_hom
      (baseFiberLetterSubgraphFactor S q).toHom hG)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
