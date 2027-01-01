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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberConstructible
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ConstructiblePositiveObligatory

/-!
# Obligatory linear sequence-lift base fibres

This is the fibre-local use of the established classical positive-atom theorem:
once a finite linear base fibre has a two-colourable canonical base-letter
subgraph, its private-vertex-expansion description makes it constructible and
hence obligatory.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite linear base fibre is obligatory when the graph selected by its
canonical base letters is two-colourable. -/
theorem baseFiber_isObligatory_of_linear_of_colorable
    {S : Set (Edge G)} (hS : S.Finite) (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hcolor : (baseLetterSubgraph G (baseLetter '' baseFiber S q)).coe.Colorable 2) :
    ((system G).edgeRestriction (baseFiber S q)).IsObligatory :=
  TripleSystem.Constructible.isObligatory
    (baseFiber_constructible_of_linear_of_colorable hS q hlinear hcolor)

/-- A finite linear base fibre is obligatory whenever its ambient host graph
is two-colourable. -/
theorem baseFiber_isObligatory_of_linear_of_hostColorable
    {S : Set (Edge G)} (hS : S.Finite) (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hG : G.Colorable 2) :
    ((system G).edgeRestriction (baseFiber S q)).IsObligatory :=
  TripleSystem.Constructible.isObligatory
    (baseFiber_constructible_of_linear_of_hostColorable hS q hlinear hG)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
