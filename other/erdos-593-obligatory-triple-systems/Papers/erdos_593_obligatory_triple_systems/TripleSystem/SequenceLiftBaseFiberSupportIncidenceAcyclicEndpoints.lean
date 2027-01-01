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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportIncidenceAcyclic
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportIncidenceForestOrderEndpoints
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.FiniteLiftGeneratedConstructible

/-!
# Unconditional endpoints for finite linear sequence-lift restrictions

The incidence-acyclicity theorem turns the verified conditional incidence
endpoints into unconditional finite-linear endpoints.  The structural
finite-generation result has no host-colourability premise; the constructible
and obligatory consequences retain the explicit two-colourability condition.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Every finite linear selected restriction is host-relatively finitely
generated. -/
theorem edgeRestriction_finiteLiftGenerated_of_linear
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    TripleSystem.FiniteLiftGenerated G ((system G).edgeRestriction S) := by
  exact edgeRestriction_finiteLiftGenerated_of_linear_of_incidenceAcyclic
    hS hlinear
    (baseFiberSupportIncidenceGraph_isAcyclic_of_finite_linear hS hlinear)

/-- A finite linear selected restriction in a two-colourable host is
constructible. -/
theorem edgeRestriction_constructible_of_linear_of_hostColorable
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hG : G.Colorable 2) :
    TripleSystem.Constructible ((system G).edgeRestriction S) := by
  exact TripleSystem.FiniteLiftGenerated.constructible_of_hostColorable hG
    (edgeRestriction_finiteLiftGenerated_of_linear hS hlinear)

/-- A finite linear selected restriction in a two-colourable host is
obligatory by the completed classical positive-atom closure theorem. -/
theorem edgeRestriction_isObligatory_of_linear_of_hostColorable
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hG : G.Colorable 2) :
    ((system G).edgeRestriction S).IsObligatory := by
  exact TripleSystem.FiniteLiftGenerated.isObligatory_of_hostColorable hG
    (edgeRestriction_finiteLiftGenerated_of_linear hS hlinear)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
