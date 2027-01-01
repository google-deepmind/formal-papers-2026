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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ConstructiblePositiveObligatory
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.FiniteLiftGenerated

/-!
# Positive consequences of host-relative finite generation

This module turns host-relative finite generation into the existing positive
consequences when the ambient host graph is two-colourable.  The only local
input at a graph-factor atom is its explicit adjacency-preserving factor map
into the host; colourability pulls back along that map.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u w

namespace TripleSystem

variable {V : Type u} {G : _root_.SimpleGraph V}

namespace FiniteLiftGenerated

/-- A finite system generated relative to a two-colourable host is
constructible. -/
theorem constructible_of_hostColorable
    {X I : Type w} {K : TripleSystem X I}
    (hG : G.Colorable 2) (hK : FiniteLiftGenerated G K) :
    Constructible K := by
  induction hK with
  | ofEdgeless X =>
      exact Constructible.ofEdgeless X
  | ofFactorExpansion f =>
      exact Constructible.ofExpansion _
        (_root_.SimpleGraph.Colorable.of_hom f.toHom hG)
  | disjointUnion hF hH ihF ihH =>
      exact Constructible.disjointUnion ihF ihH
  | amalgam hF hH x y ihF ihH =>
      exact Constructible.amalgam ihF ihH x y
  | ofIso hF f ihF =>
      exact Constructible.ofIso ihF f

/-- A finite system generated relative to a two-colourable host is obligatory,
by the completed constructive positive theorem. -/
theorem isObligatory_of_hostColorable
    {X I : Type w} {K : TripleSystem X I}
    (hG : G.Colorable 2) (hK : FiniteLiftGenerated G K) :
    K.IsObligatory :=
  Constructible.isObligatory (constructible_of_hostColorable hG hK)

end FiniteLiftGenerated

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
