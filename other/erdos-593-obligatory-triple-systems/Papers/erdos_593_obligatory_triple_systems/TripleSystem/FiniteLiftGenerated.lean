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

public import Papers.erdos_593_obligatory_triple_systems.Graph.NonInducedFactor
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.BridgeBlockRunningIntersection
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Constructive
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.DisjointUnion
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.EdgeRestrictionReconstruction
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Expansion
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Isomorph
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.OnePointAmalgamation

/-!
# Finite generation relative to a host graph

`FiniteLiftGenerated G` is a deliberately local, host-relative construction
class.  Its graph atoms are private-vertex expansions of finite graphs that
carry a non-induced factor map into `G`; no colourability condition is built
into the definition.  It is closed under the two exact gluing operations used
by `RunningEdgeAssemblyGeometry` and under relabelling by triple-system
isomorphism.

This module only records finite generation data.  In particular, it makes no
claim that a generated system is `Constructible`, intrinsic, or colourable.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u w

namespace TripleSystem

variable {V : Type u} (G : _root_.SimpleGraph V)

/-- Finite triple systems generated relative to a host graph `G`.

The graph-atom constructor remembers an explicit non-induced factor into the
host.  Thus the predicate is intentionally stronger than merely being a
private-vertex expansion of some finite graph, while deliberately avoiding any
host-colourability hypothesis. -/
inductive FiniteLiftGenerated : {X I : Type w} → TripleSystem X I → Prop
  | ofEdgeless (X : Type w) [Fintype X] :
      FiniteLiftGenerated (edgeless X)
  | ofFactorExpansion {X : Type w} [Fintype X]
      {J : _root_.SimpleGraph X}
      (f : Erdos593.SimpleGraph.NonInducedFactor J G) :
      FiniteLiftGenerated (privateVertexExpansion J)
  | disjointUnion {X I Y J : Type w}
      {F : TripleSystem X I} {H : TripleSystem Y J}
      (hF : FiniteLiftGenerated F) (hH : FiniteLiftGenerated H) :
      FiniteLiftGenerated (F.disjointUnion H)
  | amalgam {X I Y J : Type w}
      {F : TripleSystem X I} {H : TripleSystem Y J}
      (hF : FiniteLiftGenerated F) (hH : FiniteLiftGenerated H)
      (x : X) (y : Y) :
      FiniteLiftGenerated (OnePointAmalgamation.amalgam F H x y)
  | ofIso {X I Y J : Type w}
      {F : TripleSystem X I} {H : TripleSystem Y J}
      (hF : FiniteLiftGenerated F) (f : Iso F H) :
      FiniteLiftGenerated H

namespace FiniteLiftGenerated

/-- Ergonomic name for the host-factor expansion atom. -/
theorem ofExpansion {X : Type w} [Finite X]
    {J : _root_.SimpleGraph X}
    (f : Erdos593.SimpleGraph.NonInducedFactor J G) :
    FiniteLiftGenerated G (privateVertexExpansion J) := by
  let : Fintype X := Fintype.ofFinite X
  exact ofFactorExpansion f

/-- Running-intersection geometry assembles locally host-generated exact
pieces into a host-generated exact restriction of their total edge union.

The geometry supplies only the two permitted gluing cases; the hypothesis on
the listed pieces supplies their local generation witnesses. -/
theorem ofRunningEdgeAssemblyGeometry
    {X I : Type w} (K : TripleSystem X I)
    (pieces : List (Set I))
    (hgeometry : BridgeBlock.RunningEdgeAssemblyGeometry K pieces)
    (hpieces : ∀ S ∈ pieces,
      FiniteLiftGenerated G (K.edgeRestriction S)) :
    FiniteLiftGenerated G (K.edgeRestriction (edgePieceUnion pieces)) := by
  induction pieces with
  | nil =>
      let : IsEmpty (K.EdgeSupport ∅) := ⟨by
        intro x
        rcases x.property with ⟨e, he, _⟩
        exact he⟩
      let : Fintype (K.EdgeSupport ∅) := Fintype.ofFinite _
      exact FiniteLiftGenerated.ofIso
        (FiniteLiftGenerated.ofEdgeless (K.EdgeSupport ∅))
        (edgelessIsoEdgeRestrictionEmpty K)
  | cons S pieces ih =>
      rcases hgeometry with ⟨hprevious, hEdges, hSupports⟩
      have hPrev :
          FiniteLiftGenerated G
            (K.edgeRestriction (edgePieceUnion pieces)) :=
        ih hprevious (fun T hT => hpieces T (by simp [hT]))
      have hS : FiniteLiftGenerated G (K.edgeRestriction S) :=
        hpieces S (by simp)
      rcases hSupports with hDisjoint | ⟨r, hRoot⟩
      · exact FiniteLiftGenerated.ofIso
          (FiniteLiftGenerated.disjointUnion hPrev hS)
          (K.edgeRestrictionUnionIsoDisjointUnion hEdges hDisjoint)
      · exact FiniteLiftGenerated.ofIso
          (FiniteLiftGenerated.amalgam hPrev hS
            (K.edgeSupportLeftRoot hRoot)
            (K.edgeSupportRightRoot hRoot))
          (K.edgeRestrictionUnionIsoOnePointAmalgamation hEdges hRoot)

end FiniteLiftGenerated

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
