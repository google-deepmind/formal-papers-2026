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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportForestOrderBridge
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportTailDegree
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftFiniteLiftGenerated

/-!
# Finite-generation endpoint from acyclic base-fibre support overlap

An acyclic active base-fibre support-overlap graph has a leaf-elimination
order.  That order supplies the tail-degree-one compatibility required by the
generic host-relative finite-generation assembly theorem.

The acyclicity hypothesis remains explicit: it is not inferred from linearity
alone.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- A finite linear sequence-lift restriction with acyclic active base-fibre
support overlap is host-relatively finitely generated. -/
theorem edgeRestriction_finiteLiftGenerated_of_linear_of_supportOverlapAcyclic
    {S : Set (Edge G)} (hS : S.Finite)
    (hlinear : ((system G).edgeRestriction S).Linear)
    (hacyclic : (baseFiberSupportOverlapGraph S).IsAcyclic) :
    TripleSystem.FiniteLiftGenerated G ((system G).edgeRestriction S) := by
  obtain ⟨nodes, hnodup, hcover, hdegree⟩ :=
    exists_baseFiberSupportTailAtMostOneNeighbor_order_of_supportOverlapAcyclic
      hS hacyclic
  exact
    edgeRestriction_finiteLiftGenerated_of_linear_of_baseFiberAssembly
      hS hlinear nodes
      (edgePieceUnion_baseFiber_eq_of_baseNode_mem nodes hcover)
      (baseFiberAssemblyCompatible_of_linear_of_nodup_of_tailAtMostOneNeighbor
        hlinear hnodup hdegree)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
