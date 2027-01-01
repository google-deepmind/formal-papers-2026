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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.BridgeBlockRestriction
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SingleEdgePieceConstructible

/-!
# Degenerate bridge-free blocks

A bridge-free Levi component containing a hyperedge-node of degree zero cannot
contain any other hyperedge-node.  Its exact ambient edge restriction is
therefore the constructible singleton-edge restriction.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe w

namespace TripleSystem
namespace BridgeBlock

variable {V E : Type w} (F : TripleSystem V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

/-- A bridge-free component containing a degree-zero hyperedge-node contains
no other hyperedge-node. -/
theorem componentHyperedgeSet_eq_singleton_of_edge_degree_zero
    {C : Component F} {e : E} (heC : Sum.inr e ∈ C.supp)
    (hzero : (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 0) :
    componentHyperedgeSet F C = {e} := by
  ext f
  constructor
  · intro hfC
    have hre : (Erdos593.SimpleGraph.bridgeFree F.levi).Reachable
        (Sum.inr e) (Sum.inr f) :=
      C.reachable_of_mem_supp heC hfC
    by_contra hef
    have hnodes : (Sum.inr e : V ⊕ E) ≠ Sum.inr f := by
      intro h
      apply hef
      exact (Sum.inr.inj h).symm
    have hpos : 0 <
        (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) :=
      hre.degree_pos_left hnodes
    omega
  · intro hf
    have hfe : f = e := Set.mem_singleton_iff.mp hf
    subst f
    exact heC

/-- The exact edge restriction represented by a degree-zero hyperedge
component belongs to the constructive class. -/
theorem degreeZeroComponentRestriction_constructible
    {C : Component F} {e : E} (heC : Sum.inr e ∈ C.supp)
    (hzero : (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 0) :
    Constructible (F.edgeRestriction (componentHyperedgeSet F C)) := by
  rw [componentHyperedgeSet_eq_singleton_of_edge_degree_zero F heC hzero]
  exact singletonEdgeRestriction_constructible F e

end BridgeBlock
end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
