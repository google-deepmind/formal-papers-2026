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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Expansion
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Intrinsic

/-!
# Intrinsic bridge property of private-vertex expansions

The private point of each expanded edge is a leaf in the Levi graph, so its
incidence with the corresponding hyperedge-node is an actual bridge.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace TripleSystem

/-- Every expanded hyperedge has the bridge to its private point. -/
-- ARISTOTLE_TARGET F2
theorem privateVertexExpansion_bridgeAtEveryEdge {V : Type u}
    (G : _root_.SimpleGraph V) :
    (privateVertexExpansion G).BridgeAtEveryEdge := by
  intro e
  let x := PrivateVertexExpansion.privateVertex G e
  have hAdj : (privateVertexExpansion G).levi.Adj (.inl x) (.inr e) := by
    simp [x]
  refine ⟨x, hAdj, ?_⟩
  rw [show s(Sum.inl x, Sum.inr e) = s(Sum.inr e, Sum.inl x) from Sym2.eq_swap]
  apply Erdos593.SimpleGraph.isBridge_of_adj_of_unique_neighbor _ hAdj.symm
  intro w hw
  rcases w with y | f
  · exact (not_levi_adj_point_point (privateVertexExpansion G) hw).elim
  · congr 1
    exact (by simpa [x] using hw : e = f).symm

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
