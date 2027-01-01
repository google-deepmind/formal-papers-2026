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

public import Papers.erdos_593_obligatory_triple_systems.Graph.Bridge
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Levi

/-!
# Intrinsic structural conditions

The finite structural kernel characterizes the constructive class by linearity,
a genuine Levi-graph bridge at each hyperedge-node, and even Berge-cycle length.
A Berge cycle of length `k` is represented by a Levi cycle of length `2 * k`, so
even Berge length is encoded by divisibility of the Levi-cycle length by four.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Every Levi hyperedge-node is incident with an actual bridge edge. -/
def BridgeAtEveryEdge : Prop :=
  ∀ e : E, ∃ x : V,
    s(Sum.inl x, Sum.inr e) ∈ SimpleGraph.bridgeEdges F.levi

/-- Every Berge cycle has even length, expressed on the corresponding Levi cycle. -/
def EvenBergeCycles : Prop :=
  ∀ ⦃z : V ⊕ E⦄ (c : F.levi.Walk z z), c.IsCycle → 4 ∣ c.length

/-- The three intrinsic conditions appearing in the finite classification. -/
def Intrinsic : Prop :=
  F.Linear ∧ F.BridgeAtEveryEdge ∧ F.EvenBergeCycles

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
