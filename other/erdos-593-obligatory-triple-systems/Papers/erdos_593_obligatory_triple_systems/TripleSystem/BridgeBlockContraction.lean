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

public import Papers.erdos_593_obligatory_triple_systems.Graph.BridgeQuotient
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.BridgeBlocks

/-!
# Contracting bridge-free Levi components

Component-local infrastructure for the reverse structural direction.  A
degree-two hyperedge-node in a component of the bridge-free Levi graph is
contracted to an ordinary edge between its two point-neighbours.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

open scoped Sym2

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

namespace BridgeBlock

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableRel F.levi.Adj]

/-- A connected component after all Levi bridges have been deleted. -/
abbrev Component :=
  (Erdos593.SimpleGraph.bridgeFree F.levi).ConnectedComponent

omit [DecidableEq V] [DecidableEq E] in
/-- Every bridge-free Levi component containing an edge incident with `x`
lies in the closed star of the component containing the point-node `x` in the
bridge quotient.  This is the hypergraph-facing running-intersection kernel. -/
theorem component_eq_or_leviBridgeQuotient_adj_of_inc
    {C : Component F} {x : V} {e : E}
    (heC : Sum.inr e ∈ C.supp) (hxe : F.Inc x e) :
    C = (Erdos593.SimpleGraph.bridgeFree F.levi).connectedComponentMk
          (Sum.inl x) ∨
      (Erdos593.SimpleGraph.bridgeQuotient F.levi).Adj C
        ((Erdos593.SimpleGraph.bridgeFree F.levi).connectedComponentMk
          (Sum.inl x)) := by
  exact Erdos593.SimpleGraph.eq_or_bridgeQuotient_adj_of_adj_mem_supp
    F.levi (F.levi_adj_point_edge.mpr hxe) heC

/-- The point-nodes lying in a bridge-free Levi component. -/
abbrev Point (C : Component F) :=
  {x : V // Sum.inl x ∈ C.supp}

/-- Hyperedge-nodes in `C` that genuinely contract to ordinary edges. -/
abbrev ContractibleEdge (C : Component F) :=
  {e : E //
    Sum.inr e ∈ C.supp ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 2}

/-- `C` contains a nonbridge incidence (equivalently, an edge of the
bridge-free Levi graph). -/
def HasIncidence (C : Component F) : Prop :=
  ∃ x : V, ∃ e : E,
    Sum.inl x ∈ C.supp ∧ Sum.inr e ∈ C.supp ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj (Sum.inl x) (Sum.inr e)

/-- Contract every bridge-free degree-two hyperedge-node of `C` to an
ordinary edge between its two point-neighbours. -/
def contractedGraph (C : Component F) : _root_.SimpleGraph (Point F C) where
  Adj x y := x ≠ y ∧ ∃ e : ContractibleEdge F C,
    (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
        (Sum.inl x.val) (Sum.inr e.val) ∧
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
        (Sum.inl y.val) (Sum.inr e.val)
  symm := ⟨by
    rintro x y ⟨hxy, e, hxe, hye⟩
    exact ⟨hxy.symm, e, hye, hxe⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

@[simp]
theorem contractedGraph_adj (C : Component F) (x y : Point F C) :
    (contractedGraph F C).Adj x y ↔
      x ≠ y ∧ ∃ e : ContractibleEdge F C,
        (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
            (Sum.inl x.val) (Sum.inr e.val) ∧
          (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
            (Sum.inl y.val) (Sum.inr e.val) :=
  Iff.rfl

/-- In a component containing a nonbridge incidence, every hyperedge-node
has bridge-free degree two. -/
theorem edge_degree_eq_two_of_hasIncidence
    (hbridge : F.BridgeAtEveryEdge)
    {C : Component F} (hC : HasIncidence F C)
    {e : E} (heC : Sum.inr e ∈ C.supp) :
    (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) = 2 := by
  rcases F.levi_bridgeFree_edge_degree_eq_zero_or_two hbridge e with hzero | htwo
  · rcases hC with ⟨x, f, hxC, hfC, hxf⟩
    have hre : (Erdos593.SimpleGraph.bridgeFree F.levi).Reachable
        (Sum.inr e) (Sum.inl x) :=
      C.reachable_of_mem_supp heC hxC
    have hpos : 0 < (Erdos593.SimpleGraph.bridgeFree F.levi).degree (Sum.inr e) :=
      hre.degree_pos_left (by simp)
    omega
  · exact htwo

/-- Distinct degree-two hyperedge-nodes in one block cannot contract to the
same ordinary edge in a linear triple system. -/
theorem contractibleEdge_unique
    (hlinear : F.Linear)
    {C : Component F} {x y : Point F C}
    (hxy : x ≠ y)
    {e f : ContractibleEdge F C}
    (hxe : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl x.val) (Sum.inr e.val))
    (hye : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl y.val) (Sum.inr e.val))
    (hxf : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl x.val) (Sum.inr f.val))
    (hyf : (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
      (Sum.inl y.val) (Sum.inr f.val)) :
    e = f := by
  have hle : Erdos593.SimpleGraph.bridgeFree F.levi ≤ F.levi := by
    dsimp only [Erdos593.SimpleGraph.bridgeFree]
    exact F.levi.deleteEdges_le _
  apply Subtype.ext
  by_contra hef
  apply hxy
  apply Subtype.ext
  apply hlinear hef
  · apply F.levi_adj_point_edge.mp
    exact hle hxe
  · apply F.levi_adj_point_edge.mp
    exact hle hxf
  · apply F.levi_adj_point_edge.mp
    exact hle hye
  · apply F.levi_adj_point_edge.mp
    exact hle hyf

/-- Adjacency in the contracted graph has a unique hyperedge witness under
linearity. -/
theorem contractedGraph_existsUnique_edge
    (hlinear : F.Linear)
    {C : Component F} {x y : Point F C}
    (hxy : (contractedGraph F C).Adj x y) :
    ∃! e : ContractibleEdge F C,
      (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
          (Sum.inl x.val) (Sum.inr e.val) ∧
        (Erdos593.SimpleGraph.bridgeFree F.levi).Adj
          (Sum.inl y.val) (Sum.inr e.val) := by
  rcases (contractedGraph_adj F C x y).mp hxy with ⟨hne, e, he⟩
  refine ⟨e, he, ?_⟩
  intro f hf
  exact (contractibleEdge_unique F hlinear hne (e := e) (f := f)
    he.1 he.2 hf.1 hf.2).symm

end BridgeBlock

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
