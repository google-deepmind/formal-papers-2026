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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Levi graphs

The Levi graph of a triple system has point-nodes on the left and hyperedge-nodes
on the right, with adjacency given by incidence.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} (F : TripleSystem V E)

/-- Directed point-to-edge incidence before `SimpleGraph.fromRel` symmetrizes it. -/
def incidenceRel : V ⊕ E → V ⊕ E → Prop
  | .inl x, .inr e => F.Inc x e
  | _, _ => False

/-- The bipartite point-edge incidence graph of a triple system. -/
def levi : _root_.SimpleGraph (V ⊕ E) :=
  _root_.SimpleGraph.fromRel F.incidenceRel

@[simp]
theorem levi_adj_point_edge {x : V} {e : E} :
    F.levi.Adj (.inl x) (.inr e) ↔ F.Inc x e := by
  simp [levi, incidenceRel]

@[simp]
theorem levi_adj_edge_point {x : V} {e : E} :
    F.levi.Adj (.inr e) (.inl x) ↔ F.Inc x e := by
  simp [levi, incidenceRel]

@[simp]
theorem not_levi_adj_point_point {x y : V} :
    ¬F.levi.Adj (.inl x) (.inl y) := by
  simp [levi, incidenceRel]

@[simp]
theorem not_levi_adj_edge_edge {e f : E} :
    ¬F.levi.Adj (.inr e) (.inr f) := by
  simp [levi, incidenceRel]

/-- A Levi hyperedge-node has exactly the three point-neighbours incident with
the corresponding hyperedge. -/
-- ARISTOTLE_TARGET B2
theorem levi_edge_neighbor_ncard (e : E) :
    (F.levi.neighborSet (.inr e)).ncard = 3 := by
  rw [show F.levi.neighborSet (.inr e) =
    Set.image (fun x : V => Sum.inl x) {x : V | F.Inc x e} by
      ext x
      cases x <;> simp +decide]
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  exact F.edgeSet_ncard e

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
