/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2608_30945.Statement.Defs

/-!
# Pre-terminals, out-degrees, edge deletion and critical edges

The graph notions that the proofs of Sections 4 and 5 use and that the statements do not: the
pre-terminals `PT(G, S)` (Definition 2.1), out-degrees, the graph `G ∖ e` with one edge deleted,
the graph `G ∖ X` with a set of vertices deleted, and critical edges (Section 4.1). Deleting a
vertex and contracting a pre-terminal, on subtypes, are `deleteVertex` and `contract` of
`Papers.arxiv_2608_30945.Statement.Relaxed`.
-/

public section

namespace Papers.arxiv_2608_30945

variable {V : Type*}

/-- The pre-terminals of `S ⊆ T` (Definition 2.1): the non-terminals `p ∉ T` with an outgoing
edge `(p, t)` to some terminal `t ∈ S`. This is `PT(G, S)`, and `PT(G, T)` is the set of all
pre-terminals. -/
@[expose] def preTerminals (G : Digraph V) (T S : Finset V) : Set V :=
  {p | p ∉ T ∧ ∃ t ∈ S, G.Adj p t}

/-- The out-degree `d⁺(p)` of `p`: the number of its out-neighbours. -/
@[expose] noncomputable def outDegree (G : Digraph V) (p : V) : ℕ :=
  {w | G.Adj p w}.ncard

/-- The graph `G ∖ e` with the edge `e = (a, b)` deleted. -/
@[expose] def deleteEdge (G : Digraph V) (a b : V) : Digraph V where
  Adj x y := G.Adj x y ∧ ¬(x = a ∧ y = b)

/-- The graph `G ∖ X` with the vertices of `X` deleted, on the vertices `{y // y ∉ X}`
(`RoundAndRemove`, Algorithm 5, deletes `S ∪ PT(G, S)`). -/
@[expose] def deleteSet (G : Digraph V) (X : Set V) : Digraph {y // y ∉ X} where
  Adj a b := G.Adj a b

/-- The edge `e = (a, b)` is critical for assigning the non-terminal `v` to the terminal `t`
(Section 4.1): `t` is essential for `v` in `G` but not in `G ∖ e`. -/
@[expose] def IsCritical [DecidableEq V] (G : Digraph V) (T : Finset V) (a b v t : V) : Prop :=
  IsEssential G T t v ∧ ¬IsEssential (deleteEdge G a b) T t v

end Papers.arxiv_2608_30945

end
