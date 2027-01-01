/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.Essential

/-!
# Operations shared by the unweighted and the weighted algorithms

`GLPartition` (Algorithm 2) and `GLWeightedPartition` (Algorithm 4) act on a graph in the same
ways: they normalize it (Section 2), contract a pre-terminal into a terminal (Definition 2.1),
find a matching from pre-terminals to terminals, and choose secondary edges. This file gives these
operations on out-neighbour lists, with the vertices `0, …, n - 1` keeping their numbers.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open MaxFlow

/-- The graph without self-loops, parallel edges, edges out of terminals, and out-neighbours that
are not vertices (Section 2). -/
@[expose] def normalize (adj : List (List ℕ)) (ts : List ℕ) : List (List ℕ) :=
  adj.mapIdx fun u row =>
    if u ∈ ts then [] else (row.filter fun w => w < adj.length ∧ w ≠ u).eraseDups

/-- The number of edges of a graph given by out-neighbour lists. -/
@[expose] def numEdges (adj : List (List ℕ)) : ℕ :=
  (adj.map List.length).sum

/-- The graph with the pre-terminal `v` contracted into the terminal `t` (Definition 2.1): `v` loses
its edges, every edge into `v` is redirected to `t`, and repeated edges are removed. -/
@[expose] def contractInto (adj : List (List ℕ)) (v t : ℕ) : List (List ℕ) :=
  (adj.map fun row => (row.map fun u => if u = v then t else u).eraseDups).set v []

/-- The graph with the vertices `xs` removed: every edge at a vertex of `xs` is deleted. -/
@[expose] def deleteVertices (adj : List (List ℕ)) (xs : List ℕ) : List (List ℕ) :=
  adj.mapIdx fun u row => if u ∈ xs then [] else row.filter (· ∉ xs)

/-- The first vertex among `vs` that is a pre-terminal of out-degree one, that is, whose only
out-neighbour is a terminal of `ts`. -/
@[expose] def findLeaf (adj : List (List ℕ)) (ts vs : List ℕ) : Option ℕ :=
  vs.find? fun v => match adj.getD v [] with
    | [t] => t ∈ ts
    | _ => false

/-- A matching `(p_1, t_1), …, (p_r, t_r)` that saturates the terminals `ts = [t_1, …, t_r]`, with
each `p_i` among the vertices `ps` and an edge `(p_i, t_i)`. It is found by a maximum flow from a
source `n` through `ps` and `ts` to a sink `n + 1`, with unit capacities, and is `none` if no
matching saturates `ts`. -/
@[expose] def terminalMatching (adj : List (List ℕ)) (ps ts : List ℕ) :
    Option (List (ℕ × ℕ)) :=
  let n := adj.length
  let arcs := ps.map (fun p => (n, p, 1)) ++
    ps.flatMap (fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)) ++
    ts.map (fun t => (t, n + 1, 1))
  let cap := matrixOfArcs (n + 2) arcs
  let res := maxFlowResidual cap n (n + 1)
  ts.mapM fun t => (ps.find? fun p => 0 < flowOn cap res p t).map (·, t)

/-- The secondary edges `e_i = (p_i, q_i)` of a matching `[(p_1, t_1), …, (p_k, t_k)]`
(Algorithm 3, line 2, and Algorithm 4, line 16): `q_i` is the first out-neighbour of `p_i` other
than `t_i`. It is `none` if some `p_i` has no other out-neighbour. -/
@[expose] def secondaryEdges (adj : List (List ℕ)) (M : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  M.mapM fun pt => ((adj.getD pt.1 []).find? (· ≠ pt.2)).map (pt.1, ·)

end Papers.arxiv_2608_30945.Algorithm

end
