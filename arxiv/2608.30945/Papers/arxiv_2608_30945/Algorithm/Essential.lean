/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.MaxFlow

/-!
# Essential terminals and critical edges, computed

The tests that the algorithms of Sections 4 and 5 make on a graph, computed as the paper computes
them, with the maximum-flow algorithm of `Papers.arxiv_2608_30945.Algorithm.MaxFlow`.

A graph is given as in `Papers.arxiv_2608_30945.Statement.Instance`: the vertices are
`0, …, n - 1`, `adj` is the list of out-neighbour lists, and `ts` the list of terminals. Section 2
assumes that terminals have no outgoing edges, and the algorithms call these functions only on
such graphs.

* `essentialTerminals adj ts v` is the set of terminals essential for `v` (Definition 1.1),
  computed by the method of the proof of Proposition 3.2. It builds the vertex-splitting network
  `H` of that proof (`essentialNetwork`), computes a maximum flow from `s_in` to `s_out`, finds the
  set `Reach` of nodes from which `s_out` can be reached in the residual graph by one search from
  `s_out` in the reverse residual graph (`reachesSink`), and returns the terminals `t` in the
  separator of the tightest minimum cut: `t_out ∈ Reach` and `t_in ∉ Reach` (Lemma 3.1).
* `isEssential adj ts t v` tests whether `t` is among them, for a non-terminal `v`.
* `isCritical adj ts e v t` tests whether the edge `e` is critical for assigning `v` to `t`
  (Section 4.1): `t` is essential for `v` in `G` but not in `G ∖ e`. As in the proof of
  Proposition 5.9, it compares the essential terminals of `v` in `G` and in `G ∖ e`.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open MaxFlow

/-- The graph with the vertex `t` removed: every edge at `t` is deleted. The vertices keep their
numbers. -/
@[expose] def deleteVertex (adj : List (List ℕ)) (t : ℕ) : List (List ℕ) :=
  (adj.map fun row => row.filter (· ≠ t)).set t []

/-- The graph with the edge `(a, b)` deleted. -/
@[expose] def deleteArc (adj : List (List ℕ)) (a b : ℕ) : List (List ℕ) :=
  adj.modify a fun row => row.filter (· ≠ b)

/-- The network `H` of the proof of Proposition 3.2 for the vertex `v`, with `K = k + 1`. Each
vertex `x` has the nodes `x_in = 2x` and `x_out = 2x + 1` and the split arc `(x_in, x_out)` of
capacity `1`, or `K` when `x = v`; the source `s_in = 2n` has the arc `(s_in, v_in)` of capacity
`K`; each edge `(x, y)` gives the arc `(x_out, y_in)` of capacity `K`; and each terminal `t` has
the arc `(t_out, s_out)` of capacity `K` to the sink `s_out = 2n + 1`. -/
@[expose] def essentialNetwork (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : List (List ℕ) :=
  let n := adj.length
  let K := ts.length + 1
  matrixOfArcs (2 * n + 2)
    ((List.range n).map (fun x => (2 * x, 2 * x + 1, if x = v then K else 1)) ++
      [(2 * n, 2 * v, K)] ++
      (List.range n).flatMap (fun x => (adj.getD x []).map fun y => (2 * x + 1, 2 * y, K)) ++
      ts.map fun t => (2 * t + 1, 2 * n + 1, K))

/-- The transpose of a square matrix: the matrix of the network with every arc reversed. -/
@[expose] def transpose (a : List (List ℕ)) : List (List ℕ) :=
  (List.range a.length).map fun w => (List.range a.length).map fun u => entry a u w

/-- The set `Reach` of the proof of Proposition 3.2, as a list of flags indexed by the nodes of
`H`: the nodes from which `s_out` can be reached in the residual graph of the maximum flow. It is
found by one search from `s_out` in the reverse residual graph. -/
@[expose] def reachesSink (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : List Bool :=
  let n := adj.length
  let res := maxFlowResidual (essentialNetwork adj ts v) (2 * n) (2 * n + 1)
  (search (transpose res) (2 * n + 1)).reached

/-- The terminals essential for `v` (Proposition 3.2): the terminals `t` in the separator of the
tightest minimum cut, `t_out ∈ Reach` and `t_in ∉ Reach`. -/
@[expose] def essentialTerminals (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : List ℕ :=
  let R := reachesSink adj ts v
  ts.filter fun t => R.getD (2 * t + 1) false && !R.getD (2 * t) false

/-- Whether the terminal `t` is essential for the non-terminal `v` (Definition 1.1), by
Proposition 3.2. -/
@[expose] def isEssential (adj : List (List ℕ)) (ts : List ℕ) (t v : ℕ) : Bool :=
  !(v ∈ ts) && t ∈ essentialTerminals adj ts v

/-- Whether the edge `e` is critical for assigning `v` to `t` (Section 4.1): `t` is essential for
`v` in `G` but not in `G ∖ e`. -/
@[expose] def isCritical (adj : List (List ℕ)) (ts : List ℕ) (e : ℕ × ℕ) (v t : ℕ) : Bool :=
  isEssential adj ts t v && !isEssential (deleteArc adj e.1 e.2) ts t v

end Papers.arxiv_2608_30945.Algorithm

end
