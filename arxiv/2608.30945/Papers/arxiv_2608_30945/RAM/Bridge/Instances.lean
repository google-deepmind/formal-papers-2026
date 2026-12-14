/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.MinCostFlow

/-!
# The flow networks of Propositions 3.2, 3.6 and 5.9 as minimum-cost flow instances

The word-RAM programs of `Papers.arxiv_2608_30945.Statement.RunningTime` compute every flow with
the program of Theorem 1.1 of [BCKLPPSS23] (`MinCostFlow.MinCostFlowStatement`). This file fixes
the instances they give it, as values of `MinCostFlow.Instance`, so that the programs and the
proofs about them refer to one definition.

* `essentialFlowInstance`: the vertex-splitting network `H` of the proof of Proposition 3.2.
* `splitCostFlowInstance`: the bipartite network of the proof of Proposition 3.6.
* `matchingFlowInstance`: the network of the matching tests of the proof of Proposition 5.9.

[BCKLPPSS23] computes minimum-cost flows, and the paper uses it also as a maximum-flow algorithm.
A maximum `s`-`t` flow is found in the standard way: add a return arc `(t, s)` of cost `-1` whose
capacity is at least the largest flow value, give every other arc cost `0` and every vertex
demand `0`. A minimum-cost circulation then sends as much flow as possible around the return
arc, and its other arcs carry a maximum `s`-`t` flow.

In every network the arcs have lower capacity `0`. The arcs are listed in a fixed order, so that
arc number `j` of the instance is known to the program that writes it and to the one that reads
the flow.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open MinCostFlow

/-- The arc from `a` to `b` with lower capacity `0`, upper capacity `u` and cost `c`. -/
@[expose] def arc (a b u : ℕ) (c : ℤ) : Edge :=
  ⟨a, b, 0, u, c⟩

/-- The network `H` of the proof of Proposition 3.2 for the vertex `v`, with a return arc.

For `n` vertices and `k` terminals let `K = k + 1`. The node `x_in` is `2x`, `x_out` is `2x + 1`,
`s_in` is `2n` and `s_out` is `2n + 1`. The arcs, in this order:

* the split arcs `(x_in, x_out)` for `x = 0, …, n - 1`, of capacity `K` at `x = v` and `1`
  otherwise;
* the arc `(s_in, v_in)` of capacity `K`;
* the arcs `(x_out, y_in)` of capacity `K` for the edges `(x, y)`, in the order of the
  out-neighbour lists;
* the arcs `(t_out, s_out)` of capacity `K` for the terminals `t`, in their order;
* the return arc `(s_out, s_in)` of capacity `K` and cost `-1`.

Every other arc has cost `0`, and every node has demand `0`. These are the arcs of
`Algorithm.essentialNetwork`, in the same order, followed by the return arc. Every
`s_in`-`s_out` flow has value at most `K`, the capacity of the only arc out of `s_in`. -/
@[expose] def essentialFlowInstance (adj : List (List ℕ)) (ts : List ℕ) (v : ℕ) : Instance :=
  let n := adj.length
  let K := ts.length + 1
  { n := 2 * n + 2
    edges :=
      (List.range n).map (fun x => arc (2 * x) (2 * x + 1) (if x = v then K else 1) 0) ++
        [arc (2 * n) (2 * v) K 0] ++
        (List.range n).flatMap (fun x =>
          (adj.getD x []).map fun y => arc (2 * x + 1) (2 * y) K 0) ++
        ts.map (fun t => arc (2 * t + 1) (2 * n + 1) K 0) ++
        [arc (2 * n + 1) (2 * n) K (-1)]
    demand := List.replicate (2 * n + 2) 0 }

/-- The bipartite network of the proof of Proposition 3.6.

The vertices `0, …, n - 1` keep their numbers, `s_in` is `n` and `s_out` is `n + 1`. The
non-terminals are `ps`, the terminals `ts` with capacities `caps`, the weight of `v` is
`weight v`, the cost of sending a unit from `v` to `t` is `crt v t`, and `ess v` lists the
terminals essential for `v`. Let `W = ∑_{v ∈ ps} weight v`. The arcs, in this order:

* `(s_in, v)` of capacity `weight v` and cost `0`, for `v` in `ps`;
* `(v, t)` of capacity `weight v` and cost `crt v t`, for `v` in `ps` and then `t` in `ess v`;
* `(t, s_out)` of capacity `min c_t W` and cost `0`, for the terminals `t` in their order, where
  `c_t` is the entry of `caps` at the position of `t`.

The demand of `s_in` is `W`, that of `s_out` is `-W`, and every other demand is `0`. In the sign
convention of [BCKLPPSS23] (`MinCostFlow.Instance.Routes`) a flow then sends `W` units from
`s_in` to `s_out`.

The paper gives the arc `(t, s_out)` capacity `c_t`. No flow puts more than `W` units on it, so
`min c_t W` allows the same flows. The minimum keeps the largest capacity at most `n w_max`, as
the factor `log(n w_max)` of the running time of Proposition 3.6 needs. -/
@[expose] def splitCostFlowInstance (n : ℕ) (ps ts caps : List ℕ) (weight : ℕ → ℕ)
    (crt : ℕ → ℕ → ℕ) (ess : ℕ → List ℕ) : Instance :=
  let W := (ps.map weight).sum
  { n := n + 2
    edges :=
      ps.map (fun v => arc n v (weight v) 0) ++
        ps.flatMap (fun v => (ess v).map fun t => arc v t (weight v) (crt v t)) ++
        (ts.zip caps).map (fun tc => arc tc.1 (n + 1) (min tc.2 W) 0)
    demand := (List.range (n + 2)).map fun x =>
      if x = n then (W : ℤ) else if x = n + 1 then -(W : ℤ) else 0 }

/-- The network of a matching test in the proof of Proposition 5.9, with a return arc: a
maximum flow matches the terminals `ts` to the vertices `ps`.

The vertices `0, …, n - 1` keep their numbers, the source is `n` and the sink `n + 1`. The arcs,
in this order:

* `(n, p)` of capacity `1`, for `p` in `ps`;
* `(p, t)` of capacity `1`, for `p` in `ps` and then the out-neighbours `t` of `p` that lie in
  `ts`, in the order of the out-neighbour list;
* `(t, n + 1)` of capacity `1`, for `t` in `ts`;
* the return arc `(n + 1, n)` of capacity `|ts|` and cost `-1`.

Every other arc has cost `0`, and every node has demand `0`. These are the arcs of
`Algorithm.terminalMatching`, in the same order, followed by the return arc. A matching
saturates `ts` exactly when a minimum-cost flow puts `|ts|` units on the return arc. -/
@[expose] def matchingFlowInstance (adj : List (List ℕ)) (ps ts : List ℕ) : Instance :=
  let n := adj.length
  { n := n + 2
    edges :=
      ps.map (fun p => arc n p 1 0) ++
        ps.flatMap (fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => arc p t 1 0) ++
        ts.map (fun t => arc t (n + 1) 1 0) ++
        [arc (n + 1) n ts.length (-1)]
    demand := List.replicate (n + 2) 0 }

end Papers.arxiv_2608_30945.RAM
