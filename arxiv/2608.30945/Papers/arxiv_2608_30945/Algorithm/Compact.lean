/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GraphOps
public import Papers.arxiv_2608_30945.Statement.Instance

/-!
# Recognizing the compact connectivity condition (Lemma A.12)

The test of the proof of Lemma A.12, with the maximum-flow algorithm of
`Papers.arxiv_2608_30945.Algorithm.MaxFlow`. As in the other algorithms, the graph is first
normalized (`normalize`): Section 2 ignores self-loops, parallel edges and edges out of terminals.

* `compactNetwork adj ts v t` is the vertex-splitting network `H_{v,t}` of the proof. The node
  `2 x` is `x_in`, the node `2 x + 1` is `x_out`, the node `2 n` is the source `s_in` and the node
  `2 n + 1` is the sink `s_out`. The split arc of `x` has capacity `k` when `x ∈ {v, t}` and `1`
  otherwise; the arc `(s_in, v_in)`, the arcs of the edges of `G` and the arcs `(t'_out, s_out)`
  have capacity `k`.
* `isCompactConnected adj ts v t` tests whether `v ∈ 𝓒(t)`: the maximum-flow value of `H_{v,t}`
  is `k`.
* `compactAssignmentNetwork adj ts cs` is the bipartite network of the proof: a source `n`, a sink
  `n + 1`, an arc `(n, v)` of capacity `1` for every non-terminal `v`, an arc `(t, n + 1)` of
  capacity `c_t` for every terminal `t`, and an arc `(v, t)` of capacity `1` when `v ∈ 𝓒(t)`.
* `compactConnectivityTest I` first checks `∑_{t ∈ T} c_t = n - k`, then whether the bipartite
  network has maximum-flow value `n - k`.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open MaxFlow

/-- The network `H_{v,t}` of the proof of Lemma A.12 (see the module docstring). -/
@[expose] def compactNetwork (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) : List (List ℕ) :=
  let n := adj.length
  let k := ts.length
  matrixOfArcs (2 * n + 2)
    ((List.range n).map (fun x => (2 * x, 2 * x + 1, if x = v ∨ x = t then k else 1)) ++
      [(2 * n, 2 * v, k)] ++
      (List.range n).flatMap (fun x => (adj.getD x []).map fun y => (2 * x + 1, 2 * y, k)) ++
      ts.map fun t' => (2 * t' + 1, 2 * n + 1, k))

/-- Whether the non-terminal `v` is compact-connected to the terminal `t` (Definition A.6): the
maximum-flow value of `H_{v,t}` from `s_in` to `s_out` is `k` (proof of Lemma A.12). -/
@[expose] def isCompactConnected (adj : List (List ℕ)) (ts : List ℕ) (v t : ℕ) : Bool :=
  maxFlowValue (compactNetwork adj ts v t) (2 * adj.length) (2 * adj.length + 1) == ts.length

/-- The bipartite network of the proof of Lemma A.12 (see the module docstring). -/
@[expose] def compactAssignmentNetwork (adj : List (List ℕ)) (ts cs : List ℕ) :
    List (List ℕ) :=
  let n := adj.length
  let nonterminals := (List.range n).filter (· ∉ ts)
  matrixOfArcs (n + 2)
    (nonterminals.map (fun v => (n, v, 1)) ++
      (ts.zip cs).map (fun tc => (tc.1, n + 1, tc.2)) ++
      nonterminals.flatMap fun v =>
        (ts.filter fun t => isCompactConnected adj ts v t).map fun t => (v, t, 1))

/-- The test of Lemma A.12: whether the graph of `I` satisfies the compact connectivity condition
(Definition A.7) with respect to the capacities of `I`. -/
@[expose] def compactConnectivityTest (I : Instance) : Bool :=
  let adj := normalize I.adj I.terminals
  let n := adj.length
  let k := I.terminals.length
  I.capacities.sum == n - k &&
    maxFlowValue (compactAssignmentNetwork adj I.terminals I.capacities) n (n + 1) == n - k

end Papers.arxiv_2608_30945.Algorithm

end
