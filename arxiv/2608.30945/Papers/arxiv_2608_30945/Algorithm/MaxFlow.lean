/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Maximum flow by shortest augmenting paths

The algorithms of the paper call a maximum-flow algorithm as a black box: to find the essential
terminals of a vertex (Proposition 3.2), to find the matching from pre-terminals to terminals in
`ShiftAssignment` (Algorithm 3), and to find the assignment in the proof of Theorem 2. This file
gives one such algorithm on lists, the shortest-augmenting-path algorithm of Edmonds and Karp
([EdmondsKarp1972], Section 1; [CLRS2009], Section 26.2).

A network has the nodes `0, …, N - 1`, and its capacities are an `N × N` matrix given as the list
of its rows. The algorithm keeps the residual capacities in a matrix of the same shape: pushing `b`
units along the arc `(u, w)` lowers the entry `(u, w)` by `b` and raises the entry `(w, u)` by `b`.
Each round finds a path with the fewest arcs from the source to the sink in the residual network
by breadth-first search, and pushes the least residual capacity on it. The algorithm runs
`N ^ 3 + 1` rounds, and a round without a path changes nothing. Edmonds and Karp bound the number
of augmentations by `N` times the number of arcs, so the residual matrix after these rounds has no
path from the source to the sink.

## Main definitions

* `MaxFlow.maxFlowResidual`: the residual capacities of a maximum flow.
* `MaxFlow.flowOn`, `MaxFlow.maxFlowValue`: the flow on an arc and the value of the flow.

## References

* [CLRS2009] T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009.
* [EdmondsKarp1972] J. Edmonds, R. M. Karp, *Theoretical improvements in algorithmic efficiency
  for network flow problems*, J. ACM 19(2) (1972), 248–264.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

/-- The entry `(u, v)` of a matrix given by its rows, and `0` outside the matrix. -/
@[expose] def entry (a : List (List ℕ)) (u v : ℕ) : ℕ :=
  (a.getD u []).getD v 0

/-- The matrix `a` with `f` applied to its entry `(u, v)`. -/
@[expose] def modifyEntry (a : List (List ℕ)) (u v : ℕ) (f : ℕ → ℕ) : List (List ℕ) :=
  a.modify u fun row => row.modify v f

/-- The `N × N` capacity matrix of the arcs `(u, w, c)`: the capacity of `(u, w)` is the sum of
the `c` over the arcs from `u` to `w`. Arcs with an end outside `0, …, N - 1` are ignored. -/
@[expose] def matrixOfArcs (N : ℕ) (arcs : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  arcs.foldl (fun a arc => modifyEntry a arc.1 arc.2.1 (· + arc.2.2))
    (List.replicate N (List.replicate N 0))

/-- The state of a breadth-first search: which nodes are reached, the parent of every reached node
other than the source, and the last layer of reached nodes. -/
structure Search where
  /-- `reached[w]` says whether `w` is reached. -/
  reached : List Bool
  /-- `parent[w]` is the node from which `w` was reached. -/
  parent : List ℕ
  /-- The nodes reached in the last layer. -/
  layer : List ℕ

/-- The search that has reached only the source `s`. -/
@[expose] def Search.start (N s : ℕ) : Search where
  reached := (List.range N).map (· == s)
  parent := List.replicate N s
  layer := [s]

/-- One layer of breadth-first search in the residual network `res`: every node `w` not yet
reached that has positive residual capacity from a node `u` of the last layer is reached, with
parent the first such `u`. -/
@[expose] def Search.next (res : List (List ℕ)) (S : Search) : Search :=
  S.layer.foldl
    (fun acc u =>
      (List.range res.length).foldl
        (fun acc w =>
          if !(acc.reached.getD w true) && 0 < entry res u w then
            { reached := acc.reached.set w true, parent := acc.parent.set w u,
              layer := acc.layer ++ [w] }
          else acc)
        acc)
    { S with layer := [] }

/-- The breadth-first search from `s` in the residual network `res`, run for `N` layers, where `N`
is the number of nodes. -/
@[expose] def search (res : List (List ℕ)) (s : ℕ) : Search :=
  (Search.next res)^[res.length] (Search.start res.length s)

/-- The path from `s` to `t` in the tree of the search `S`, as its list of nodes from `s` to `t`,
or `none` if `t` is not reached. It follows the parents from `t`, at most `N` times. -/
@[expose] def Search.pathTo (S : Search) (N s t : ℕ) : Option (List ℕ) :=
  if S.reached.getD t false then
    some ((List.range N).foldl
      (fun path _ =>
        match path with
        | u :: _ => if u = s then path else S.parent.getD u s :: path
        | [] => path)
      [t])
  else none

/-- The least residual capacity on the arcs of the path `path`. -/
@[expose] def bottleneck (res : List (List ℕ)) (path : List ℕ) : ℕ :=
  match path.zip path.tail with
  | [] => 0
  | arc :: arcs => arcs.foldl (fun b a => min b (entry res a.1 a.2)) (entry res arc.1 arc.2)

/-- Push the bottleneck capacity `b` of the path `path` along it: the residual capacity of each
arc `(u, w)` of the path drops by `b`, and that of `(w, u)` rises by `b`. -/
@[expose] def augment (res : List (List ℕ)) (path : List ℕ) : List (List ℕ) :=
  let b := bottleneck res path
  (path.zip path.tail).foldl
    (fun r a => modifyEntry (modifyEntry r a.1 a.2 (· - b)) a.2 a.1 (· + b)) res

/-- One round of the algorithm: augment along a shortest path from `s` to `t` in the residual
network, if there is one. -/
@[expose] def augmentStep (s t : ℕ) (res : List (List ℕ)) : List (List ℕ) :=
  match (search res s).pathTo res.length s t with
  | some path => augment res path
  | none => res

/-- The residual capacities of a maximum flow from `s` to `t` in the network with capacity matrix
`cap`: `N ^ 3 + 1` rounds of `augmentStep`, where `N` is the number of nodes. -/
@[expose] def maxFlowResidual (cap : List (List ℕ)) (s t : ℕ) : List (List ℕ) :=
  (augmentStep s t)^[cap.length ^ 3 + 1] cap

/-- The flow on the arc `(u, w)`, for capacities `cap` and residual capacities `res`, in a network
without antiparallel arcs. -/
@[expose] def flowOn (cap res : List (List ℕ)) (u w : ℕ) : ℕ :=
  entry cap u w - entry res u w

/-- The value of a maximum flow from `s` to `t` in the network with capacity matrix `cap`, in a
network without arcs into `s`: the total flow on the arcs out of `s`. -/
@[expose] def maxFlowValue (cap : List (List ℕ)) (s t : ℕ) : ℕ :=
  let res := maxFlowResidual cap s t
  ((List.range cap.length).map (flowOn cap res s)).sum

end Papers.arxiv_2608_30945.MaxFlow

end
