/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Mathlib.Data.Int.Init
public import Papers.arxiv_2608_30945.Algorithm.MaxFlow

/-!
# Minimum-cost flow by the primal-dual method

`MinCostSplitAssignment` (Algorithm 1, Proposition 3.6) calls a minimum-cost flow algorithm as a
black box, on a network whose capacities are the weights, which may be exponentially large, and
whose costs are at most a small bound. This file gives the primal-dual algorithm
([AhujaMagnantiOrlin1993], Section 9.8) on the matrices of
`Papers.arxiv_2608_30945.Algorithm.MaxFlow`.

The costs are natural numbers. A residual arc has the cost of its arc, or minus that cost if it is
the reverse of an arc; the network has no antiparallel arcs. Each phase computes the least costs
`d` of residual paths from the source (Bellman–Ford, `N` rounds), and then a maximum flow, by
`MaxFlow.maxFlowResidual`, in the residual network restricted to the arcs `(u, w)` with
`d(w) = d(u) + cost(u, w)`. Each phase that sends flow raises the least cost of a path to the
sink, which lies between `0` and `(N - 1) C` when the costs are at most `C`. So `N (C + 1) + 1`
phases give a maximum flow of minimum cost.

## Main definitions

* `MaxFlow.minCostFlowResidual`: the residual capacities of a minimum-cost maximum flow.

## References

* [AhujaMagnantiOrlin1993] R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory,
  Algorithms, and Applications*, Prentice Hall, 1993.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

/-- The cost of the residual arc `(u, w)`: the cost of the arc `(u, w)` if it is an arc of the
network, and minus the cost of `(w, u)` otherwise. -/
@[expose] def resCost (cap cost : List (List ℕ)) (u w : ℕ) : ℤ :=
  if 0 < entry cap u w then (entry cost u w : ℤ) else -(entry cost w u : ℤ)

/-- One round of Bellman–Ford: relax every residual arc `(u, w)` with positive residual capacity
`res(u, w)`, in the order of `u` and then `w`. `none` is an infinite distance. -/
@[expose] def relax (cap cost res : List (List ℕ)) (d : List (Option ℤ)) : List (Option ℤ) :=
  (List.range res.length).foldl
    (fun d u =>
      match d.getD u none with
      | none => d
      | some du =>
        (List.range res.length).foldl
          (fun d w =>
            if 0 < entry res u w then
              let c := du + resCost cap cost u w
              match d.getD w none with
              | some dw => if c < dw then d.set w (some c) else d
              | none => d.set w (some c)
            else d)
          d)
    d

/-- The least costs of residual paths from `s` (Bellman–Ford, `N` rounds); `none` for nodes not
reached. -/
@[expose] def distances (cap cost res : List (List ℕ)) (s : ℕ) : List (Option ℤ) :=
  (relax cap cost res)^[res.length] ((List.range res.length).map fun v => if v = s then some 0
    else none)

/-- The residual capacities of the arcs `(u, w)` with `d(w) = d(u) + cost(u, w)`, and `0` on the
other arcs. -/
@[expose] def admissible (cap cost res : List (List ℕ)) (d : List (Option ℤ)) : List (List ℕ) :=
  res.mapIdx fun u row => row.mapIdx fun w r =>
    match d.getD u none, d.getD w none with
    | some du, some dw => if dw = du + resCost cap cost u w then r else 0
    | _, _ => 0

/-- One phase: a maximum flow from `s` to `t` on the arcs of least reduced cost, added to the
residual capacities `res`. If `A` is the admissible part of `res` and `A'` its residual
capacities after the maximum flow, the new residual capacities are `res - A + A'`. -/
@[expose] def costPhase (cap cost : List (List ℕ)) (s t : ℕ) (res : List (List ℕ)) :
    List (List ℕ) :=
  let A := admissible cap cost res (distances cap cost res s)
  let A' := maxFlowResidual A s t
  List.zipWith (fun r p => List.zipWith (fun x y => x - y.1 + y.2) r (p.1.zip p.2)) res (A.zip A')

/-- The residual capacities of a minimum-cost maximum flow from `s` to `t`, for capacities `cap`
and costs `cost` at most `C`: `N (C + 1) + 1` phases. -/
@[expose] def minCostFlowResidual (cap cost : List (List ℕ)) (s t C : ℕ) : List (List ℕ) :=
  (costPhase cap cost s t)^[cap.length * (C + 1) + 1] cap

end Papers.arxiv_2608_30945.MaxFlow

end
