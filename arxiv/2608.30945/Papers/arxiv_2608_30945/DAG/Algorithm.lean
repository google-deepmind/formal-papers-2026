/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Instance

/-!
# `GLDAGPartition` (Algorithm 6)

This file defines `glDAGPartition : WeightedInstance → List ℕ`, following `GLDAGPartition`
(Algorithm 6 of Section 6 of Hajiaghayi, JafariRaviz, Kaviani and Mohammadkhani,
arXiv:2608.30945v1) step by step.

## Fixed deterministic choices

Every nondeterministic choice in Algorithm 6 is fixed as follows so that a word-RAM implementation
can match `glDAGPartition` exactly:

* **Ignoring edges out of terminals.** Following Section 2, any outgoing edge `(t, w)` from a
  terminal `t ∈ T` is ignored both when computing the canonical topological order and when building
  the in-neighbour lists.
* **Canonical topological order (`canonicalTopoOrder`).** Computed by Kahn's algorithm with a FIFO
  queue on the non-terminals `V \ T` (ignoring edges out of or into `T`), initialized with the
  non-terminals of non-terminal in-degree `0` in ascending vertex order `0, 1, …, n - 1`. When a
  vertex `u` is dequeued, its out-neighbours `w` are scanned in the order of `adj[u]`, decrementing
  `inDeg[w]` for each non-terminal `w < n` and appending `w` to the back of the queue when its
  in-degree reaches `0`. After all non-terminals are emitted, `I.terminals` (`t_1, …, t_k`) is
  appended at the end.
* **Active terminal selection (`firstActiveTerminal`).** `Pick t_i ∈ T_active` always chooses the
  active terminal of least index `i` in `I.terminals` with positive residual capacity `ĉ_{t_i} > 0`.
* **Heap extraction (`extractMinUnused`).** `ExtractMin(H_i)` skipping used entries (`χ_p = true`)
  returns the unused vertex `p ∈ H_i` minimizing `order.idxOf p`. Since `order` lists each vertex
  once, this minimizer is unique and independent of heap tie-breaking or duplicate entries.
* **Loop budget.** The contraction loop runs `dagStep` for `I.n` iterations (at most `|V \ T| ≤ n`
  contractions occur, each decrementing `r` by `1`; once `r = 0`, `dagStep` is the identity).
* **Output.** The returned list has length `I.n`; its `v`-th entry is the terminal of `v`'s part.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

/-! ### Phase 1: Canonical topological order via Kahn's algorithm -/

/-- Non-terminal in-degrees of vertices `0, …, n - 1`: `inDeg[w]` counts the occurrences of a
non-terminal `w < n` across the out-neighbour lists `adj[u]` of non-terminals `u < n`. Edges out
of terminals are ignored. -/
@[expose] def nonTerminalInDegrees (adj : List (List ℕ)) (ts : List ℕ) : List ℕ :=
  let n := adj.length
  (List.range n).foldl (fun inDeg u =>
    if ts.contains u then inDeg
    else (adj.getD u []).foldl (fun acc w =>
      if w < n ∧ !(ts.contains w) then acc.set w (acc.getD w 0 + 1) else acc) inDeg)
    (List.replicate n 0)

/-- The state of Kahn's topological-sort loop on the non-terminals. -/
structure KahnState where
  /-- FIFO queue of ready non-terminals (in-degree `0`). -/
  queue : List ℕ
  /-- Current remaining non-terminal in-degrees of vertices `0, …, n - 1`. -/
  inDeg : List ℕ
  /-- Emitted non-terminals in reverse order. -/
  revOrder : List ℕ

/-- Relax the out-neighbours of a dequeued non-terminal in Kahn's algorithm: decrement `inDeg[w]`
for each non-terminal `w < n`, and append `w` to the back of the FIFO queue when its in-degree
drops from `1` to `0`. -/
@[expose] def kahnRelaxNeighbors (n : ℕ) (ts : List ℕ) (neighbors : List ℕ)
    (inDeg queue : List ℕ) : List ℕ × List ℕ :=
  neighbors.foldl (fun acc w =>
    if w < n ∧ !(ts.contains w) then
      let d := acc.1.getD w 0
      let inDeg' := acc.1.set w (d - 1)
      let queue' := if d == 1 then acc.2 ++ [w] else acc.2
      (inDeg', queue')
    else acc) (inDeg, queue)

/-- One step of Kahn's algorithm: pop the front vertex of the FIFO queue, relax its outgoing edges
to non-terminals, and record it in `revOrder`. -/
@[expose] def kahnStep (adj : List (List ℕ)) (ts : List ℕ) (st : KahnState) : KahnState :=
  match st.queue with
  | [] => st
  | u :: rest =>
    let res := kahnRelaxNeighbors adj.length ts (adj.getD u []) st.inDeg rest
    { queue := res.2, inDeg := res.1, revOrder := u :: st.revOrder }

/-- Initial state of Kahn's algorithm: queue holds all non-terminals of non-terminal in-degree `0`
in ascending vertex order `0, …, n - 1`. -/
@[expose] def initKahnState (adj : List (List ℕ)) (ts : List ℕ) : KahnState :=
  let inDeg := nonTerminalInDegrees adj ts
  let q := (List.range adj.length).filter fun v => !(ts.contains v) && inDeg.getD v 0 == 0
  { queue := q, inDeg := inDeg, revOrder := [] }

/-- Canonical topological order of `(adj, ts)` (Definition 6.2): Kahn's algorithm with a FIFO queue
on the non-terminals (ignoring edges out of terminals), followed by `ts` in order `t_1, …, t_k`. -/
@[expose] def canonicalTopoOrder (adj : List (List ℕ)) (ts : List ℕ) : List ℕ :=
  let final := (kahnStep adj ts)^[adj.length] (initKahnState adj ts)
  final.revOrder.reverse ++ ts

/-! ### Phase 2: `GLDAGPartition` (Algorithm 6) -/

/-- Reverse adjacency list restricted to non-terminal sources: for each vertex `v < n`, entry `v`
lists the non-terminals `u < n` (`u ∉ ts`) that have `v ∈ adj[u]`. Edges out of terminals are
ignored. -/
@[expose] def nonTerminalInNeighbors (adj : List (List ℕ)) (ts : List ℕ) : List (List ℕ) :=
  let n := adj.length
  (List.range n).foldl (fun acc u =>
    if ts.contains u then acc
    else (adj.getD u []).foldl (fun acc' v =>
      if v < n then acc'.set v (u :: acc'.getD v []) else acc') acc)
    (List.replicate n [])

/-- The five maintained objects of `GLDAGPartition` (Algorithm 6, Section 6.1):
current parts `part`, used flags `used` (`χ`), residual capacities `remCap` (`ĉ`),
candidate heaps `heaps` (`H_i`), and remaining non-terminal count `rem` (`r`). -/
structure DAGState where
  /-- `part[v]` is the terminal of `v`'s part (initialized so `part[t] = t` for terminals). -/
  part : List ℕ
  /-- `used[v]` is `true` for terminals and already-contracted non-terminals (`χ_v`). -/
  used : List Bool
  /-- `remCap[i]` is the residual capacity `ĉ_{t_i}` of terminal `t_i`. -/
  remCap : List ℕ
  /-- `heaps[i]` stores the pre-terminals (and possibly stale entries) of part `V_i` (`H_i`). -/
  heaps : List (List ℕ)
  /-- `rem` is the number `r` of non-terminals not yet contracted. -/
  rem : ℕ

/-- Initialization of `GLDAGPartition` (Algorithm 6, lines 2–8): `V_i = {t_i}`, `ĉ_{t_i} = c_{t_i}`,
`H_i` holds the non-terminal in-neighbours of `t_i`, `r = |V \ T|`, and `χ_v = false` for
non-terminals (`true` for terminals). -/
@[expose] def initDAGState (I : WeightedInstance) (inAdj : List (List ℕ)) : DAGState :=
  let n := I.adj.length
  { part := List.range n
    used := (List.range n).map fun v => I.terminals.contains v
    remCap := I.capacities
    heaps := I.terminals.map fun t => inAdj.getD t []
    rem := (List.range n).countP fun v => !(I.terminals.contains v) }

/-- Pick the active terminal of least index `i` with positive residual capacity `ĉ_{t_i} > 0`
(Algorithm 6, line 10). -/
@[expose] def firstActiveTerminal (remCap : List ℕ) : Option ℕ :=
  (List.range remCap.length).find? fun i => 0 < remCap.getD i 0

/-- Extract the earliest unused pre-terminal from `h` with respect to `rank` (Algorithm 6, lines
11–12: `ExtractMin(H_i)` skipping stale entries with `χ_p = true`). -/
@[expose] def extractMinUnused (rank : ℕ → ℕ) (used : List Bool) (h : List ℕ) : Option ℕ :=
  (h.filter fun v => !(used.getD v true)).foldl (fun best v =>
    match best with
    | none => some v
    | some b => if rank v < rank b then some v else some b) none

/-- One contraction iteration of `GLDAGPartition` (Algorithm 6, lines 9–17): while `r > 0`, pick
the first active terminal `t_i`, extract the earliest unused pre-terminal `p` of `V_i`, add `p` to
`V_i`, decrease `ĉ_{t_i}` by `w_p`, mark `p` as used, decrement `r`, and push all non-terminal
in-neighbours of `p` into `H_i`. -/
@[expose] def dagStep (I : WeightedInstance) (rank : ℕ → ℕ) (inAdj : List (List ℕ))
    (st : DAGState) : DAGState :=
  if st.rem = 0 then st
  else
    match firstActiveTerminal st.remCap with
    | none => st
    | some i =>
      let t := I.terminals.getD i 0
      match extractMinUnused rank st.used (st.heaps.getD i []) with
      | none => st
      | some p =>
        { part := st.part.set p t
          used := st.used.set p true
          remCap := st.remCap.set i (st.remCap.getD i 0 - I.weights.getD p 0)
          heaps := st.heaps.set i (inAdj.getD p [] ++ st.heaps.getD i [])
          rem := st.rem - 1 }

/-- **`GLDAGPartition` (Algorithm 6).** Computes a weighted Győri–Lovász partition of a
`k`-`T`-connected DAG, returning the list whose `v`-th entry is the terminal of `v`'s part. -/
@[expose] def glDAGPartition (I : WeightedInstance) : List ℕ :=
  let order := canonicalTopoOrder I.adj I.terminals
  let rank := fun v => order.idxOf v
  let inAdj := nonTerminalInNeighbors I.adj I.terminals
  let init := initDAGState I inAdj
  let final := (dagStep I rank inAdj)^[I.n] init
  final.part

end Papers.arxiv_2608_30945

end
