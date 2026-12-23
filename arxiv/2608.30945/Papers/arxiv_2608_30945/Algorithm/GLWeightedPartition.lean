/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GraphOps
public import Papers.arxiv_2608_30945.Algorithm.MinCostFlow
public import Papers.arxiv_2608_30945.Statement.Instance

/-!
# The algorithms `GLWeightedPartition`, `MinCostSplitAssignment` and `RoundAndRemove`

Algorithms 1, 4 and 5 of the paper, the algorithm of Theorems 3 and 4, as functions on the lists of
`Papers.arxiv_2608_30945.Statement.Instance`.

## How the functions read the pseudocode

* **Normalization, recursion and budget** are as for `GLPartition` (see
  `Papers.arxiv_2608_30945.Algorithm.GLPartition`). The proof of Theorem 4 bounds the number of
  recursive calls on a nonempty graph by `|V(G)| + |E(G)|`, and `glWeightedPartition` runs that
  many steps. It returns `none` if the run does not end within this budget or a step fails.
* **`MinCostSplitAssignment`** (Algorithm 1) builds the network `H` on the vertices `0, …, n - 1`,
  the source `s_in = n` and the sink `s_out = n + 1`, and computes a minimum-cost maximum flow with
  `MaxFlow.minCostFlowResidual`. The paper requires `c_v(t) ≤ |V|`, so `S.alive.length` is passed
  as the cost bound; in Algorithm 4 the costs `c_v(t)` count edges among `e_1, …, e_k` and are at
  most `k ≤ |V|`. A flow of value `W` exists exactly when the maximum flow has value `W`, and then
  the minimum-cost maximum flow is a minimum-cost flow of value `W`. Otherwise the function returns
  `none` (Infeasible). The split-assignment is returned as the matrix of the flows on the arcs
  `(v, t)`.
* **The Hall-deficient set** of `RoundAndRemove` (Algorithm 5, line 1) is found as in the proof of
  Proposition 5.9: if some terminal has no neighbouring pre-terminal, its singleton; otherwise
  start with `S = T`, and as long as some `t ∈ S` leaves a set `S \ {t}` that no matching
  saturates, remove the first such `t` and scan again. This removes at most `|T|` terminals.
* **Choices.** The functions take the first candidate: the first terminal of capacity zero, the
  first pre-terminal of out-degree one, the secondary edge to the first other out-neighbour, the
  first `e_i` that is not critical for any pair with positive weight, and `t_S` the first terminal
  of `S`.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open MaxFlow

/-- The state of `GLWeightedPartition` between two recursive calls. -/
structure GLWState where
  /-- The current graph, on the original vertex numbers; removed vertices have no edges. -/
  adj : List (List ℕ)
  /-- The vertices of the current graph. -/
  alive : List ℕ
  /-- The current terminals. -/
  terminals : List ℕ
  /-- Their current (residual) capacities. -/
  capacities : List ℕ
  /-- The weights: the `v`-th entry is `w_v`. -/
  weights : List ℕ
  /-- The parts found so far: the `v`-th entry is the terminal of the part of a removed vertex
  `v`. -/
  part : List ℕ

/-- A matching oracle: given an adjacency list `adj`, candidate pre-terminals `ps`, and terminals
`ts`, returns `some M` for a saturating matching listed in the order of `ts`, or `none` if no
matching from `ps` saturates `ts` (same signature as `terminalMatching`). -/
abbrev MatchingOracle : Type :=
  List (List ℕ) → List ℕ → List ℕ → Option (List (ℕ × ℕ))

/-- A minimum-cost split-assignment oracle: given a state `S` and a cost function `crt`, returns
`some α` for a minimum-cost flow-essential split-assignment matrix, or `none` if infeasible (same
signature as `GLWState.minCostSplitAssignment`). -/
abbrev SplitAssignmentOracle : Type :=
  GLWState → (ℕ → ℕ → ℕ) → Option (List (List ℕ))

namespace GLWState

variable (S : GLWState)

/-- The non-terminals of the current graph. -/
@[expose] def nonterminals : List ℕ :=
  S.alive.filter (· ∉ S.terminals)

/-- Remove the `i`-th terminal `t`, of capacity zero, and make `V_t = {t}` (Algorithm 4,
lines 3–8). -/
@[expose] def removeTerminal (i : ℕ) : GLWState :=
  let t := S.terminals.getD i 0
  { S with
    adj := deleteVertex S.adj t
    alive := S.alive.erase t
    terminals := S.terminals.eraseIdx i
    capacities := S.capacities.eraseIdx i
    part := S.part.set t t }

/-- Contract the pre-terminal `p` of out-degree one into its terminal `t`, lower the capacity of
`t` by `w_p`, and put `p` into the part of `t` (Algorithm 4, lines 9–14). -/
@[expose] def contract (p t : ℕ) : GLWState :=
  { S with
    adj := contractInto S.adj p t
    alive := S.alive.erase p
    capacities := S.capacities.modify (S.terminals.idxOf t) (· - S.weights.getD p 0)
    part := S.part.set p t }

/-- The criticality cost `c_v(t)` (Definition 4.10, Algorithm 4, line 17): the number of edges
among the secondary edges `E = [e_1, …, e_k]` that are critical for assigning `v` to `t`. -/
@[expose] def criticalityCost (E : List (ℕ × ℕ)) (v t : ℕ) : ℕ :=
  (E.filter fun e => isCritical S.adj S.terminals e v t).length

/-- `MinCostSplitAssignment(G, T, c, w, crt)` (Algorithm 1): a minimum-cost flow-essential
split-assignment, as the matrix whose entry `(v, t)` is `α(v, t)`, or `none` (Infeasible). The
costs `crt` must be at most `|V|` (`S.alive.length`). -/
@[expose] def minCostSplitAssignment (crt : ℕ → ℕ → ℕ) : Option (List (List ℕ)) :=
  let n := S.adj.length
  let weight (v : ℕ) : ℕ := S.weights.getD v 0
  let pairs := S.nonterminals.flatMap fun v =>
    (S.terminals.filter fun t => isEssential S.adj S.terminals t v).map (v, ·)
  let cap := matrixOfArcs (n + 2)
    (S.nonterminals.map (fun v => (n, v, weight v)) ++
      pairs.map (fun vt => (vt.1, vt.2, weight vt.1)) ++
      (S.terminals.zip S.capacities).map (fun tc => (tc.1, n + 1, tc.2)))
  let cost := matrixOfArcs (n + 2) (pairs.map fun vt => (vt.1, vt.2, crt vt.1 vt.2))
  let res := minCostFlowResidual cap cost n (n + 1) S.alive.length
  if ((List.range (n + 2)).map (flowOn cap res n)).sum = (S.nonterminals.map weight).sum then
    some ((List.range n).map fun v => (List.range n).map fun t => flowOn cap res v t)
  else none

/-- Algorithm 4, lines 15–21, parameterized by a split-assignment oracle `assignOracle`: with the
matching `M` saturating `T`, choose the secondary edges, compute a minimum-cost split-assignment
`α` for the criticality cost via `assignOracle`, and delete the first secondary edge that is not
critical for any pair `(v, t)` with `α(v, t) > 0`. -/
@[expose] def removeSafeEdgeWith (assignOracle : SplitAssignmentOracle)
    (M : List (ℕ × ℕ)) : Option GLWState := do
  let E ← secondaryEdges S.adj M
  let α ← assignOracle S (S.criticalityCost E)
  let e ← E.find? fun e => S.nonterminals.all fun v => S.terminals.all fun t =>
    !(0 < entry α v t && isCritical S.adj S.terminals e v t)
  some { S with adj := deleteArc S.adj e.1 e.2 }

/-- Algorithm 4, lines 15–21: with the matching `M` saturating `T`, choose the secondary edges,
compute a minimum-cost split-assignment `α` for the criticality cost, and delete the first
secondary edge that is not critical for any pair `(v, t)` with `α(v, t) > 0`. -/
@[expose] def removeSafeEdge (M : List (ℕ × ℕ)) : Option GLWState :=
  S.removeSafeEdgeWith GLWState.minCostSplitAssignment M

/-- An inclusion-minimal nonempty set `S ⊆ T` that no matching from the pre-terminals saturates
(Algorithm 5, line 1), parameterized by a matching oracle `matchOracle`: the singleton of the first
terminal with no neighbouring pre-terminal if there is one, and otherwise the result of removing
from `T`, one at a time, the first terminal whose removal leaves a set that no matching
saturates. -/
@[expose] def hallDeficientSetWith (matchOracle : MatchingOracle) : List ℕ :=
  let shrink (D : List ℕ) : List ℕ :=
    match D.find? (fun t => (matchOracle S.adj S.nonterminals (D.erase t)).isNone) with
    | some t => D.erase t
    | none => D
  match S.terminals.find? (fun t => S.nonterminals.all fun p => t ∉ S.adj.getD p []) with
  | some t => [t]
  | none => shrink^[S.terminals.length] S.terminals

/-- An inclusion-minimal nonempty set `S ⊆ T` that no matching from the pre-terminals saturates
(Algorithm 5, line 1), found as in the proof of Proposition 5.9: the singleton of the first
terminal with no neighbouring pre-terminal if there is one, and otherwise the result of removing
from `T`, one at a time, the first terminal whose removal leaves a set that no matching
saturates. -/
@[expose] def hallDeficientSet : List ℕ :=
  S.hallDeficientSetWith terminalMatching

/-- `RoundAndRemove` (Algorithm 5), parameterized by a matching oracle `matchOracle`: with the
Hall-deficient set `D` and its first terminal `t_D`, match `D \ {t_D}` to the pre-terminals
`PT(G, D)`, make `V_{t_D} = {t_D}` and `V_t = {t, M(t)}`, and remove `D ∪ PT(G, D)`
(Algorithm 4, lines 22–25). -/
@[expose] def roundAndRemoveWith (matchOracle : MatchingOracle) : Option GLWState := do
  let D := S.hallDeficientSetWith matchOracle
  let tD := D.headD 0
  let pts := S.nonterminals.filter fun p => (S.adj.getD p []).any (· ∈ D)
  let M ← matchOracle S.adj pts (D.erase tD)
  let kept := (S.terminals.zip S.capacities).filter (·.1 ∉ D)
  some { S with
    adj := deleteVertices S.adj (D ++ pts)
    alive := S.alive.filter (· ∉ D ++ pts)
    terminals := kept.map (·.1)
    capacities := kept.map (·.2)
    part := M.foldl (fun part pt => (part.set pt.2 pt.2).set pt.1 pt.2) (S.part.set tD tD) }

/-- `RoundAndRemove` (Algorithm 5): with the Hall-deficient set `D` and its first terminal `t_D`,
match `D \ {t_D}` to the pre-terminals `PT(G, D)`, make `V_{t_D} = {t_D}` and `V_t = {t, M(t)}`, and
remove `D ∪ PT(G, D)` (Algorithm 4, lines 22–25). -/
@[expose] def roundAndRemove : Option GLWState :=
  S.roundAndRemoveWith terminalMatching

/-- The body of one call of `GLWeightedPartition` (Algorithm 4), parameterized by a matching oracle
`matchOracle` and a minimum-cost split-assignment oracle `assignOracle`, up to its recursive call.
On the empty graph (lines 1–2) it changes nothing. -/
@[expose] def stepWith (matchOracle : MatchingOracle)
    (assignOracle : SplitAssignmentOracle) : Option GLWState :=
  if S.alive = [] then some S
  else
    match S.capacities.findIdx? (· = 0) with
    | some i => some (S.removeTerminal i)
    | none =>
      match findLeaf S.adj S.terminals S.nonterminals with
      | some p => some (S.contract p ((S.adj.getD p []).headD 0))
      | none =>
        match matchOracle S.adj S.nonterminals S.terminals with
        | some M => S.removeSafeEdgeWith assignOracle M
        | none => S.roundAndRemoveWith matchOracle

/-- The body of one call of `GLWeightedPartition` (Algorithm 4), up to its recursive call. On the
empty graph (lines 1–2) it changes nothing. -/
@[expose] def step : Option GLWState :=
  S.stepWith terminalMatching GLWState.minCostSplitAssignment

end GLWState

/-- The state at the first call of `GLWeightedPartition` on the instance `I`. -/
@[expose] def initialWState (I : WeightedInstance) : GLWState where
  adj := normalize I.adj I.terminals
  alive := List.range I.adj.length
  terminals := I.terminals
  capacities := I.capacities
  weights := I.weights
  part := List.replicate I.adj.length 0

/-- The bound `|V(G)| + |E(G)|` on the number of recursive calls of `GLWeightedPartition` on a
nonempty graph (proof of Theorem 4). -/
@[expose] def glWeightedBudget (I : WeightedInstance) : ℕ :=
  I.adj.length + numEdges (normalize I.adj I.terminals)

/-- `GLWeightedPartition(G, T, c, w)` (Algorithm 4), parameterized by a matching oracle
`matchOracle` and a minimum-cost split-assignment oracle `assignOracle`: the list whose `v`-th
entry is the terminal of the part of `v`, or `none` if the run does not end within its budget. -/
@[expose] def glWeightedPartitionWith (matchOracle : MatchingOracle)
    (assignOracle : SplitAssignmentOracle) (I : WeightedInstance) : Option (List ℕ) :=
  match (fun s : Option GLWState =>
      s.bind fun S => S.stepWith matchOracle assignOracle)^[glWeightedBudget I]
      (some (initialWState I)) with
  | some S => if S.alive = [] then some S.part else none
  | none => none

/-- `GLWeightedPartition(G, T, c, w)` (Algorithm 4): the list whose `v`-th entry is the terminal of
the part of `v`, or `none` if the run does not end within its budget. -/
@[expose] def glWeightedPartition (I : WeightedInstance) : Option (List ℕ) :=
  glWeightedPartitionWith terminalMatching GLWState.minCostSplitAssignment I

/-- `GLWeightedPartition` with oracles `matchOracle` and `assignOracle`, with the empty list for
`none`. -/
@[expose] def glWeightedSolveWith (matchOracle : MatchingOracle)
    (assignOracle : SplitAssignmentOracle) (I : WeightedInstance) : List ℕ :=
  (glWeightedPartitionWith matchOracle assignOracle I).getD []

/-- The algorithm of Theorems 3 and 4: `GLWeightedPartition`, with the empty list for `none`. -/
@[expose] def glWeightedSolve (I : WeightedInstance) : List ℕ :=
  glWeightedSolveWith terminalMatching GLWState.minCostSplitAssignment I

end Papers.arxiv_2608_30945.Algorithm

end
