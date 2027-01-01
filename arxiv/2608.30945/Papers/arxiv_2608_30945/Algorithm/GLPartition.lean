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
# The algorithms `GLPartition` and `ShiftAssignment`

Algorithms 2 and 3 of the paper, and the algorithm of Theorems 1 and 2 built on them, as
functions on the lists of `Papers.arxiv_2608_30945.Statement.Instance`.

## How the functions read the pseudocode

* **Normalization.** Section 2 assumes that the graph has no self-loops or parallel edges and that
  terminals have no outgoing edges. `normalize` makes the input graph so: it drops the
  out-neighbours of terminals, self-loops, repeated out-neighbours, and out-neighbours that are
  not vertices. The out-degree `d^+(v)` is then the length of the out-neighbour list of `v`.
* **Recursion as a loop.** Each call of `GLPartition` either returns or makes one recursive call
  and then adds a vertex to one part. Adding the vertex before the call gives the same partition.
  So `glPartition` runs the body of one call (`glStep`) again and again on a state (`GLState`) that
  holds the current graph, terminals, capacities and assignment, and the parts found so far. The
  vertices keep their numbers: a removed vertex leaves the list `alive` and loses all its edges.
* **Budgets.** The proof of Theorem 6 shows that there are at most `|V(G)| + |E(G)|` recursive
  calls on a nonempty graph, and the proof of Lemma 4.5 that the while loop of `ShiftAssignment`
  shifts at most `k |V \ T|` times. The functions run exactly these numbers of steps, plus one
  final test in `ShiftAssignment`. They return `none` if the budget runs out or a step finds no
  matching or no secondary edge. Theorem 6 says this never happens when the input meets its
  hypotheses.
* **Choices.** Where the pseudocode says "choose", the functions take the first candidate: the
  first terminal of capacity zero, the first pre-terminal of out-degree one (by vertex number),
  the secondary edge to the first other out-neighbour, the first vertex `v_i` for which `e_i` is
  critical, the first non-critical edge among `e_1, …, e_k`, and the cycle reached from `t_1` in the
  reassignment graph. The matching comes from one maximum flow.
* **The reassignment graph.** Its vertex `t_i` has the single incoming edge from `σ(v_i)`, labelled
  `v_i`. Following incoming edges backwards from `t_1` for `k` steps reaches a cycle, and the shift
  sets `σ(v_i) = t_i` for every `t_i` on it.
-/

public section

namespace Papers.arxiv_2608_30945.Algorithm

open MaxFlow

/-- The state of `GLPartition` between two recursive calls. -/
structure GLState where
  /-- The current graph, on the original vertex numbers; removed vertices have no edges. -/
  adj : List (List ℕ)
  /-- The vertices of the current graph. -/
  alive : List ℕ
  /-- The current terminals. -/
  terminals : List ℕ
  /-- Their current capacities. -/
  capacities : List ℕ
  /-- The current assignment: the `v`-th entry is `σ(v)`. -/
  assignment : List ℕ
  /-- The parts found so far: the `v`-th entry is the terminal of the part of a removed vertex
  `v`. -/
  part : List ℕ

namespace GLState

variable (S : GLState)

/-- The non-terminals of the current graph. -/
@[expose] def nonterminals : List ℕ :=
  S.alive.filter (· ∉ S.terminals)

/-- Remove the `i`-th terminal `t_i`, of capacity zero, and make `V_i = {t_i}` (Algorithm 2,
lines 3–8). -/
@[expose] def removeTerminal (i : ℕ) : GLState :=
  let t := S.terminals.getD i 0
  { S with
    adj := deleteVertex S.adj t
    alive := S.alive.erase t
    terminals := S.terminals.eraseIdx i
    capacities := S.capacities.eraseIdx i
    part := S.part.set t t }

/-- Contract the pre-terminal `v` of out-degree one into its terminal `t`, lower the capacity of
`t` by one, and put `v` into the part of `t` (Algorithm 2, lines 9–15). Contracting removes `v`,
redirects every edge into `v` to `t`, and removes repeated edges (Definition 2.1). -/
@[expose] def contract (v t : ℕ) : GLState :=
  { S with
    adj := contractInto S.adj v t
    alive := S.alive.erase v
    capacities := S.capacities.modify (S.terminals.idxOf t) (· - 1)
    part := S.part.set v t }

/-- A matching `(p_1, t_1), …, (p_k, t_k)` from pre-terminals to the terminals `t_1, …, t_k` of
the current graph (Algorithm 3, line 1), or `none` if no matching saturates the terminals. -/
@[expose] def preTerminalMatching : Option (List (ℕ × ℕ)) :=
  terminalMatching S.adj S.nonterminals S.terminals

/-- Whether the edge `e` is critical for the assignment `σ` of the vertex `v` to `σ(v)`. -/
@[expose] def criticalFor (σ : List ℕ) (e : ℕ × ℕ) (v : ℕ) : Bool :=
  isCritical S.adj S.terminals e v (σ.getD v 0)

/-- The cycle through `x` of the map `pred` on `k` points, starting at `x` and following `pred`:
`x, pred x, pred (pred x), …` up to the last point before `x` comes back. -/
@[expose] def cycleFrom (pred : ℕ → ℕ) (x k : ℕ) : List ℕ :=
  let len := (((List.range k).find? fun j => pred^[j + 1] x = x).map (· + 1)).getD k
  (List.range len).map fun j => pred^[j] x

/-- One iteration of the while loop of `ShiftAssignment` (Algorithm 3, lines 3–13), on the
current assignment and the edge found so far, for the secondary edges `E = [e_1, …, e_k]`.
If some `e_i` is critical for the assignment of no vertex, it is the edge found. Otherwise each
`e_i` gets the first vertex `v_i` for which it is critical, the reassignment graph has the edge
`σ(v_i) → t_i` labelled `v_i`, and the assignment is shifted along a cycle of it. Once an edge is
found, the iteration does nothing. -/
@[expose] def shiftRound (E : List (ℕ × ℕ)) (st : List ℕ × Option (ℕ × ℕ)) :
    List ℕ × Option (ℕ × ℕ) :=
  match st with
  | (σ, some e) => (σ, some e)
  | (σ, none) =>
    match E.find? (fun e => S.nonterminals.all fun v => !S.criticalFor σ e v) with
    | some e => (σ, some e)
    | none =>
      let labels := E.map fun e => (S.nonterminals.find? fun v => S.criticalFor σ e v).getD 0
      let label (t : ℕ) : ℕ := labels.getD (S.terminals.idxOf t) 0
      let pred (t : ℕ) : ℕ := σ.getD (label t) 0
      let k := S.terminals.length
      let cycle := cycleFrom pred (pred^[k] (S.terminals.headD 0)) k
      (cycle.foldl (fun σ t => σ.set (label t) t) σ, none)

/-- `ShiftAssignment` (Algorithm 3): the new assignment and the non-critical edge `e_nc`, after at
most `k |V \ T|` shifts. -/
@[expose] def shiftAssignment : Option (List ℕ × (ℕ × ℕ)) := do
  let M ← S.preTerminalMatching
  let E ← secondaryEdges S.adj M
  match (S.shiftRound E)^[S.terminals.length * S.nonterminals.length + 1] (S.assignment, none) with
  | (σ, some e) => some (σ, e)
  | (_, none) => none

/-- The body of one call of `GLPartition` (Algorithm 2), up to its recursive call: remove a
terminal of capacity zero (lines 3–8), or else contract a pre-terminal of out-degree one
(lines 9–15), or else call `ShiftAssignment` and delete the edge it returns (lines 16–19). On the
empty graph (lines 1–2) it changes nothing. -/
@[expose] def step : Option GLState :=
  if S.alive = [] then some S
  else
    match S.capacities.findIdx? (· = 0) with
    | some i => some (S.removeTerminal i)
    | none =>
      match findLeaf S.adj S.terminals S.nonterminals with
      | some v => some (S.contract v ((S.adj.getD v []).headD 0))
      | none =>
        S.shiftAssignment.map fun r =>
          { S with assignment := r.1, adj := deleteArc S.adj r.2.1 r.2.2 }

end GLState

/-- The state at the first call of `GLPartition` on the input `x`. -/
@[expose] def initialState (x : AssignedInstance) : GLState where
  adj := normalize x.adj x.terminals
  alive := List.range x.adj.length
  terminals := x.terminals
  capacities := x.capacities
  assignment := x.assignment
  part := List.replicate x.adj.length 0

/-- The bound `|V(G)| + |E(G)|` on the number of recursive calls of `GLPartition` on a nonempty
graph (proof of Theorem 6). -/
@[expose] def glBudget (x : AssignedInstance) : ℕ :=
  x.adj.length + numEdges (normalize x.adj x.terminals)

/-- `GLPartition(G, T, c, σ)` (Algorithm 2): the list whose `v`-th entry is the terminal of the part
of `v`, or `none` if the run does not end within its budgets (see the module docstring). -/
@[expose] def glPartition (x : AssignedInstance) : Option (List ℕ) :=
  match (fun s : Option GLState => s.bind GLState.step)^[glBudget x] (some (initialState x)) with
  | some S => if S.alive = [] then some S.part else none
  | none => none

/-- The assignment found in the proof of Theorem 2: the essential terminals of every non-terminal
are computed, and a maximum flow from a source `n` through the non-terminals (capacity `1`) and
their essential terminals to a sink `n + 1` (capacity `c_t` at the terminal `t`) gives each
non-terminal the terminal it sends its unit to. -/
@[expose] def findAssignment (I : Instance) : List ℕ :=
  let n := I.adj.length
  let adj := normalize I.adj I.terminals
  let nonterminals := (List.range n).filter (· ∉ I.terminals)
  let arcs := nonterminals.map (fun v => (n, v, 1)) ++
    nonterminals.flatMap (fun v =>
      (I.terminals.filter fun t => isEssential adj I.terminals t v).map fun t => (v, t, 1)) ++
    (I.terminals.zip I.capacities).map (fun tc => (tc.1, n + 1, tc.2))
  let cap := matrixOfArcs (n + 2) arcs
  let res := maxFlowResidual cap n (n + 1)
  (List.range n).map fun v => (I.terminals.find? fun t => 0 < flowOn cap res v t).getD 0

/-- The algorithm of Theorems 1 and 2: find the assignment (`findAssignment`) and run
`GLPartition` with it. It returns the empty list if `GLPartition` returns `none`. -/
@[expose] def glSolve (I : Instance) : List ℕ :=
  (glPartition ⟨I.adj, I.terminals, I.capacities, findAssignment I⟩).getD []

end Papers.arxiv_2608_30945.Algorithm

end
