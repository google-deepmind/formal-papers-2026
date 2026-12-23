/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2608_30945.Statement.Defs

/-!
# Instances as the algorithms read them

The algorithms of Theorems 1–5 read a directed graph `G` with terminals `t_1, …, t_k`, their
capacities `c_1, …, c_k` and, in the weighted setting, the weights of the vertices. This file
fixes how they are given.

* The vertices are `0, …, n - 1`, and `G` is given by the lists of out-neighbours of the vertices
  (`adj`, of length `n`). The vertex type of the graph is `Fin n`.
* The terminals are a list `t_1, …, t_k` of distinct vertices, and the capacities a list
  `c_1, …, c_k`. The capacity of `t_i` is `c_i` (Section 2: "we occasionally use `c_i` as
  shorthand for `c_{t_i}`").
* In the weighted setting, the weights are a list of length `n`; the weight of the vertex `v` is
  its `v`-th entry, and the entries at terminals are not used.
* A partition `⟨V_t⟩_{t ∈ T}` is returned as the list whose `v`-th entry is the terminal `t` with
  `v ∈ V_t` (`describesPartition`).

The Turing machines of Theorems 1–4 and 6 read the instance in binary (`encInstance`,
`encWeightedInstance`, `encAssignedInstance`): every number in binary, so the weights and
capacities may be exponentially large in the input length, as Section 1.1 allows. The word RAM of
Theorem 5 reads the word list `WeightedInstance.words`, and that of Corollary 6.1 reads
`Instance.words`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset Turing.MultiTapeTM

/-- The directed graph on `Fin adj.length` whose out-neighbours of `u` are the entries of
`adj[u]`. -/
@[expose] def graphOf (adj : List (List ℕ)) : Digraph (Fin adj.length) where
  Adj u v := (v : ℕ) ∈ adj.getD u []

/-- The terminal set `T = {t_1, …, t_k}` among the vertices `Fin n`. -/
@[expose] def terminalSetOf (n : ℕ) (terminals : List ℕ) : Finset (Fin n) :=
  univ.filter fun v => (v : ℕ) ∈ terminals

/-- The capacity function: the capacity of `t_i` is `c_i`. -/
@[expose] def capacityOf {n : ℕ} (terminals capacities : List ℕ) (v : Fin n) : ℕ :=
  capacities.getD (terminals.idxOf (v : ℕ)) 0

/-- The lists describe a graph with terminals: every out-neighbour is a vertex, the terminals are
distinct vertices, and there is one capacity per terminal. -/
structure IsValidData (adj : List (List ℕ)) (terminals capacities : List ℕ) : Prop where
  /-- Every out-neighbour is a vertex. -/
  adj_lt : ∀ l ∈ adj, ∀ u ∈ l, u < adj.length
  /-- The terminals are distinct. -/
  terminals_nodup : terminals.Nodup
  /-- The terminals are vertices. -/
  terminals_lt : ∀ t ∈ terminals, t < adj.length
  /-- There is one capacity per terminal. -/
  capacities_length : capacities.length = terminals.length

/-- An instance `(G, T, c)` of the unweighted setting (Theorems 1 and 2). -/
structure Instance where
  /-- The out-neighbours of the vertices `0, …, n - 1`. -/
  adj : List (List ℕ)
  /-- The terminals `t_1, …, t_k`. -/
  terminals : List ℕ
  /-- The capacities `c_1, …, c_k`. -/
  capacities : List ℕ

/-- The binary encoding of an instance: the tuple of its three lists, numbers in binary. -/
enc_structure encInstance : Instance where
  adj : (encList (encList encNat)),
  terminals : (encList encNat),
  capacities : (encList encNat)

/-- An instance `(G, T, c, w)` of the weighted setting (Theorems 3–5). -/
structure WeightedInstance where
  /-- The out-neighbours of the vertices `0, …, n - 1`. -/
  adj : List (List ℕ)
  /-- The terminals `t_1, …, t_k`. -/
  terminals : List ℕ
  /-- The capacities `c_1, …, c_k`. -/
  capacities : List ℕ
  /-- The weights `w_0, …, w_{n-1}`; the entries at terminals are not used. -/
  weights : List ℕ

/-- The binary encoding of a weighted instance: the tuple of its four lists, numbers in binary. -/
enc_structure encWeightedInstance : WeightedInstance where
  adj : (encList (encList encNat)),
  terminals : (encList encNat),
  capacities : (encList encNat),
  weights : (encList encNat)

namespace Instance

variable (I : Instance)

/-- The number `n` of vertices. -/
abbrev n : ℕ := I.adj.length

/-- The directed graph `G`. -/
@[expose] def graph : Digraph (Fin I.n) := graphOf I.adj

/-- The terminal set `T`. -/
@[expose] def terminalSet : Finset (Fin I.n) := terminalSetOf I.n I.terminals

/-- The capacities `c`. -/
@[expose] def capacity : Fin I.n → ℕ := capacityOf I.terminals I.capacities

/-- The instance is well formed (`IsValidData`). -/
@[expose] def IsValid : Prop := IsValidData I.adj I.terminals I.capacities

/-- The number `m` of edges, counted as entries of the out-neighbour lists. -/
@[expose] def m : ℕ := (I.adj.map List.length).sum

/-- The input of the word RAM (Corollary 6.1): `n`, `k`, the terminals, the capacities, the
out-degrees of the vertices `0, …, n - 1`, and then their out-neighbour lists one after the
other. -/
@[expose] def words : List ℕ :=
  I.n :: I.terminals.length ::
    (I.terminals ++ I.capacities ++ I.adj.map List.length ++ I.adj.flatten)

end Instance

namespace WeightedInstance

variable (I : WeightedInstance)

/-- The number `n` of vertices. -/
abbrev n : ℕ := I.adj.length

/-- The number `m` of edges, counted as entries of the out-neighbour lists. -/
@[expose] def m : ℕ := (I.adj.map List.length).sum

/-- The directed graph `G`. -/
@[expose] def graph : Digraph (Fin I.n) := graphOf I.adj

/-- The terminal set `T`. -/
@[expose] def terminalSet : Finset (Fin I.n) := terminalSetOf I.n I.terminals

/-- The capacities `c`. -/
@[expose] def capacity : Fin I.n → ℕ := capacityOf I.terminals I.capacities

/-- The weights `w`. -/
@[expose] def weight (v : Fin I.n) : ℕ := I.weights.getD v 0

/-- The instance is well formed (`IsValidData`), with one weight per vertex. -/
structure IsValid : Prop where
  /-- The graph, the terminals and the capacities are well formed. -/
  data : IsValidData I.adj I.terminals I.capacities
  /-- There is one weight per vertex. -/
  weights_length : I.weights.length = I.adj.length

/-- The input of the word RAM (Theorem 5): `n`, `k`, the terminals, the capacities, the weights,
the out-degrees of the vertices `0, …, n - 1`, and then their out-neighbour lists one after the
other. -/
@[expose] def words : List ℕ :=
  I.n :: I.terminals.length ::
    (I.terminals ++ I.capacities ++ I.weights ++ I.adj.map List.length ++ I.adj.flatten)

end WeightedInstance

/-- An input `(G, T, c, σ)` of `GLPartition` (Algorithm 2): an instance with an assignment
`σ : V ∖ T → T`, given as the list whose `v`-th entry is `σ(v)`. The entries at terminals are not
used. -/
structure AssignedInstance where
  /-- The out-neighbours of the vertices `0, …, n - 1`. -/
  adj : List (List ℕ)
  /-- The terminals `t_1, …, t_k`. -/
  terminals : List ℕ
  /-- The capacities `c_1, …, c_k`. -/
  capacities : List ℕ
  /-- The assignment: the `v`-th entry is `σ(v)`. -/
  assignment : List ℕ

/-- The binary encoding of an input of `GLPartition`: the tuple of its four lists, numbers in
binary. -/
enc_structure encAssignedInstance : AssignedInstance where
  adj : (encList (encList encNat)),
  terminals : (encList encNat),
  capacities : (encList encNat),
  assignment : (encList encNat)

namespace AssignedInstance

variable (x : AssignedInstance)

/-- The number `n` of vertices. -/
abbrev n : ℕ := x.adj.length

/-- The directed graph `G`. -/
@[expose] def graph : Digraph (Fin x.n) := graphOf x.adj

/-- The terminal set `T`. -/
@[expose] def terminalSet : Finset (Fin x.n) := terminalSetOf x.n x.terminals

/-- The capacities `c`. -/
@[expose] def capacity : Fin x.n → ℕ := capacityOf x.terminals x.capacities

/-- The assignment `σ`: `σ(v)` is the `v`-th entry of the list. In a well-formed input every entry
is a vertex; the value `v` for other entries is never used. -/
@[expose] def assignmentMap (v : Fin x.n) : Fin x.n :=
  if h : x.assignment.getD v 0 < x.n then ⟨_, h⟩ else v

/-- The input is well formed: the instance is (`IsValidData`), and the assignment has one entry
per vertex, each a vertex. -/
structure IsValid : Prop where
  /-- The graph, the terminals and the capacities are well formed. -/
  data : IsValidData x.adj x.terminals x.capacities
  /-- There is one entry per vertex. -/
  assignment_length : x.assignment.length = x.n
  /-- Every entry is a vertex. -/
  assignment_lt : ∀ a ∈ x.assignment, a < x.n

end AssignedInstance

/-- The list `out` describes the partition `part` (see `IsConnectedPartition`): its `v`-th entry
is the terminal `part v` of the part that contains `v`. -/
@[expose] def describesPartition {n : ℕ} (out : List ℕ) (part : Fin n → Fin n) : Prop :=
  out = List.ofFn fun v => (part v : ℕ)

end Papers.arxiv_2608_30945

end
