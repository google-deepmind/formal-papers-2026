/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Directed graphs with terminals

The definitions of Sections 1–3 of M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani and
S. Mohammadkhani, *Breaking the Exponential Barrier: The First Polynomial-Time Algorithm for the
Győri–Lovász Theorem* (arXiv:2608.30945v1), that the main theorems use.

A graph is a `Digraph V` of Mathlib, a terminal set is a `T : Finset V`, capacities are a function
`c : V → ℕ` (the capacity `c_t` of a terminal `t` is `c t`; the values at other vertices are not
used) and weights are a function `w : V → ℕ` (only the values at non-terminals are used).
Paths are the simple directed paths `Digraph.IsDipath` of cslib-frontier: lists of distinct
vertices whose consecutive pairs are arcs.

## How the definitions read the paper

* Section 2 assumes "without loss of generality" that the graph has no self-loops or parallel edges
  and that terminals have no outgoing edges. A `Digraph` has no parallel arcs; a self-loop is never
  used by a path, whose vertices are distinct. The theorems allow any directed graph, so the
  definitions read a "path from `v` to a terminal" in the graph whose terminals have no outgoing
  edges: a path that meets `T` only at its last vertex (`IsTerminalPath`). This is how the paper's
  normalization acts on these notions.
* "Removing a terminal `t` from `G`" (Definition 1.1) keeps the vertex type and deletes every arc
  at `t` (`removeVertex`), and `t` leaves the terminal set. The paths from `v` to the other
  terminals are the same as in the graph with `t` deleted, since a path cannot pass through a
  vertex without arcs.
* An assignment `V \ T → T` (Definition 3.4) is a function `σ : V → V` whose values on `V \ T`
  matter, and a split-assignment `(V \ T) × T → ℕ` (Definition 3.5) is a function
  `α : V → V → ℕ` whose values on `(V \ T) × T` matter.
* A partition `⟨V_t⟩_{t ∈ T}` of `V` with `t ∈ V_t` is a function `part : V → V` with values in
  `T` and `part t = t` for `t ∈ T`: the part `V_t` is `{v | part v = t}`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- `p` is a path from `v` to the terminal `t` that meets the terminal set `T` only at its last
vertex. In the paper the terminals have no outgoing edges (Section 2), so every path from `v` to a
terminal has this form. -/
@[expose] def IsTerminalPath (G : Digraph V) (T : Finset V) (v t : V) (p : List V) : Prop :=
  t ∈ T ∧ G.IsDipath v t p ∧ ∀ x ∈ p.dropLast, x ∉ T

/-- `G[S]` is connected to `v` (Section 2): every `u ∈ S` has a directed path to `v` in the
induced subgraph `G[S]`, that is, a path of `G` all of whose vertices lie in `S`. -/
@[expose] def IsConnectedTo (G : Digraph V) (S : Set V) (v : V) : Prop :=
  ∀ u ∈ S, ∃ p, G.IsDipath u v p ∧ ∀ x ∈ p, x ∈ S

/-- A vertex-disjoint family of `r` paths from `v` to `T` (Definition 2.2): the paths start at
`v`, end at distinct terminals, and are pairwise vertex-disjoint except for their common starting
vertex `v`. -/
structure IsDisjointTerminalPaths (G : Digraph V) (T : Finset V) (v : V) {r : ℕ}
    (P : Fin r → List V) : Prop where
  /-- Each path goes from `v` to a terminal. -/
  isTerminalPath : ∀ i, ∃ t, IsTerminalPath G T v t (P i)
  /-- The paths end at distinct terminals. -/
  ends_ne : Pairwise fun i j => (P i).getLast? ≠ (P j).getLast?
  /-- Two paths share only `v`. -/
  eq_of_mem : Pairwise fun i j => ∀ x ∈ P i, x ∈ P j → x = v

/-- The terminal connectivity `κ_G(v)` of `v` to `T` (Definition 2.2): the maximum cardinality of
a vertex-disjoint family of paths from `v` to `T`. The paths end at distinct terminals, so the
cardinalities are bounded by `|T|` and the supremum is a maximum. -/
@[expose] noncomputable def terminalConnectivity (G : Digraph V) (T : Finset V) (v : V) : ℕ :=
  sSup {r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P}

/-- `G` is `k`-`T`-connected (Definition 2.2): `κ_G(v) = k = |T|` for every non-terminal `v`. -/
@[expose] def IsKTConnected (G : Digraph V) (T : Finset V) (k : ℕ) : Prop :=
  T.card = k ∧ ∀ v, v ∉ T → terminalConnectivity G T v = k

/-- The graph `G ∖ {x}`, with the vertex `x` removed: the vertex type is kept and every arc at `x`
is deleted. -/
@[expose] def removeVertex (G : Digraph V) (x : V) : Digraph V where
  Adj a b := G.Adj a b ∧ a ≠ x ∧ b ≠ x

/-- The terminal `t ∈ T` is flow-essential, or essential, for the non-terminal `v`
(Definition 1.1): removing `t` from `G` reduces the terminal connectivity of `v` by exactly `1`,
that is, `κ_{G ∖ {t}}(v) = κ_G(v) - 1`. In `G ∖ {t}` the terminal set is `T \ {t}`. The equation
is written `κ_{G ∖ {t}}(v) + 1 = κ_G(v)`, so that it fails when `κ_G(v) = 0`, as it does over the
integers. -/
structure IsEssential [DecidableEq V] (G : Digraph V) (T : Finset V) (t v : V) : Prop where
  /-- `v` is a non-terminal. -/
  not_mem : v ∉ T
  /-- `t` is a terminal. -/
  mem : t ∈ T
  /-- Removing `t` lowers the terminal connectivity of `v` by one. -/
  connectivity_eq :
    terminalConnectivity (removeVertex G t) (T.erase t) v + 1 = terminalConnectivity G T v

variable [Fintype V] [DecidableEq V]

/-- The vertices assigned to the terminal `t` by the assignment `σ` (Definition 3.4):
`σ⁻¹(t) = {v ∈ V \ T : σ(v) = t}`. -/
@[expose] def assignedTo (T : Finset V) (σ : V → V) (t : V) : Finset V :=
  {v | v ∉ T ∧ σ v = t}

/-- The assignment `σ` witnesses the Flow-Essential Assignment Condition (Definition 1.2): every
non-terminal `v` is assigned to a terminal `σ(v)` essential for `v`, and every terminal `t`
receives exactly `c_t` vertices, `|σ⁻¹(t)| = c_t`. Essentiality includes `σ(v) ∈ T`, so `σ` maps
`V \ T` to `T` (Definition 3.4). -/
@[expose] def IsFlowEssentialAssignment (G : Digraph V) (T : Finset V) (c : V → ℕ) (σ : V → V) :
    Prop :=
  (∀ v, v ∉ T → IsEssential G T (σ v) v) ∧ ∀ t ∈ T, (assignedTo T σ t).card = c t

/-- `G` satisfies the Flow-Essential Assignment Condition with terminals `T` and capacities `c`
(Definition 1.2): some assignment `σ` witnesses it. -/
@[expose] def SatisfiesFlowEssentialAssignmentCondition (G : Digraph V) (T : Finset V) (c : V → ℕ) :
    Prop :=
  ∃ σ : V → V, IsFlowEssentialAssignment G T c σ

/-- `α` is a flow-essential split-assignment for the weights `w` (Definition 3.5): every
non-terminal `v` sends `α(v, t)` units of its weight to each terminal `t`, and all of it,
`∑_{t ∈ T} α(v, t) = w_v`. -/
@[expose] def IsSplitAssignment (T : Finset V) (w : V → ℕ) (α : V → V → ℕ) : Prop :=
  ∀ v, v ∉ T → ∑ t ∈ T, α v t = w v

/-- The split-assignment `α` witnesses the Flow-Essential Split-Assignment Condition
(Definition 1.3): a non-terminal sends positive weight only to terminals essential for it, and
every terminal `t` receives at most its capacity, `∑_{v ∈ V \ T} α(v, t) ≤ c_t`. -/
structure IsSplitAssignmentWitness (G : Digraph V) (T : Finset V) (c w : V → ℕ)
    (α : V → V → ℕ) : Prop where
  /-- `α` is a split-assignment for the weights `w`. -/
  isSplitAssignment : IsSplitAssignment T w α
  /-- A non-terminal sends positive weight only to terminals essential for it. -/
  isEssential : ∀ v, v ∉ T → ∀ t ∈ T, 0 < α v t → IsEssential G T t v
  /-- Every terminal receives at most its capacity. -/
  sum_le : ∀ t ∈ T, ∑ v ∈ univ.filter (· ∉ T), α v t ≤ c t

/-- `G` satisfies the Flow-Essential Split-Assignment Condition with terminals `T`, capacities `c`
and weights `w` (Definition 1.3): some flow-essential split-assignment witnesses it. -/
@[expose] def SatisfiesSplitAssignmentCondition (G : Digraph V) (T : Finset V) (c w : V → ℕ) :
    Prop :=
  ∃ α : V → V → ℕ, IsSplitAssignmentWitness G T c w α

/-- The maximum weight `w_max = max_{v ∈ V \ T} w_v` of a non-terminal (Section 2). It is `0` when
every vertex is a terminal. -/
@[expose] def maxWeight (T : Finset V) (w : V → ℕ) : ℕ :=
  (univ.filter (· ∉ T)).sup w

/-- `part` describes a partition `⟨V_t⟩_{t ∈ T}` of `V` into parts connected to their terminals:
the part of `v` is `V_{part v}`, every terminal `t` lies in its own part `V_t`, and `G[V_t]` is
connected to `t`. -/
structure IsConnectedPartition (G : Digraph V) (T : Finset V) (part : V → V) : Prop where
  /-- Every vertex lies in the part of a terminal. -/
  mem : ∀ v, part v ∈ T
  /-- Every terminal lies in its own part. -/
  self : ∀ t ∈ T, part t = t
  /-- `G[V_t]` is connected to `t`. -/
  connected : ∀ t ∈ T, IsConnectedTo G {v | part v = t} t

/-- The part `V_t = {v | part v = t}` of the partition `part`. -/
@[expose] def partOf (part : V → V) (t : V) : Finset V :=
  {v | part v = t}

/-- The conclusion of Theorems 1, 2 and 6: `part` describes a partition `⟨V_t⟩_{t ∈ T}` with
`t ∈ V_t`, `G[V_t]` connected to `t`, and `|V_t| = c_t + 1` for every terminal `t`. -/
structure IsGLPartition (G : Digraph V) (T : Finset V) (c : V → ℕ) (part : V → V) : Prop where
  /-- The parts are connected to their terminals. -/
  isConnectedPartition : IsConnectedPartition G T part
  /-- The part of `t` has `c_t + 1` vertices. -/
  card_partOf : ∀ t ∈ T, (partOf part t).card = c t + 1

/-- The total weight `∑_{v ∈ V_t \ T} w_v` of the non-terminals in the part `V_t`. -/
@[expose] def partWeight (T : Finset V) (w : V → ℕ) (part : V → V) (t : V) : ℕ :=
  ∑ v ∈ partOf part t with v ∉ T, w v

end Papers.arxiv_2608_30945

end
