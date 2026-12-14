/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Defs

/-!
# Local and compact connectivity

The definitions of Appendix A ("Relaxed Conditions for the Győri–Lovász Theorem") that
Theorems 7 and 8 and Conjecture A.5 use, and the contraction of a pre-terminal into a terminal
(Definition 2.1) on which Conjecture A.5 acts.

As in `Papers.arxiv_2608_30945.Statement.Defs`, a path from `v` to a terminal meets the terminal
set only at its last vertex (`IsTerminalPath`), which is how the paths read in a graph whose
terminals have no outgoing edges (Section 2).

Contraction and terminal removal change the vertex set, and the conditions of this file count
vertices (`n - k`). So these two operations produce graphs on subtypes of `V`: contracting `p`
gives a graph on `{x // x ≠ p}`, and removing `t` a graph on `{x // x ≠ t}`.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- A family of `r` internally vertex-disjoint paths from `v` to `T'` (Definition A.1): each path
goes from `v` to a terminal of `T' ⊆ T`, and two paths share no vertex other than the common
starting vertex `v` and their terminal endpoints. Several paths may end at the same terminal. A
path meets `T` only at its end, so a shared vertex in `T` is a common endpoint. -/
@[expose] def IsInternallyDisjointTerminalPaths (G : Digraph V) (T T' : Finset V) (v : V) {r : ℕ}
    (P : Fin r → List V) : Prop :=
  (∀ i, ∃ t ∈ T', IsTerminalPath G T v t (P i)) ∧
    Pairwise (fun i j => ∀ x ∈ P i, x ∈ P j → x = v ∨ x ∈ T)

/-- The non-terminal `v` is locally connected to `T' ⊆ T` (Definition A.2): there are `|T'|`
internally vertex-disjoint paths from `v` to vertices of `T'`. By convention, a pre-terminal of
some `t ∈ T'` (a non-terminal with an edge to `t`) is locally connected to `T'`. -/
@[expose] def IsLocallyConnected (G : Digraph V) (T T' : Finset V) (v : V) : Prop :=
  v ∉ T ∧ ((∃ t ∈ T', G.Adj v t) ∨
    ∃ P : Fin T'.card → List V, IsInternallyDisjointTerminalPaths G T T' v P)

/-- The non-terminal `v` is compact-connected to the terminal `t` (Definition A.6): there is a
family of `k = |T|` internally vertex-disjoint paths from `v` to the terminals in `T` such that
every terminal `t' ≠ t` is the end of at most one of them. By convention, a pre-terminal of `t` is
compact-connected to `t`. -/
@[expose] def IsCompactConnected [DecidableEq V] (G : Digraph V) (T : Finset V) (t v : V) : Prop :=
  v ∉ T ∧ (G.Adj v t ∨ ∃ P : Fin T.card → List V, IsInternallyDisjointTerminalPaths G T T v P ∧
    ∀ t' ∈ T, t' ≠ t → (univ.filter fun i => (P i).getLast? = some t').card ≤ 1)

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The local connected set `𝓛(T')` of `T' ⊆ T` (Definition A.2): the non-terminals that are
locally connected to `T'`. -/
@[expose] noncomputable def localSet (G : Digraph V) (T T' : Finset V) : Finset V :=
  univ.filter (IsLocallyConnected G T T')

open Classical in
/-- The compact-connected set `𝓒(t)` of the terminal `t` (Definition A.6): the non-terminals that
are compact-connected to `t`. -/
@[expose] noncomputable def compactSet (G : Digraph V) (T : Finset V) (t : V) : Finset V :=
  univ.filter (IsCompactConnected G T t)

/-- `G` satisfies the local connectivity condition with respect to the capacities `c`
(Definition A.3). The definition is made for capacities with `∑_{t ∈ T} c_t = n - k`, where
`n = |V|` and `k = |T|`, and this equation is part of the condition. The condition itself asks,
for every `T' ⊆ T`, that `|𝓛(T')| ≥ ∑_{t ∈ T'} c_t`. -/
@[expose] def SatisfiesLocalConnectivityCondition (G : Digraph V) (T : Finset V) (c : V → ℕ) :
    Prop :=
  ∑ t ∈ T, c t = Fintype.card V - T.card ∧
    ∀ T' ⊆ T, ∑ t ∈ T', c t ≤ (localSet G T T').card

/-- `G` satisfies the compact connectivity condition with respect to the capacities `c`
(Definition A.7). As in `SatisfiesLocalConnectivityCondition`, the equation
`∑_{t ∈ T} c_t = n - k` is part of the condition, which asks, for every `T' ⊆ T`, that
`|⋃_{t ∈ T'} 𝓒(t)| ≥ ∑_{t ∈ T'} c_t`. -/
@[expose] def SatisfiesCompactConnectivityCondition (G : Digraph V) (T : Finset V) (c : V → ℕ) :
    Prop :=
  ∑ t ∈ T, c t = Fintype.card V - T.card ∧
    ∀ T' ⊆ T, ∑ t ∈ T', c t ≤ (T'.biUnion (compactSet G T)).card

omit [Fintype V] [DecidableEq V] in
/-- The graph `G` with the vertex `x` deleted, on the vertices `{y // y ≠ x}`. -/
@[expose] def deleteVertex (G : Digraph V) (x : V) : Digraph {y // y ≠ x} where
  Adj a b := G.Adj a b

omit [Fintype V] [DecidableEq V] in
/-- The contraction of the pre-terminal `p` into the terminal `t` (Definition 2.1), on the
vertices `{y // y ≠ p}`: `p` is removed, every incoming edge `(a, p)` of `p` is redirected to
`(a, t)`, and the outgoing edges of `p` are deleted. A `Digraph` has no parallel arcs, so the
duplicate edges that a redirection creates merge. -/
@[expose] def contract (G : Digraph V) (p t : V) : Digraph {y // y ≠ p} where
  Adj a b := G.Adj a b ∨ (b.1 = t ∧ G.Adj a p)

/-- First branch of Conjecture A.5: `t ∈ T` has capacity `0` and removing `t` preserves the local
connectivity condition. -/
structure CanDeleteZeroTerminal (G : Digraph V) (T : Finset V) (c : V → ℕ) (t : V) : Prop where
  /-- `t` is a terminal. -/
  mem : t ∈ T
  /-- `t` has capacity `0`. -/
  cap_eq_zero : c t = 0
  /-- Removing `t` preserves the local connectivity condition. -/
  preserved :
    SatisfiesLocalConnectivityCondition (deleteVertex G t) (T.subtype (· ≠ t)) (fun x => c x.1)

/-- Second branch of Conjecture A.5: `(p, t)` is an edge from a non-terminal `p` to a terminal
`t` with `c_t ≥ 1` whose contraction preserves the local connectivity condition. -/
structure CanContractPreTerminal (G : Digraph V) (T : Finset V) (c : V → ℕ) (p t : V) :
    Prop where
  /-- `p` is a non-terminal. -/
  not_mem : p ∉ T
  /-- `t` is a terminal. -/
  mem : t ∈ T
  /-- There is an edge from `p` to `t`. -/
  adj : G.Adj p t
  /-- `t` has capacity at least `1`. -/
  one_le_cap : 1 ≤ c t
  /-- Contracting `p` into `t` and decrementing `c_t` preserves local connectivity. -/
  preserved :
    SatisfiesLocalConnectivityCondition (contract G p t) (T.subtype (· ≠ p))
      (fun x => if x.1 = t then c t - 1 else c x.1)

/-- Conjecture A.5: if `G` satisfies the local connectivity condition with respect to a nonempty
terminal set `T` and `c`, then either

1. some terminal `t ∈ T` with `c_t = 0` can be removed from the graph while preserving the
   condition, or
2. some pre-terminal `p ∈ V \ T` and terminal `t ∈ T` with `(p, t) ∈ E` are such that contracting
   `p` into `t` and decrementing `c_t` by `1` preserves the condition.

Capacities are natural numbers (Section 2), so the decrement in the second case needs `c_t ≥ 1`.

The paper writes the terminal set as `T = {t_1, …, t_k}` (Section 2), and both branches act on a
terminal, so the statement asks `T` to be nonempty. Without this, the conjecture fails on the
empty graph: with `T = ∅` the capacity sum `∑_{t ∈ T} c_t = n - k` forces `n = 0`, the condition
holds, and neither branch has a terminal to act on (`conjectureA5_fails_without_terminals`).

The paper states the conjecture without a proof; it is a definition here, not a theorem. -/
@[expose] def ConjectureA5 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : Digraph W) (T : Finset W) (c : W → ℕ),
    T.Nonempty → SatisfiesLocalConnectivityCondition G T c →
      (∃ t, CanDeleteZeroTerminal G T c t) ∨
      (∃ p t, CanContractPreTerminal G T c p t)

end Papers.arxiv_2608_30945

end
