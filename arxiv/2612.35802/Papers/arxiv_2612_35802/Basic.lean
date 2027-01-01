/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Lean adaptation of the author's companion formalization for the Formal Papers module system.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Std

@[expose] public section

/-!
# Anti-Ramsey numbers of even-order linear forests

Theorem 1.1 and both branches are proved in Papers.arxiv_2612_35802.Theorem. Path order counts vertices.
All pattern copies in the complete host are non-induced.
-/

namespace Papers.arxiv_2612_35802

/-- One undirected edge, stored in increasing vertex order. -/
abbrev Edge (n : Nat) := { p : Fin n × Fin n // p.1.val < p.2.val }

/-- Enumerate each edge of the complete host once, with its smaller endpoint first. -/
def completeEdges (n : Nat) : List (Edge n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if h : u.val < v.val then some ⟨(u, v), h⟩ else none

/-- The unordered edge as a singleton list, or the empty list for coincident endpoints. -/
def edgeBetween {n : Nat} (u v : Fin n) : List (Edge n) :=
  if h : u.val < v.val then [⟨(u, v), h⟩]
  else if h : v.val < u.val then [⟨(v, u), h⟩]
  else []

/-- Read consecutive edges in traversal order, omitting degenerate steps. -/
def pathEdges {n : Nat} : List (Fin n) → List (Edge n)
  | u :: v :: vs => edgeBetween u v ++ pathEdges (v :: vs)
  | _ => []

/-- The list contains one vertex order for each component of the pattern. -/
def IsCopy {n : Nat} (orders : List Nat) (paths : List (List (Fin n))) : Prop :=
  paths.map List.length = orders ∧ paths.flatten.Nodup

/-- An edge coloring of the complete host with natural-number labels. -/
abbrev Coloring (n : Nat) := Edge n → Nat

/-- Disjoint paths of the prescribed vertex orders with distinct colors across all their edges. -/
def HasRainbowCopy {n : Nat} (c : Coloring n) (orders : List Nat) : Prop :=
  ∃ paths : List (List (Fin n)),
    IsCopy orders paths ∧ ((paths.flatMap pathEdges).map c).Nodup

/-- Number of distinct labels actually attained on host edges. -/
def UsesColors {n : Nat} (c : Coloring n) : Nat :=
  ((completeEdges n).map c).eraseDups.length

/-- Maximum number of colors in a coloring with no rainbow copy.
The scan includes all possible color counts, since K_n has at most n² edges.
It returns zero when there is no avoiding coloring. -/
noncomputable def antiRamsey (n : Nat) (orders : List Nat) : Nat := by
  classical
  exact (List.range (n * n + 1)).foldl (fun best q =>
    if ∃ c : Coloring n, UsesColors c = q ∧ ¬ HasRainbowCopy c orders
    then max best q else best) 0

/-- At least two path components, each of positive even vertex order. -/
def IsEvenLinearForest (orders : List Nat) : Prop :=
  2 ≤ orders.length ∧ ∀ k ∈ orders, 2 ≤ k ∧ k % 2 = 0

/-- Number of unordered pairs of distinct elements of an n-element set. -/
def chooseTwo (n : Nat) : Nat := n * (n - 1) / 2

/-- Matching clique bound from a clique on 2m − 3 vertices and one further color. -/
def K (m : Nat) : Nat := chooseTwo (2 * m - 3) + 1

/-- Clique bound for forests without a two-vertex component. -/
def C (m : Nat) : Nat := chooseTwo (2 * m - 2) + 1

/-- Linear bound from the edges meeting a set of m − 2 vertices and one further color. -/
def L (m n : Nat) : Nat := (m - 2) * n + 1 - chooseTwo (m - 1)

/-- The value for an m-edge matching, on the domain (2 ≤ m), (2m ≤ n). -/
def matchingValue (n m : Nat) : Nat :=
  if m = 2 then
    if n = 4 then 3 else 1
  else if n = 2 * m then
    if m ≤ 6 then L m n else K m + 1
  else max (K m) (L m n)

end Papers.arxiv_2612_35802
