/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2608_30945.Algorithm.MaxFlow

/-!
# The flow network of a capacity matrix

The algorithms of `Papers.arxiv_2608_30945.Algorithm` store a flow network on the nodes
`0, …, N - 1` as the list of the rows of its capacity matrix. This file gives the network of
cslib-frontier (`Cslib.Algorithms.Lean.MaxFlow.Network`) that such a matrix describes, so that
the proofs can use the flow theory of cslib-frontier.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

/-- The matrix `cap` is square: each of its `N` rows has length `N`. -/
@[expose] def IsSquare (cap : List (List ℕ)) : Prop :=
  ∀ row ∈ cap, row.length = cap.length

/-- The network on the nodes `Fin N` with the capacity `entry cap u w` on the arc `(u, w)`,
source `s` and sink `t`. -/
@[expose] def network (cap : List (List ℕ)) (s t : Fin cap.length) :
    Cslib.Algorithms.Lean.MaxFlow.Network (Fin cap.length) where
  cap u w := entry cap u w
  s := s
  t := t

end Papers.arxiv_2608_30945.MaxFlow

end
