module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Obligatory Triple Systems: An Alternative Proof and Lean Verification",
Hexagon 2611.00563v1 (2026), https://hexagonmath.org/2611.00563v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5
Shared proof architecture credited to Eric Li (arXiv:2606.24882).
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Universe-compatible balanced complete bipartite graphs

This file keeps the finite graph atom used throughout the formalization out of
the triple-system layer. Both finite parts are lifted to the ambient universe,
so a copy can live in a graph whose vertex type is in that same universe.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

/-- A universe-compatible finite part of cardinality `n`. -/
abbrev FiniteBipartitePart (n : ℕ) := ULift.{u} (Fin n)

/-- The balanced complete bipartite graph `K_{n,n}`, with both parts in
universe `u`. -/
abbrev completeBipartiteNN (n : ℕ) :
    _root_.SimpleGraph
      (FiniteBipartitePart.{u} n ⊕ FiniteBipartitePart.{u} n) :=
  _root_.completeBipartiteGraph
    (FiniteBipartitePart.{u} n) (FiniteBipartitePart.{u} n)

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
