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

public import Papers.erdos_593_obligatory_triple_systems.Graph.MinimalBadCore
public import Papers.erdos_593_obligatory_triple_systems.Graph.RainbowPositiveSize
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.LowCrossingAtomBridge

/-!
# Countable colouring of the low crossing graph

For a positive expansion size and positive codegree threshold, the rainbow
extraction supplies a positive finite balanced biclique size.  Atom-freeness
then rules out a copy of that biclique in the low crossing graph, so the
finite forbidden-biclique graph theorem gives a colouring by natural numbers.

The host edge type is deliberately in the vertex universe: this is the
universe restriction of the public `Appears` interface for the expansion atom.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u w

namespace TripleSystem

open _root_.SimpleGraph

/-- An atom-free host has a countable proper colouring of its low crossing
graph.  The finite forbidden biclique size is chosen by the positive-size
rainbow extraction theorem, which is exactly what makes the graph-colouring
theorem applicable. -/
theorem countablyColorable_lowCrossingGraph_of_atomFree
    {W : Type u} {D : Type u} {I : Type w} [LinearOrder I]
    {H : TripleSystem W D} {rank : W -> I} {n t : Nat}
    (hn : 0 < n) (ht : 0 < t)
    (hatomFree : ¬ (completeBipartiteExpansionAtom.{u} n).Appears H) :
    Erdos593.SimpleGraph.CountablyColorable (lowCrossingGraph H rank t) := by
  obtain ⟨q, hqpos, hqrainbow⟩ :=
    RainbowBipartite.exists_pos_rainbow_bipartite_submatrix n t hn ht
  apply Erdos593.SimpleGraph.countablyColorable_of_no_completeBipartiteNNCopy
    (lowCrossingGraph H rank t) hqpos
  exact isEmpty_completeBipartiteNNCopy_lowCrossingGraph_of_atomFree
    (n := n) ht hqrainbow hatomFree

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
