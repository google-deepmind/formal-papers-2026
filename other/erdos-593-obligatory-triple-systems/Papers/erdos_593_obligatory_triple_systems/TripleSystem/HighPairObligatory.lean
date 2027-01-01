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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.HighPairMatrix
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ObligatoryAtoms

/-!
# Positive atoms from quadratic high-pair grids

This is the final finite extraction interface for the positive branch.  Its
hypothesis deliberately concerns only the host: every uncountably chromatic
host supplies high-codegree pairs across arbitrarily large finite bipartite
grids.  The Hall/matrix construction and the finite rainbow extraction are
reused from the preceding modules.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

open scoped Cardinal

universe u

namespace TripleSystem

/-- If every uncountably chromatic host contains arbitrarily large complete
left/right grids of pairs with codegree at least `2q + q²`, then every
nontrivial balanced complete-bipartite private-vertex expansion is
obligatory. -/
theorem completeBipartiteExpansionAtom_isObligatory_of_quadratic_highPairs
    (n : Nat) (hn : 0 < n)
    (hgrid : ∀ (W D : Type u) [DecidableEq W] (H : TripleSystem W D),
      ℵ₀ < H.chromaticCardinal →
        ∀ q : Nat, ∃ left right : Fin q ↪ W,
          ∀ i j, HighPair H (2 * q + q * q) (left i) (right j)) :
    (privateVertexExpansion (completeBipartiteNN.{u} n)).IsObligatory := by
  simpa only [completeBipartiteExpansionAtom] using
    (completeBipartiteExpansionAtom_isObligatory_of_witnessedMatrices n 2 hn
      (by decide) (by
        intro W D _ H hH q
        obtain ⟨left, right, hhigh⟩ := hgrid W D H hH q
        obtain ⟨M, _, _⟩ :=
          exists_witnessedBipartiteMatrix_of_quadratic_highPair left right hhigh
        exact ⟨M⟩))

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
