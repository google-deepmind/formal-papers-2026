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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftTaggedBaseLetterEquiv

/-!
# Tagged base-letter equivalence for embedded source edges

Under linearity of its selected image, an embedded source edge type is
canonically equivalent to the sigma of the separate local base-letter images.
The active base-node tag remains present, so no letters from distinct fibres
are identified and no untagged union or trace decomposition is asserted.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v w

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Under a linear selected image, source-edge indices are equivalent to the
sigma of the separate local base-letter images of their canonical base fibres.
The sigma tag retains the originating base fibre. -/
noncomputable def edgeIndexEquivSigmaBaseLetterImageOfLinear
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    (f : F.Embedding (system G))
    (hlinear : ((system G).edgeRestriction f.edgeImage).Linear) :
    Equiv E (Sigma (fun q : activeBaseNodeIndex f.edgeImage =>
      baseLetter '' baseFiber f.edgeImage q.val)) :=
  (f.edgeImageEdgeEquiv).trans
    (selectedEdgeEquivSigmaBaseLetterImageOfLinear hlinear)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
