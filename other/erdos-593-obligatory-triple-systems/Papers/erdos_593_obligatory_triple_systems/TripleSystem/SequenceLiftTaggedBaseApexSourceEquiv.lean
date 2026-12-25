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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftTaggedBaseApexEquiv

/-!
# Tagged apex-image equivalence for embedded sequence lifts

For an embedding into a sequence lift, linearity of the embedded edge image
identifies the source edge type with the sigma of the canonical-apex images
of its separate canonical base fibres. The active base-node tag is retained.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v w

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Under linearity of an embedded edge image, the source edge type is
equivalent to the sigma of the canonical-apex images of its separate
canonical base fibres, retaining the active base-node tag. -/
noncomputable def edgeIndexEquivSigmaBaseApexImageOfLinear
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    (f : F.Embedding (system G))
    (hlinear : ((system G).edgeRestriction f.edgeImage).Linear) :
    Equiv E (Sigma (fun q : activeBaseNodeIndex f.edgeImage =>
      baseApex '' baseFiber f.edgeImage q.val)) :=
  (f.edgeImageEdgeEquiv).trans
    (selectedEdgeEquivSigmaBaseApexImageOfLinear hlinear)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
