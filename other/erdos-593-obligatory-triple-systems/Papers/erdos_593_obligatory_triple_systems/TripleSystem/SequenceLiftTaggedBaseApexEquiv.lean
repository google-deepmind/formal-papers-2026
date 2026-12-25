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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseApexEquiv
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftTaggedBaseLetterEquiv

/-!
# Tagged apex-image equivalence for sequence lifts

Under a linear restriction, selected lifted edges are explicitly equivalent
to the sigma type of the canonical-apex images of their separate canonical
base fibres. The active base-node tag is retained, so this creates neither an
untagged union nor a cross-fibre identification.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Under a linear restriction, the selected edge family is equivalent to
the sigma of its individual canonical-apex images, retaining the active
base-node tag. -/
noncomputable def selectedEdgeEquivSigmaBaseApexImageOfLinear
    {S : Set (Edge G)}
    (hlinear : ((system G).edgeRestriction S).Linear) :
    Equiv S (Sigma (fun q : activeBaseNodeIndex S =>
      baseApex '' baseFiber S q.val)) :=
  (sigmaBaseFiberEquivSelectedEdge S).symm.trans
    (Equiv.sigmaCongrRight
      (fun q => baseFiberEquivBaseApexImageOfLinear q.val hlinear))

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
