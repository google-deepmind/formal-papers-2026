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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberEquiv
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberSupportIndex

/-!
# Tagged base-letter equivalence for sequence lifts

A selected family of lift edges is canonically equivalent to the sigma type of
its base fibres.  Under linearity, this composes with the fibre-local
base-letter equivalences.  The base-node tag remains part of the codomain, so
equal base letters from different fibres are never identified here.  In
particular, this module does not construct an untagged global base-letter
union or a trace decomposition.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The selected edges are canonically equivalent to their base fibres, with
the active base node retained as a sigma tag. -/
noncomputable def sigmaBaseFiberEquivSelectedEdge
    (S : Set (Edge G)) :
    Equiv (Sigma (fun q : activeBaseNodeIndex S => baseFiber S q.val)) S :=
  (Equiv.sigmaCongrRight (fun (q : activeBaseNodeIndex S) =>
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun e : Edge G => e ∈ S)
      (fun e => baseNode e = q.val)).symm)).trans
    (Equiv.sigmaSubtypeFiberEquiv
      (fun e : S => baseNode e.val)
      (fun q : Node G => q ∈ activeBaseNodes S)
      (by
        intro e
        exact mem_activeBaseNodes.mpr ⟨e.val, e.property, rfl⟩))

/-- Under a linear restriction, selected edges are equivalent to the sigma of
the separate base-letter images of their canonical base fibres.  The sigma
tag retains the originating base fibre. -/
noncomputable def selectedEdgeEquivSigmaBaseLetterImageOfLinear
    {S : Set (Edge G)}
    (hlinear : ((system G).edgeRestriction S).Linear) :
    Equiv S (Sigma (fun q : activeBaseNodeIndex S =>
      baseLetter '' baseFiber S q.val)) :=
  (sigmaBaseFiberEquivSelectedEdge S).symm.trans
    (Equiv.sigmaCongrRight
      (fun q => baseFiberEquivBaseLetterImageOfLinear q.val hlinear))

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
