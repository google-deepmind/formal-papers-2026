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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiberIndex
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseApexEquiv

/-!
# Source-indexed apex equivalence for sequence lifts

For an embedded sequence lift with linear edge image, the source-edge
indices in one canonical base fibre are equivalent to the canonical-apex
image of that fibre.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v w

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- The exact source-edge index subtype at a chosen base node is equivalent
to the corresponding canonical base fibre of the embedded edge image. -/
noncomputable def baseFiberIndexEquivBaseFiber
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    (f : F.Embedding (system G)) (q : Node G) :
    Equiv (baseFiberIndex f q) (baseFiber f.edgeImage q) :=
  (Equiv.ofInjective (fun i : baseFiberIndex f q => f.edge i.val) (by
    intro i j hij
    apply Subtype.ext
    exact f.edge_injective hij)).trans
    (Set.equivOfEq (baseFiber_edgeImage_eq_range f q).symm)

/-- Under linearity of the embedded edge image, the source-edge indices in
one canonical base fibre are equivalent to the canonical-apex image of that
fibre. -/
noncomputable def baseFiberIndexEquivBaseApexImageOfLinear
    {W : Type v} {E : Type w} {F : TripleSystem W E}
    (f : F.Embedding (system G)) (q : Node G)
    (hlinear : ((system G).edgeRestriction f.edgeImage).Linear) :
    Equiv (baseFiberIndex f q) (baseApex '' baseFiber f.edgeImage q) :=
  (baseFiberIndexEquivBaseFiber f q).trans
    (baseFiberEquivBaseApexImageOfLinear q hlinear)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
