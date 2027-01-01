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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseApex

/-!
# Fibre-local apex equivalence for sequence lifts

Under a linear restriction, the canonical apex map gives an explicit
equivalence from one selected base fibre to its own apex image. This remains
fibre-local: it makes no identification between images from different base
fibres and asserts no global union, cardinality, or trace decomposition.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Under a linear restriction, the canonical apex map identifies one
canonical base fibre with its own apex image. -/
noncomputable def baseFiberEquivBaseApexImageOfLinear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    Equiv (baseFiber S q) (baseApex '' baseFiber S q) :=
  Equiv.ofBijective
    (fun e =>
      Subtype.mk (baseApex e.val)
        (by
          exact Exists.intro e.val (And.intro e.property rfl)))
    (by
      exact And.intro
        (by
          intro e1 e2 h
          apply Subtype.ext
          exact baseApex_injOn_baseFiber_of_linear q hlinear e1.property e2.property
            (congrArg Subtype.val h))
        (by
          intro y
          apply Exists.elim y.property
          intro e he
          exact Exists.intro (Subtype.mk e he.left) (Subtype.ext he.right)))

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
