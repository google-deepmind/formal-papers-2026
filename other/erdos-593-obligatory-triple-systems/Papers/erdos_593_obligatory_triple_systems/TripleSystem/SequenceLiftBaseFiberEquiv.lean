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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftBaseFiber

/-!
# Fibre-local equivalence for sequence lifts

Under a linear restriction, the canonical base letter is an explicit
equivalence from each selected base fibre to its own image.  This is a
fibre-local structural interface; it makes no identification between images
from different base fibres and asserts no global trace decomposition.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}

/-- Under a linear restriction, the canonical base letter identifies one
canonical base fibre with its own base-letter image. -/
noncomputable def baseFiberEquivBaseLetterImageOfLinear
    {S : Set (Edge G)} (q : Node G)
    (hlinear : ((system G).edgeRestriction S).Linear) :
    baseFiber S q ≃ (baseLetter '' baseFiber S q) :=
  Equiv.ofBijective
    (fun e => ⟨baseLetter e.val, ⟨e.val, e.property, rfl⟩⟩)
    (by
      constructor
      · intro e₁ e₂ h
        apply Subtype.ext
        exact baseLetter_injOn_baseFiber_of_linear q hlinear e₁.property e₂.property
          (congrArg Subtype.val h)
      · rintro ⟨letter, e, he, rfl⟩
        exact ⟨⟨e, he⟩, rfl⟩)

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
