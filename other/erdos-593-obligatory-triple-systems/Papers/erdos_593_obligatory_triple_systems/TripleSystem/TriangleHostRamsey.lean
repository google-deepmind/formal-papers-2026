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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.TriangleHostLinearity
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Obligatory

/-!
# A Ramsey interface for the triangle host

This module isolates the exact Ramsey consequence needed to rule out a
natural-number proper colouring of `TriangleHost.system`.  It does not prove
the Ramsey hypothesis itself: that remains the separate Erdős--Rado/cardinal
layer of the classical positive-atom programme.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace TripleSystem
namespace TriangleHost

/-- Every natural-number colouring of pair-vertices has a triangle all of whose
pair-faces have one colour. -/
def PairRamseyTriangle (κ : Type u) : Prop :=
  ∀ c : Pair κ → ℕ, ∃ t : Triangle κ,
    ∀ p q : Pair κ, p.val ⊆ t.val → q.val ⊆ t.val → c p = c q

/-- Under `PairRamseyTriangle`, a natural-number colouring of the triangle
host cannot be proper. -/
theorem not_isProperColoring_nat_of_pairRamseyTriangle
    (κ : Type u)
    (hRamsey : PairRamseyTriangle κ) (c : Pair κ → ℕ) :
    ¬ (system κ).IsProperColoring c := by
  intro hc
  obtain ⟨t, ht⟩ := hRamsey c
  rcases hc t with ⟨p, hp, q, hq, hpq⟩
  exact hpq (ht p q hp hq)

/-- Under `PairRamseyTriangle`, the triangle host has no proper countable
colouring expressed with natural-number colours. -/
theorem no_natProperColoring_of_pairRamseyTriangle
    (κ : Type u)
    (hRamsey : PairRamseyTriangle κ) :
    ¬ ∃ c : Pair κ → ℕ, (system κ).IsProperColoring c := by
  rintro ⟨c, hc⟩
  exact not_isProperColoring_nat_of_pairRamseyTriangle κ hRamsey c hc

end TriangleHost
end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
