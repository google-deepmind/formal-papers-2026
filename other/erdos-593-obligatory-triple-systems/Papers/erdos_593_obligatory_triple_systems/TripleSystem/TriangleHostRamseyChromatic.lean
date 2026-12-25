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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.TriangleHostRamsey
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ObligatoryDisjointUnion

/-!
# A chromatic-cardinal consequence of the triangle-host Ramsey interface

This module converts the exact natural-colour Ramsey interface into the
strict cardinal lower bound required by the later obstruction argument.  It
is conditional on `PairRamseyTriangle`; it does not establish an
Erdős--Rado partition theorem.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

open scoped Cardinal

universe u

namespace TripleSystem
namespace TriangleHost

/-- Under the Ramsey interface, the triangle host has chromatic cardinal
strictly above `ℵ₀`. -/
theorem aleph0_lt_chromaticCardinal_of_pairRamseyTriangle
    (κ : Type u)
    (hRamsey : PairRamseyTriangle κ) :
    ℵ₀ < (system κ).chromaticCardinal := by
  by_contra hnot
  have hle : (system κ).chromaticCardinal ≤ ℵ₀ := le_of_not_gt hnot
  have hle' : (system κ).chromaticCardinal ≤ #(ULift.{u} ℕ) := by
    simpa using hle
  obtain ⟨c, hc⟩ :=
    ((system κ).chromaticCardinal_le_mk_iff (C := ULift.{u} ℕ)).mp hle'
  let d : Pair κ → ℕ := fun p ↦ (c p).down
  apply not_isProperColoring_nat_of_pairRamseyTriangle κ hRamsey d
  intro e
  rcases hc e with ⟨x, hx, y, hy, hxy⟩
  refine ⟨x, hx, y, hy, ?_⟩
  intro hdown
  apply hxy
  exact ULift.ext hdown

end TriangleHost
end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
