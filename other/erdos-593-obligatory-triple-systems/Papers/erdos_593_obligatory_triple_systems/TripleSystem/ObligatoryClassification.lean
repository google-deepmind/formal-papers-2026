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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.TriangleHostRamseyUnconditional
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftMissingBridgeUnconditional
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ShiftGraphBergeObstruction
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ConstructiblePositiveObligatory

/-!
# Finite obligatory triple-system classification

The theorem is deliberately stated through the isolated reduction.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace TripleSystem

/-- A finite triple system is obligatory exactly when its isolated reduction
satisfies the intrinsic structural conditions. -/
theorem isObligatory_iff_isolatedReduction_intrinsic
    {V E : Type u} (F : TripleSystem V E) [Finite V] [Finite E] :
    F.IsObligatory ↔ F.isolatedReduction.Intrinsic := by
  let : Fintype V := Fintype.ofFinite V
  let : Fintype E := Fintype.ofFinite E
  constructor
  · intro hF
    have hlinear : F.Linear := by
      by_contra hn
      exact (not_isObligatory_of_not_linear F hn) hF
    refine ⟨F.isolatedReduction_linear hlinear, ?_, ?_⟩
    · by_contra hbridge
      exact (not_isObligatory_of_linear_of_not_isolatedReduction_bridgeAtEveryEdge
        F hlinear hbridge) hF
    · by_contra hberge
      exact
        (SequenceLift.not_isObligatory_of_linear_of_not_isolatedReduction_evenBergeCycles_shiftHost
        F hlinear hberge) hF
  · exact intrinsic_isolatedReduction_isObligatory F

/-- Equivalent constructive form, still correctly phrased on the isolated
reduction. -/
theorem isObligatory_iff_constructible_isolatedReduction
    {V E : Type u} (F : TripleSystem V E) [Finite V] [Finite E] :
    F.IsObligatory ↔ Constructible F.isolatedReduction := by
  rw [isObligatory_iff_isolatedReduction_intrinsic]
  exact (BridgeBlock.isolatedReduction_constructible_iff_intrinsic F).symm

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
