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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Constructive
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.DisjointUnionForward
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ForwardExpansion
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.IsomorphIntrinsic
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.OnePointAmalgamationIntrinsic

/-!
# Constructive systems satisfy the intrinsic conditions

This is the structural-induction endpoint for the forward half of the finite
classification.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe w

namespace TripleSystem

/-- Every system in the finite constructive class is linear, has an incident
Levi bridge at every hyperedge-node, and has only even Berge cycles. -/
theorem Constructible.intrinsic {V E : Type w}
    {F : TripleSystem V E} (h : Constructible F) : F.Intrinsic := by
  induction h with
  | ofEdgeless V =>
      exact edgeless_intrinsic V
  | ofExpansion G hG =>
      exact privateVertexExpansion_intrinsic G hG
  | disjointUnion hF hG ihF ihG =>
      exact disjointUnion_intrinsic _ _ ihF ihG
  | amalgam h₀ h₁ r₀ r₁ ih₀ ih₁ =>
      exact OnePointAmalgamation.amalgam_intrinsic _ _ r₀ r₁ ih₀ ih₁
  | ofIso hF f ihF =>
      exact (f.intrinsic_iff).mp ihF

end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
