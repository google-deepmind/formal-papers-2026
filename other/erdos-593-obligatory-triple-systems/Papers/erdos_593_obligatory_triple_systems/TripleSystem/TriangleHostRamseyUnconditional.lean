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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ErdosRado.Theorem
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.TriangleHostRamseyTransport

/-!
# TripleSystem.TriangleHostRamseyUnconditional

Part of the Lean 4 formalization of `other/erdos-593-obligatory-triple-systems`
(Hexagon `2611.00563v1`).
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593.TripleSystem

universe u v

/-- Every non-linear triple system fails obligatoriness. -/
theorem not_isObligatory_of_not_linear
    {V : Type u} {E : Type v}
    (F : TripleSystem V E) (hnotlinear : ¬ F.Linear) :
    ¬ F.IsObligatory :=
  TriangleHostTransport.not_isObligatory_of_not_linear_of_exactTriangleHost
    F hnotlinear TriangleHost.ErdosRadoCarrier
      TriangleHost.ErdosRado.pairRamseyTriangle_erdosRadoCarrier

end Erdos593.TripleSystem

end

end Papers.erdos_593_obligatory_triple_systems
