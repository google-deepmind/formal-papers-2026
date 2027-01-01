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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ErdosRado.SourceSystem
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ErdosRado.EndhomogeneousLift

/-!
# TripleSystem.ErdosRado.Theorem

Part of the Lean 4 formalization of `other/erdos-593-obligatory-triple-systems`
(Hexagon `2611.00563v1`).
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593.TripleSystem.TriangleHost.ErdosRado

/-- Every coloring admits a coherent endhomogeneous limit chain through all
proper trace stages. -/
theorem fullEndhomogeneousLimitChainForEveryColoring :
    FullEndhomogeneousLimitChainForEveryColoring :=
  fullEndhomogeneousLimitChain_of_stoppedCoherentTraceSystems
    TraceIteration.stoppedCoherentTraceSystemsForEveryColoring

/-- Every coloring admits a full-height endhomogeneous trace. -/
theorem fullEndhomogeneousTraceForEveryColoring :
    FullEndhomogeneousTraceForEveryColoring :=
  fullEndhomogeneousTrace_of_fullEndhomogeneousLimitChain
    fullEndhomogeneousLimitChainForEveryColoring

/-- The Erdos--Rado carrier has an uncountable homogeneous pair set for every
natural-valued coloring. -/
theorem erdosRadoUncountableHomogeneousPairSet :
    ErdosRadoUncountableHomogeneousPairSet :=
  erdosRadoUncountableHomogeneousPairSet_of_fullEndhomogeneousTrace
    fullEndhomogeneousTraceForEveryColoring

/-- The Erdos--Rado carrier satisfies the local pair-Ramsey interface used by
the triangle-host argument. -/
theorem pairRamseyTriangle_erdosRadoCarrier :
    PairRamseyTriangle ErdosRadoCarrier :=
  pairRamseyTriangle_erdosRadoCarrier_of_fullEndhomogeneousTrace
    fullEndhomogeneousTraceForEveryColoring

end Erdos593.TripleSystem.TriangleHost.ErdosRado

end

end Papers.erdos_593_obligatory_triple_systems
