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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ErdosRado.CanonicalTrace
public import Mathlib.Order.TransfiniteIteration

/-!
# Transfinite set iteration for the Erdos--Rado trace route

This file records the Mathlib transfinite-recursion interface used by the
canonical-trace route. It is deliberately generic: a later construction must
supply the inflationary extension step and prove that its added trace nodes
satisfy the required coloring invariants.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593
namespace TripleSystem
namespace TriangleHost
namespace ErdosRado
namespace TraceIteration

/-- A potential trace entry records the ordinal stage and the selected carrier point. -/
abbrev TraceStage : Type 1 := Ordinal × TraceCarrier

/-- The complete lattice on which the trace-extension step is iterated. -/
abbrev TraceStageSet : Type 1 := Set TraceStage

variable (step : TraceStageSet → TraceStageSet)

/-- The transfinite run of a trace-extension step, initialized at the empty set. -/
noncomputable def run (eta : Ordinal) : TraceStageSet :=
  supTransfiniteIterate step eta ∅

/-- The zero stage of the trace run is empty. -/
@[simp]
theorem run_zero : run step 0 = ∅ := by
  change supTransfiniteIterate step (0 : Ordinal) (∅ : TraceStageSet) = ∅
  rw [← Ordinal.bot_eq_zero]
  exact supTransfiniteIterate_bot step (∅ : TraceStageSet)

/-- A successor stage applies the extension step once. -/
theorem run_succ (eta : Ordinal) (h_eta : ¬ IsMax eta) :
    run step (Order.succ eta) = step (run step eta) := by
  simpa [run] using
    (supTransfiniteIterate_succ_of_not_isMax step (∅ : TraceStageSet) h_eta)

/-- Ordinals have no maximal element, so the successor rewrite has no side condition. -/
theorem run_succ_ordinal (eta : Ordinal) :
    run step (Order.succ eta) = step (run step eta) := by
  exact run_succ step eta (not_isMax eta)

/-- A limit stage is the supremum of all earlier stages. -/
theorem run_limit (eta : Ordinal) (h_eta : Order.IsSuccLimit eta) :
    run step eta = ⨆ xi : Set.Iio eta, run step xi.val := by
  simpa [run] using
    (supTransfiniteIterate_limit step (∅ : TraceStageSet) h_eta)

/-- Inflationarity of the extension step makes the transfinite run monotone. -/
theorem monotone_run (hinfl : ∀ s : TraceStageSet, s ⊆ step s) :
    Monotone (run step) := by
  exact supTransfiniteIterate_monotone ∅ hinfl

end TraceIteration
end ErdosRado
end TriangleHost
end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
