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

public import Papers.erdos_593_obligatory_triple_systems.Graph.ShiftGraphHost
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftEmbeddedSourceEndpoints
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftChromatic
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.FiniteLiftGeneratedBergeCycleTrace

/-!
# Odd Berge-cycle obstruction from shift-graph hosts
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {X I : Type u} {F : TripleSystem X I}

/-- A specified odd Berge cycle in the isolated reduction prevents embedding
into the corresponding shift-graph sequence lift. -/
theorem not_nonempty_embedding_shiftHost_of_oddBergeCycle
    [Finite I] (hlinear : F.Linear)
    {z : F.NonIsolatedPoint ⊕ I}
    (c : F.isolatedReduction.levi.Walk z z) (hc : c.IsCycle)
    (hodd : ¬ 4 ∣ c.length) :
    ¬ Nonempty (F.Embedding (system (ShiftGraph.hostGraph.{u} c.length))) := by
  rintro ⟨f⟩
  have hgenerated :=
    isolatedReduction_finiteLiftGenerated_of_linear_of_embedding f hlinear
  have htrace := TripleSystem.FiniteLiftGenerated.bergeCycleTraceTo
    (ShiftGraph.hostGraph.{u} c.length) hgenerated
  have heven := TripleSystem.BergeCycleTraceTo.evenBergeCycles_up_to
    (ShiftGraph.hostGraph.{u} c.length) htrace c.length
    (ShiftGraph.hostGraph_no_odd_closedWalk_up_to c.length)
    c hc (by omega)
  exact hodd heven

/-- A finite linear triple system whose isolated reduction has an odd Berge
cycle is not obligatory. -/
theorem not_isObligatory_of_linear_of_not_isolatedReduction_evenBergeCycles_shiftHost
    (F : TripleSystem X I) [Finite I]
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.EvenBergeCycles) :
    ¬ F.IsObligatory := by
  classical
  rw [TripleSystem.EvenBergeCycles] at hno
  push Not at hno
  obtain ⟨z, c, hc, hodd⟩ := hno
  intro hF
  have hembedding := hF _ _
    (system (ShiftGraph.hostGraph.{u} c.length))
    (aleph0_lt_chromaticCardinal
      (ShiftGraph.hostGraph_not_nonempty_coloring_nat c.length))
  exact not_nonempty_embedding_shiftHost_of_oddBergeCycle hlinear c hc hodd
    hembedding

end SequenceLift

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
