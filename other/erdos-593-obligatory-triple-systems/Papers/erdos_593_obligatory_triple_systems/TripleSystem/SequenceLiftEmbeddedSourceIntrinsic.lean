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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftEmbeddedSourceEndpoints
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ConstructiveForward
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.SequenceLiftChromatic

/-!
# TripleSystem.SequenceLiftEmbeddedSourceIntrinsic

Part of the Lean 4 formalization of `other/erdos-593-obligatory-triple-systems`
(Hexagon `2611.00563v1`).
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace SequenceLift

variable {V : Type u} {G : _root_.SimpleGraph V}
variable {X I : Type u} {F : TripleSystem X I}

/-- A finite linear source embedded in a sequence lift has an isolated
reduction with only even Berge cycles whenever the host graph has no odd
closed walk up to the finite Levi-edge bound of that isolated reduction. -/
theorem isolatedReduction_evenBergeCycles_of_linear_of_embedding
    [Finite I] [Fintype F.isolatedReduction.levi.edgeSet]
    (f : F.Embedding (system G)) (hlinear : F.Linear)
    (hG : ∀ ⦃v : V⦄ (q : G.Walk v v),
      q.length ≤ F.isolatedReduction.levi.edgeFinset.card → ¬ Odd q.length) :
    F.isolatedReduction.EvenBergeCycles := by
  exact TripleSystem.BergeCycleTraceTo.evenBergeCycles_of_no_odd_closedWalk_up_to
    G F.isolatedReduction
    (isolatedReduction_bergeCycleTraceTo_of_linear_of_embedding f hlinear)
    hG

/-- A finite linear source whose isolated reduction has an odd Berge cycle
cannot embed in a sequence lift over a host graph with no sufficiently short
odd closed walk. -/
theorem not_nonempty_embedding_of_not_isolatedReduction_evenBergeCycles
    [Finite I] [Fintype F.isolatedReduction.levi.edgeSet]
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.EvenBergeCycles)
    (hG : ∀ ⦃v : V⦄ (q : G.Walk v v),
      q.length ≤ F.isolatedReduction.levi.edgeFinset.card → ¬ Odd q.length) :
    ¬ Nonempty (F.Embedding (system G)) := by
  rintro ⟨f⟩
  exact hno (isolatedReduction_evenBergeCycles_of_linear_of_embedding
    f hlinear hG)

/-- A finite linear source whose isolated reduction has an odd Berge cycle
is not obligatory whenever a host graph has no countable colouring and no odd
closed walk up to the finite Levi-edge bound.  The later shift-graph package
will instantiate these two host hypotheses simultaneously. -/
theorem not_isObligatory_of_linear_of_not_isolatedReduction_evenBergeCycles_of_host
    [Finite I] [Fintype F.isolatedReduction.levi.edgeSet]
    (hGcolor : ¬ Nonempty (G.Coloring ℕ))
    (hlinear : F.Linear)
    (hno : ¬ F.isolatedReduction.EvenBergeCycles)
    (hGwalk : ∀ ⦃v : V⦄ (q : G.Walk v v),
      q.length ≤ F.isolatedReduction.levi.edgeFinset.card → ¬ Odd q.length) :
    ¬ F.IsObligatory := by
  classical
  intro hF
  exact not_nonempty_embedding_of_not_isolatedReduction_evenBergeCycles
    hlinear hno hGwalk
    (hF _ _ (system G) (aleph0_lt_chromaticCardinal hGcolor))

/-- A finite linear source embedded in a two-colourable sequence lift has an
intrinsic isolated reduction. -/
theorem isolatedReduction_intrinsic_of_linear_of_embedding
    [Finite I]
    (f : F.Embedding (system G)) (hlinear : F.Linear)
    (hG : G.Colorable 2) :
    F.isolatedReduction.Intrinsic := by
  exact TripleSystem.Constructible.intrinsic
    (isolatedReduction_constructible_of_linear_of_embedding f hlinear hG)

end SequenceLift
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
