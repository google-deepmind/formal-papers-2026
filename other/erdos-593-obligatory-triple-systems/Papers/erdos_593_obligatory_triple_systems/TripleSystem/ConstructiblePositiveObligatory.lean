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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.CompleteBipartiteAtomObligatory
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.BridgeBlockRunningIntersection
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ObligatoryConstructible

/-!
# Obligatory constructible triple systems

The all-parameter balanced complete-bipartite expansion atom theorem closes
the finite constructive closure argument: every constructible triple system
is obligatory.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace TripleSystem

/-- Every finite constructible triple system is obligatory. -/
theorem Constructible.isObligatory
    {V E : Type u} {F : TripleSystem V E} (hF : Constructible F) :
    F.IsObligatory := by
  apply hF.isObligatory_of_positive_completeBipartiteNN
  intro n _
  simpa only [completeBipartiteExpansionAtom] using
    (completeBipartiteExpansionAtom_isObligatory.{u} n)

/-- A finite triple system whose isolated reduction is intrinsic is
obligatory. -/
theorem intrinsic_isolatedReduction_isObligatory
    {V E : Type u} (F : TripleSystem V E) [Finite V] [Finite E]
    (hF : F.isolatedReduction.Intrinsic) : F.IsObligatory := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype E := Fintype.ofFinite E
  let : DecidableEq V := Classical.decEq V
  let : DecidableEq E := Classical.decEq E
  apply IsObligatory.of_isolatedReduction
  apply Constructible.isObligatory
  exact (BridgeBlock.isolatedReduction_constructible_iff_intrinsic F).mpr hF

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
