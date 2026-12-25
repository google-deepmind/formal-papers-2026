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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.ObligatoryDisjointUnion
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Cardinal-minimal bad triple-system cores

This module isolates the cardinal-minimal-counterexample consequence needed
for the positive-atom theorem.  It deliberately does not attempt the global
colouring or the remaining closure/layering construction.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

open scoped Cardinal

universe u v

namespace TripleSystem

/-- `AtomFreeUncountablyChromaticCard F κ` says that there is a triple system
on a carrier of cardinality `κ` which is uncountably chromatic and avoids the
fixed atom `F` as a non-induced subconfiguration.  The witnesses remain in the
fixed universes, so the cardinal minimisation below is universe-local. -/
def AtomFreeUncountablyChromaticCard
    {A : Type u} {E : Type v} (F : TripleSystem A E) (κ : Cardinal.{u}) : Prop :=
  ∃ (W : Type u) (D : Type v) (H : TripleSystem W D),
    Cardinal.mk W = κ ∧
      ℵ₀ < H.chromaticCardinal ∧
        ¬ F.Appears H

/-- Select the least vertex cardinality of an uncountably chromatic triple
system which avoids a fixed atom.  This is cardinal minimisation, not
minimisation under subconfiguration inclusion. -/
theorem exists_minimalAtomFreeUncountablyChromaticCard
    {A : Type u} {E : Type v} (F : TripleSystem A E)
    (h : ∃ κ : Cardinal.{u}, AtomFreeUncountablyChromaticCard F κ) :
    ∃ κ : Cardinal.{u},
      AtomFreeUncountablyChromaticCard F κ ∧
        ∀ κ' : Cardinal.{u}, κ' < κ →
          ¬ AtomFreeUncountablyChromaticCard F κ' := by
  rcases h with ⟨κ₀, hκ₀⟩
  let B : Set Cardinal.{u} := {κ | AtomFreeUncountablyChromaticCard F κ}
  have hB : B.Nonempty := ⟨κ₀, Set.mem_ofPred.mpr hκ₀⟩
  let κ := Cardinal.lt_wf.min B hB
  refine ⟨κ, Set.mem_ofPred.mp (Cardinal.lt_wf.min_mem B hB), ?_⟩
  intro κ' hκ' hbad
  exact (Cardinal.lt_wf.not_lt_min B (Set.mem_ofPred.mpr hbad)) hκ'

/-- A triple system is locally countably chromatic below its vertex cardinal
when every restriction to a strictly smaller carrier has chromatic cardinal at
most `ℵ₀`. -/
def LocallyCountablyChromaticBelow {W : Type u} {D : Type v}
    (H : TripleSystem W D) : Prop :=
  ∀ S : Set W, Cardinal.mk S < Cardinal.mk W →
    (H.vertexRestriction S).chromaticCardinal ≤ ℵ₀

/-- Cardinal minimality of an uncountably chromatic atom-free triple system
makes every restriction to a strictly smaller carrier countably chromatic. -/
theorem locallyCountablyChromaticBelow_of_minimalBad
    {A : Type u} {E : Type v} (F : TripleSystem A E)
    {W : Type u} {D : Type v} (H : TripleSystem W D)
    {κ : Cardinal.{u}}
    (hcard : Cardinal.mk W = κ)
    (hfree : ¬ F.Appears H)
    (hmin : ∀ κ' : Cardinal.{u}, κ' < κ →
      ¬ AtomFreeUncountablyChromaticCard F κ') :
    LocallyCountablyChromaticBelow H := by
  intro S hS
  apply le_of_not_gt
  intro hunc
  apply hmin (Cardinal.mk S) (by simpa [hcard] using hS)
  unfold AtomFreeUncountablyChromaticCard
  refine ⟨(S : Type u), H.RestrictedEdge S, H.vertexRestriction S, rfl, hunc, ?_⟩
  intro happ
  exact hfree (Appears.trans F happ
    (Nonempty.intro (H.vertexRestrictionEmbedding S)))

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
