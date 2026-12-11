/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Papers.time_hybrids_paper.Defs

import Papers.time_hybrids_paper.Models

/-!
# Main Existence, Non-Collapse, Zero-Absorption, and Order Theorems for Time Hybrids

Packages the unconditional non-vacuity, non-collapse, co-moving invariance, zero-absorption,
and derived-order results for the categorical `Reality` and `OrderedReality` framework.

## Main theorems

- `exists_reality_with_movement_and_not_immobile`: unconditional existence of a `Reality` with a
  universe transition that admits a valid movement functor while provably violating immobility.
- `exists_comoving_reality_immobile_at_swap`: unconditional existence of a co-moving `Reality`
  that is immobile at a non-identity universe transition.
- `exists_zero_reality_noEscape_and_nonCollapse`: unconditional existence of a `Reality` over a
  pointed material category simultaneously satisfying `ThereIsNoEscapeFromZeroTransition`,
  genuine movement, and non-immobility.
- `exists_nontrivial_orderedReality`: unconditional existence of an `OrderedReality` whose
  `derivedTransitionPartialOrder` contains a strictly ordered pair of universe transitions.
-/

namespace Papers.time_hybrids_paper

open CategoryTheory

public section

/-- **Theorem 1 (Non-Vacuity and Non-Collapse):** There exists a `Reality` on `Type 0` together
with a universe transition `τ` and a movement functor `M` such that `M` is a movement at `τ`
while `τ` is not immobile. -/
theorem exists_reality_with_movement_and_not_immobile :
    ∃ (R : Reality (Type 0) (Type 0) (Type 0) (𝟭 (Type 0)) (Profunctor.id (C := Type 0)))
      (M : R.PrePlaceFunctor) (τ : R.UniverseTransition),
      R.IsMovementAt M τ ∧ ¬ R.IsImmobileAt τ :=
  ⟨staticSpaceReality, dynamicBoolFunctor, swapTrans,
    staticSpace_dynamic_isMovement_at_swap, staticSpace_not_immobile_at_swap⟩

/-- **Theorem 2 (Co-Moving Frame Invariance):** There exists a `Reality` on `Type 0` and a
non-identity universe transition `τ ≠ 𝟙 R.U` at which `R` is immobile. -/
theorem exists_comoving_reality_immobile_at_swap :
    ∃ (R : Reality (Type 0) (Type 0) (Type 0) (𝟭 (Type 0)) (Profunctor.id (C := Type 0)))
      (τ : R.UniverseTransition),
      τ ≠ 𝟙 R.U ∧ R.IsImmobileAt τ := by
  refine ⟨coMovingReality, swapTrans, ?_, coMoving_immobile_at_swap⟩
  intro h
  have hfalse := congrArg (fun (f : (Bool : Type 0) ⟶ Bool) => f false) h
  simp only [swapTrans, TypeCat.ofHom_apply] at hfalse
  exact Bool.noConfusion hfalse

/-- **Theorem 3 (Zero Absorption with Non-Collapse):** There exists a material category `CategoryM`,
a profunctor `P`, a `Reality` `R`, a zero endomorphism `z`, a universe transition `τ`, and a
movement functor `M` simultaneously satisfying `ThereIsNoEscapeFromZeroTransition R z`,
`R.IsMovementAt M τ`, and `¬ R.IsImmobileAt τ`. -/
theorem exists_zero_reality_noEscape_and_nonCollapse :
    ∃ (CategoryM : Type 1) (_ : Category.{0} CategoryM)
      (P : Profunctor.{0} (Type 0) CategoryM)
      (R : Reality (Type 0) (Type 0) CategoryM (𝟭 CategoryM) P)
      (z : R.PreThingCollection ⟶ R.PreThingCollection)
      (M : R.PrePlaceFunctor) (τ : R.UniverseTransition),
      R.ThereIsNoEscapeFromZeroTransition z ∧
      R.IsMovementAt M τ ∧
      ¬ R.IsImmobileAt τ :=
  ⟨PSet, instCategoryPSet, pSetToTypeProf, zeroReality, zeroPMor optionBoolPSet,
    dynamicOptionBoolFunctor, swapTrans,
    zeroReality_noEscapeFromZero,
    zeroReality_dynamic_isMovement_at_swap,
    zeroReality_not_immobile_at_swap⟩

/-- **Theorem 4 (Nontrivial Ordered Reality):** There exists an `OrderedReality` on `Type 0`
whose derived transition partial order contains two strictly ordered universe transitions. -/
theorem exists_nontrivial_orderedReality :
    ∃ (O : OrderedReality (Type 0) (Type 0) (Type 0) (𝟭 (Type 0)) (Profunctor.id (C := Type 0))),
      letI := O.derivedTransitionPartialOrder
      ∃ t₁ t₂ : O.reality.UniverseTransition, t₁ < t₂ :=
  ⟨orderedBoolReality,
    TypeCat.ofHom (fun _ : Bool => false),
    TypeCat.ofHom (fun _ : Bool => true),
    orderedBoolReality_nontrivial⟩

end

end Papers.time_hybrids_paper
