/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Papers.time_hybrids_paper.Defs

/-!
# Concrete Models of `TimeHybrids.Reality` and `OrderedReality`

Constructs four concrete, non-degenerate implementations of the `Reality` and `OrderedReality`
specifications in `Defs.lean`:

1. **`staticSpaceReality`** (static space, moving matter on `Bool`): proves genuine movement at
   `swapTrans` (`not`) and proves `¬ staticSpaceReality.IsImmobileAt swapTrans` (non-collapse).
2. **`coMovingReality`** (co-moving space and matter on `Bool`): proves
   `coMovingReality.IsImmobileAt swapTrans` (zero relative movement in a co-moving frame).
3. **`zeroReality`** (pointed types `PSet` with strict morphisms `PMor` and `Option Bool`):
   simultaneously proves `ThereIsNoEscapeFromZeroTransition` for all universe transitions,
   genuine movement at `swapTrans`, and non-immobility at `swapTrans`.
4. **`orderedBoolReality`** (`OrderedReality` on `Bool` with probe `PUnit`): exhibits a strictly
   ordered pair of transitions under `derivedTransitionPartialOrder`.
-/

namespace Papers.time_hybrids_paper

open CategoryTheory Opposite

public section

/-! ### Two-State Universe (`Bool`) and Basic Transitions -/

/-- Identity universe transition on `Bool`. -/
@[expose] def idTrans : (Bool : Type 0) ⟶ Bool :=
  𝟙 Bool

/-- Swap universe transition `not : Bool → Bool`. -/
@[expose] def swapTrans : (Bool : Type 0) ⟶ Bool :=
  TypeCat.ofHom Bool.not

/-- Static object-constrained functor on `(Type 0, Bool)`. -/
@[expose] def staticBoolFunctor :
    ObjectConstrainedFunctor (Type 0) Bool (Type 0) Bool :=
  ObjectConstrainedFunctor.constId (Type 0) Bool (Type 0) Bool

/-- Dynamic (identity) object-constrained functor on `(Type 0, Bool)`. -/
@[expose] def dynamicBoolFunctor :
    ObjectConstrainedFunctor (Type 0) Bool (Type 0) Bool where
  functor := 𝟭 (Type 0)
  objectTypeConstraint := rfl

/-! ### Model 1: Static Space, Moving Matter -/

/-- Concrete `Reality` on `Bool` with static virtual space and dynamic matter. -/
@[expose] def staticSpaceReality :
    Reality (Type 0) (Type 0) (Type 0) (𝟭 (Type 0)) (Profunctor.id (C := Type 0)) where
  U := Bool
  PrePlace := Bool
  PreThing := Bool
  preThingCollectionPrePlace := 𝟙 Bool
  prePlaceFunctor := staticBoolFunctor
  preThingCollectionFunctor := dynamicBoolFunctor

/-- In `staticSpaceReality`, the universe is immobile at `idTrans`. -/
theorem staticSpace_immobile_at_id :
    staticSpaceReality.IsImmobileAt idTrans :=
  rfl

/-- In `staticSpaceReality`, `dynamicBoolFunctor` is a movement at `swapTrans`. -/
theorem staticSpace_dynamic_isMovement_at_swap :
    staticSpaceReality.IsMovementAt dynamicBoolFunctor swapTrans :=
  rfl

/-- **Non-collapse:** in `staticSpaceReality`, `swapTrans` is not immobile. -/
theorem staticSpace_not_immobile_at_swap :
    ¬ staticSpaceReality.IsImmobileAt swapTrans := by
  intro h
  have hfalse := congrArg (fun (f : (Bool : Type 0) ⟶ Bool) => f false) h
  exact Bool.noConfusion hfalse

/-! ### Model 2: Co-Moving Space and Matter -/

/-- Concrete `Reality` on `Bool` where virtual space and material matter evolve together. -/
@[expose] def coMovingReality :
    Reality (Type 0) (Type 0) (Type 0) (𝟭 (Type 0)) (Profunctor.id (C := Type 0)) where
  U := Bool
  PrePlace := Bool
  PreThing := Bool
  preThingCollectionPrePlace := 𝟙 Bool
  prePlaceFunctor := dynamicBoolFunctor
  preThingCollectionFunctor := dynamicBoolFunctor

/-- In `coMovingReality`, `swapTrans` has zero relative movement (immobility holds). -/
theorem coMoving_immobile_at_swap :
    coMovingReality.IsImmobileAt swapTrans :=
  rfl

/-! ### Model 3: Pointed Types (`PSet`) and `ThereIsNoEscapeFromZeroTransition` -/

/-- A pointed type `(carrier, pt)`, where `pt` models the empty ("nothing") state. -/
structure PSet where
  /-- Underlying type. -/
  carrier : Type 0
  /-- Distinguished empty ("nothing") basepoint. -/
  pt : carrier

/-- Strict (basepoint-preserving) morphisms between pointed types. -/
@[ext]
structure PMor (A B : PSet) where
  /-- Underlying function. -/
  fn : A.carrier → B.carrier
  /-- Basepoint preservation ("no thing evolves from nothing"). -/
  pt_eq : fn A.pt = B.pt

/-- Category instance on pointed types and strict basepoint-preserving morphisms. -/
instance instCategoryPSet : Category.{0} PSet where
  Hom A B := PMor A B
  id A := ⟨id, rfl⟩
  comp f g := ⟨fun x => g.fn (f.fn x), by rw [f.pt_eq, g.pt_eq]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Canonical zero endomorphism on a pointed type, collapsing every state to `A.pt`. -/
@[expose] def zeroPMor (A : PSet) : A ⟶ A :=
  ⟨fun _ => A.pt, rfl⟩

/-- Profunctor from `PSet` (material) to `Type 0` (virtual) via underlying placement functions. -/
@[expose] def pSetToTypeProfCore : ProfunctorCore.{0} (Type 0) PSet where
  obj Y A := A.carrier → Y
  map g f := TypeCat.ofHom fun h a => g (h (f.fn a))
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- Bundled Mathlib profunctor `Profunctor (Type 0) PSet`. -/
@[expose] def pSetToTypeProf : Profunctor.{0} (Type 0) PSet :=
  Profunctor.ofCore pSetToTypeProfCore

/-- Pointed type `Option Bool` with basepoint `none` ("nothing"). -/
@[expose] def optionBoolPSet : PSet where
  carrier := Option Bool
  pt := none

/-- Functor `Type 0 ⥤ PSet` sending `X` to `(Option X, none)` and `f` to `Option.map f`. -/
@[expose] def optionPSetFunctor : Type 0 ⥤ PSet where
  obj X := ⟨Option X, none⟩
  map f := ⟨Option.map f, rfl⟩
  map_id _ := PMor.ext (funext fun x => by cases x <;> rfl)
  map_comp _ _ := PMor.ext (funext fun x => by cases x <;> rfl)

/-- Functor `Type 0 ⥤ Type 0` sending `X` to `Option X` and `f` to `Option.map f`. -/
@[expose] def optionTypeFunctor : Type 0 ⥤ Type 0 where
  obj X := Option X
  map f := TypeCat.ofHom (Option.map f)
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ := by
    ext x
    cases x <;> rfl

/-- Static object-constrained functor on `Option Bool`. -/
@[expose] def staticOptionBoolFunctor :
    ObjectConstrainedFunctor (Type 0) Bool (Type 0) (Option Bool) :=
  ObjectConstrainedFunctor.constId (Type 0) Bool (Type 0) (Option Bool)

/-- Dynamic object-constrained functor on `Option Bool`. -/
@[expose] def dynamicOptionBoolFunctor :
    ObjectConstrainedFunctor (Type 0) Bool (Type 0) (Option Bool) where
  functor := optionTypeFunctor
  objectTypeConstraint := rfl

/-- Dynamic material object-constrained functor into `(PSet, optionBoolPSet)`. -/
@[expose] def dynamicOptionPSetFunctor :
    ObjectConstrainedFunctor (Type 0) Bool PSet optionBoolPSet where
  functor := optionPSetFunctor
  objectTypeConstraint := rfl

/-- Concrete `Reality` on `Option Bool` over `PSet`, modeling "no thing evolves from nothing". -/
@[expose] def zeroReality :
    Reality (Type 0) (Type 0) PSet (𝟭 PSet) pSetToTypeProf where
  U := Bool
  PrePlace := Option Bool
  PreThing := optionBoolPSet
  preThingCollectionPrePlace := id
  prePlaceFunctor := staticOptionBoolFunctor
  preThingCollectionFunctor := dynamicOptionPSetFunctor

/-- **Zero absorption:** `zeroReality` satisfies `ThereIsNoEscapeFromZeroTransition` for every
universe transition `τ : Bool ⟶ Bool`. -/
theorem zeroReality_noEscapeFromZero :
    zeroReality.ThereIsNoEscapeFromZeroTransition (zeroPMor optionBoolPSet) := by
  intro τ
  exact PMor.ext (funext fun _ => rfl)

/-- In `zeroReality`, `dynamicOptionBoolFunctor` is a movement at `swapTrans`. -/
theorem zeroReality_dynamic_isMovement_at_swap :
    zeroReality.IsMovementAt dynamicOptionBoolFunctor swapTrans := by
  funext x
  cases x <;> rfl

/-- **Non-collapse with zero absorption:** in `zeroReality`, `swapTrans` is not immobile. -/
theorem zeroReality_not_immobile_at_swap :
    ¬ zeroReality.IsImmobileAt swapTrans := by
  intro h
  have hfalse := congrFun h (some false)
  exact Bool.noConfusion (Option.some.inj hfalse)

/-! ### Model 4: Concrete `OrderedReality` on `Bool` -/

/-- `PartialOrder` on generalized elements `PUnit ⟶ Bool` induced by `Bool`'s linear order. -/
@[instance_reducible] def boolElementOrder : PartialOrder ((PUnit : Type 0) ⟶ Bool) where
  le e₁ e₂ := e₁ PUnit.unit ≤ e₂ PUnit.unit
  le_refl _ := le_refl _
  le_trans _ _ _ h₁₂ h₂₃ := le_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext u
    cases u
    exact le_antisymm h₁₂ h₂₁

/-- Concrete `OrderedReality` on `Bool` with probe `PUnit`. -/
@[expose] def orderedBoolReality :
    OrderedReality (Type 0) (Type 0) (Type 0) (𝟭 (Type 0)) (Profunctor.id (C := Type 0)) where
  reality := staticSpaceReality
  A := PUnit
  elementOrder := boolElementOrder
  elementsSeparateTransitions := by
    intro t₁ t₂ h
    dsimp only [staticSpaceReality] at t₁ t₂ h ⊢
    ext b
    have hb := congrArg (fun (f : (PUnit : Type 0) ⟶ Bool) => f PUnit.unit)
      (h (TypeCat.ofHom fun _ => b))
    simpa only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply] using hb

/-- Constant `false` transition is strictly below constant `true` transition in
`orderedBoolReality.derivedTransitionPartialOrder`. -/
theorem orderedBoolReality_nontrivial :
    let : PartialOrder orderedBoolReality.reality.UniverseTransition :=
      orderedBoolReality.derivedTransitionPartialOrder
    (TypeCat.ofHom (fun _ : Bool => false) : orderedBoolReality.reality.UniverseTransition) <
      (TypeCat.ofHom (fun _ : Bool => true) : orderedBoolReality.reality.UniverseTransition) := by
  let : PartialOrder orderedBoolReality.reality.UniverseTransition :=
    orderedBoolReality.derivedTransitionPartialOrder
  refine lt_of_le_of_ne ?_ ?_
  · exact fun _ => Bool.false_le true
  · intro h
    have hfalse := congrArg (fun (f : (Bool : Type 0) ⟶ Bool) => f false) h
    exact Bool.false_ne_true hfalse

end

end Papers.time_hybrids_paper
