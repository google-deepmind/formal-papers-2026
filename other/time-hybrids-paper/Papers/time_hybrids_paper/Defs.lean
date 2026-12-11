/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Mathlib.CategoryTheory.Profunctor.Basic
public import Mathlib.Order.Basic

/-!
# Categorical Specification of Time Hybrids Reality, Movement, Zero Absorption, and Order

Pointfree categorical formalization of a dynamic reality inspired by Fred Van Oystaeyen's
*Time Hybrids*, built on Mathlib's `CategoryTheory.Profunctor`.

## Main declarations

- `Het`, `leftAct`, `rightAct`: heteromorphisms and contravariant/covariant actions of a
  material-to-virtual profunctor `P : Profunctor CategoryV CategoryM`.
- `leftAct_id`, `leftAct_comp`, `rightAct_id`, `rightAct_comp`, `action_comm`: identity,
  composition, and interchange laws for profunctor hom-actions.
- `ObjectConstrainedFunctor`, `ObjectConstrainedFunctor.mapTransition`: functors constrained on a
  distinguished object together with transition transport along the object equality.
- `Reality`: core specification coupling a dynamic category `CategoryD`, virtual category
  `CategoryV`, material category `CategoryM`, collection endofunctor `CollectionFunctorM`, and
  connecting profunctor `ProfunctorMV`.
- `Reality.IsMovementAt`, `Reality.IsImmobileAt`, `Reality.IsMovement`, `Reality.IsImmobile`:
  pointfree movement and immobility predicates.
- `ThereIsNoEscapeFromZeroTransition`: zero-transition absorption axiom ("no thing evolves from
  nothing").
- `OrderedReality`, `OrderedReality.derivedTransitionPartialOrder`: pointwise `PartialOrder` on
  universe transitions derived from an ordered space of generalized elements under a separation
  principle.
-/

namespace Papers.time_hybrids_paper

open CategoryTheory Opposite

public section

universe uD vD uV vV uM vM w

/-! ### Profunctor Heteromorphisms and Hom-Actions -/

/-- Heteromorphisms from a material object `X : CategoryM` to a virtual object `Y : CategoryV`
under a profunctor `P : Profunctor CategoryV CategoryM` (`CategoryV ⥤ CategoryMᵒᵖ ⥤ Type w`). -/
abbrev Het {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) (X : CategoryM) (Y : CategoryV) : Type w :=
  (P.obj Y).obj (op X)

/-- Contravariant left action of a material morphism `f : X₁ ⟶ X₂` on `h : Het P X₂ Y`. -/
@[expose] def leftAct {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) {X₁ X₂ : CategoryM} {Y : CategoryV}
    (f : X₁ ⟶ X₂) (h : Het P X₂ Y) : Het P X₁ Y :=
  (P.obj Y).map f.op h

/-- Covariant right action of a virtual morphism `g : Y₁ ⟶ Y₂` on `h : Het P X Y₁`. -/
@[expose] def rightAct {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) {X : CategoryM} {Y₁ Y₂ : CategoryV}
    (h : Het P X Y₁) (g : Y₁ ⟶ Y₂) : Het P X Y₂ :=
  (P.map g).app (op X) h

/-- Left action preserves identities. -/
@[simp]
theorem leftAct_id {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) {X : CategoryM} {Y : CategoryV}
    (h : Het P X Y) :
    leftAct P (𝟙 X) h = h := by
  simp only [leftAct, op_id, Functor.map_id, types_id_apply]

/-- Left action respects composition contravariantly (diagrammatic order). -/
theorem leftAct_comp {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) {X₁ X₂ X₃ : CategoryM} {Y : CategoryV}
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : Het P X₃ Y) :
    leftAct P f (leftAct P g h) = leftAct P (f ≫ g) h := by
  simp only [leftAct, op_comp, Functor.map_comp, types_comp_apply]

/-- Right action preserves identities. -/
@[simp]
theorem rightAct_id {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) {X : CategoryM} {Y : CategoryV}
    (h : Het P X Y) :
    rightAct P h (𝟙 Y) = h := by
  simp only [rightAct, Functor.map_id, NatTrans.id_app, types_id_apply]

/-- Right action respects composition covariantly. -/
theorem rightAct_comp {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM) {X : CategoryM} {Y₁ Y₂ Y₃ : CategoryV}
    (h : Het P X Y₁) (g : Y₁ ⟶ Y₂) (k : Y₂ ⟶ Y₃) :
    rightAct P (rightAct P h g) k = rightAct P h (g ≫ k) := by
  simp only [rightAct, Functor.map_comp, NatTrans.comp_app, types_comp_apply]

/-- Interchange (commutativity) law between left and right profunctor hom-actions. -/
theorem action_comm {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    (P : Profunctor.{w} CategoryV CategoryM)
    {X₁ X₂ : CategoryM} {Y₁ Y₂ : CategoryV}
    (f : X₁ ⟶ X₂) (h : Het P X₂ Y₁) (g : Y₁ ⟶ Y₂) :
    rightAct P (leftAct P f h) g = leftAct P f (rightAct P h g) := by
  have hnat := types_congr_hom ((P.map g).naturality f.op) h
  simpa only [leftAct, rightAct, types_comp_apply] using hnat

/-! ### Object-Constrained Functors and Transition Transport -/

/-- A functor `Category₁ ⥤ Category₂` constrained to send a distinguished object `Obj₁` to
`Obj₂`. -/
structure ObjectConstrainedFunctor
    (Category₁ : Type uD) [Category.{vD} Category₁] (Obj₁ : Category₁)
    (Category₂ : Type uV) [Category.{vV} Category₂] (Obj₂ : Category₂) where
  /-- Underlying functor. -/
  functor : Category₁ ⥤ Category₂
  /-- Witness that `functor.obj Obj₁ = Obj₂`. -/
  objectTypeConstraint : functor.obj Obj₁ = Obj₂

/-- Transport an endomorphism `τ : Obj₁ ⟶ Obj₁` to an endomorphism `Obj₂ ⟶ Obj₂` along
`F.objectTypeConstraint`. -/
@[expose] def ObjectConstrainedFunctor.mapTransition
    {Category₁ : Type uD} [Category.{vD} Category₁] {Obj₁ : Category₁}
    {Category₂ : Type uV} [Category.{vV} Category₂] {Obj₂ : Category₂}
    (F : ObjectConstrainedFunctor Category₁ Obj₁ Category₂ Obj₂)
    (τ : Obj₁ ⟶ Obj₁) : Obj₂ ⟶ Obj₂ :=
  F.objectTypeConstraint ▸ (F.functor.map τ)

/-- When `objectTypeConstraint` is `rfl`, `mapTransition` reduces definitionally to
`F.functor.map τ`. -/
@[simp]
theorem ObjectConstrainedFunctor.mapTransition_of_rfl
    {Category₁ : Type uD} [Category.{vD} Category₁] {Obj₁ : Category₁}
    {Category₂ : Type uV} [Category.{vV} Category₂]
    (F : Category₁ ⥤ Category₂) (τ : Obj₁ ⟶ Obj₁) :
    (ObjectConstrainedFunctor.mk F rfl).mapTransition τ = F.map τ :=
  rfl

/-- Constant object-constrained functor sending every endomorphism to `𝟙 Obj₂`. -/
@[expose] def ObjectConstrainedFunctor.constId
    (Category₁ : Type uD) [Category.{vD} Category₁] (Obj₁ : Category₁)
    (Category₂ : Type uV) [Category.{vV} Category₂] (Obj₂ : Category₂) :
    ObjectConstrainedFunctor Category₁ Obj₁ Category₂ Obj₂ where
  functor := (Functor.const Category₁).obj Obj₂
  objectTypeConstraint := rfl

/-! ### The `Reality` Specification -/

/-- Categorical specification of a dynamic `Reality` coupling a dynamic category `CategoryD`,
a virtual category `CategoryV`, a material category `CategoryM`, a material collection functor
`CollectionFunctorM`, and a material-to-virtual profunctor `ProfunctorMV`. -/
structure Reality
    (CategoryD : Type uD) [Category.{vD} CategoryD]
    (CategoryV : Type uV) [Category.{vV} CategoryV]
    (CategoryM : Type uM) [Category.{vM} CategoryM]
    (CollectionFunctorM : CategoryM ⥤ CategoryM)
    (ProfunctorMV : Profunctor.{w} CategoryV CategoryM) where
  /-- Distinguished universe time/state object. -/
  U : CategoryD
  /-- Distinguished virtual pre-place object. -/
  PrePlace : CategoryV
  /-- Distinguished material pre-thing object. -/
  PreThing : CategoryM
  /-- Connectivity locating material pre-thing collections in virtual pre-places. -/
  preThingCollectionPrePlace : Het ProfunctorMV (CollectionFunctorM.obj PreThing) PrePlace
  /-- Functor mapping universe transitions to virtual pre-place transitions. -/
  prePlaceFunctor : ObjectConstrainedFunctor CategoryD U CategoryV PrePlace
  /-- Functor mapping universe transitions to material pre-thing collection transitions. -/
  preThingCollectionFunctor :
    ObjectConstrainedFunctor CategoryD U CategoryM (CollectionFunctorM.obj PreThing)

namespace Reality

variable {CategoryD : Type uD} [Category.{vD} CategoryD]
  {CategoryV : Type uV} [Category.{vV} CategoryV]
  {CategoryM : Type uM} [Category.{vM} CategoryM]
  {CollectionFunctorM : CategoryM ⥤ CategoryM}
  {ProfunctorMV : Profunctor.{w} CategoryV CategoryM}

/-- Material pre-thing collection object `CollectionFunctorM.obj R.PreThing`. -/
abbrev PreThingCollection
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV) : CategoryM :=
  CollectionFunctorM.obj R.PreThing

/-- Universe transitions `R.U ⟶ R.U`. -/
abbrev UniverseTransition
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV) : Type vD :=
  R.U ⟶ R.U

/-- Candidate movement functors from `(CategoryD, R.U)` to `(CategoryV, R.PrePlace)`. -/
abbrev PrePlaceFunctor
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV) :=
  ObjectConstrainedFunctor CategoryD R.U CategoryV R.PrePlace

/-- Pointfree movement equation at a universe transition `τ`: the left-action of the induced
material transition on `preThingCollectionPrePlace` equals the right-action of the induced
virtual transition followed by `aPrePlaceFunctor`. -/
@[expose] def IsMovementAt
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV)
    (aPrePlaceFunctor : R.PrePlaceFunctor) (τ : R.UniverseTransition) : Prop :=
  leftAct ProfunctorMV (R.preThingCollectionFunctor.mapTransition τ) R.preThingCollectionPrePlace =
    rightAct ProfunctorMV
      (rightAct ProfunctorMV R.preThingCollectionPrePlace (R.prePlaceFunctor.mapTransition τ))
      (aPrePlaceFunctor.mapTransition τ)

/-- Immobility at `τ`: the constant identity functor `constId` is a movement at `τ`. -/
@[expose] def IsImmobileAt
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV)
    (τ : R.UniverseTransition) : Prop :=
  R.IsMovementAt (ObjectConstrainedFunctor.constId CategoryD R.U CategoryV R.PrePlace) τ

/-- Global movement across all universe transitions. -/
@[expose] def IsMovement
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV)
    (aPrePlaceFunctor : R.PrePlaceFunctor) : Prop :=
  ∀ τ : R.UniverseTransition, R.IsMovementAt aPrePlaceFunctor τ

/-- Global immobility across all universe transitions. -/
@[expose] def IsImmobile
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV) : Prop :=
  ∀ τ : R.UniverseTransition, R.IsImmobileAt τ

/-- Simplified immobility criterion: `IsImmobileAt R τ` reduces to direct balance between the
material left action and virtual right action. -/
theorem isImmobileAt_iff
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV)
    (τ : R.UniverseTransition) :
    R.IsImmobileAt τ ↔
      leftAct ProfunctorMV (R.preThingCollectionFunctor.mapTransition τ)
        R.preThingCollectionPrePlace =
      rightAct ProfunctorMV R.preThingCollectionPrePlace
        (R.prePlaceFunctor.mapTransition τ) := by
  simp only [IsImmobileAt, IsMovementAt, ObjectConstrainedFunctor.constId,
    ObjectConstrainedFunctor.mapTransition_of_rfl, Functor.const_obj_map, rightAct_id]

/-- Zero-transition absorption ("no thing evolves from nothing"): for every universe transition
`τ`, evolving after `zeroTransition` stays at `zeroTransition`. -/
@[expose] def ThereIsNoEscapeFromZeroTransition
    (R : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV)
    (zeroTransition : R.PreThingCollection ⟶ R.PreThingCollection) : Prop :=
  ∀ τ : R.UniverseTransition,
    zeroTransition ≫ R.preThingCollectionFunctor.mapTransition τ = zeroTransition

end Reality

/-! ### Ordered Reality and Derived Transition Partial Order -/

/-- An `OrderedReality` equips a `Reality` with a probe object `A : CategoryD`, a `PartialOrder`
on generalized elements `A ⟶ R.U`, and a separation principle ensuring elements separate
universe transitions. -/
structure OrderedReality
    (CategoryD : Type uD) [Category.{vD} CategoryD]
    (CategoryV : Type uV) [Category.{vV} CategoryV]
    (CategoryM : Type uM) [Category.{vM} CategoryM]
    (CollectionFunctorM : CategoryM ⥤ CategoryM)
    (ProfunctorMV : Profunctor.{w} CategoryV CategoryM) where
  /-- Underlying `Reality`. -/
  reality : Reality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV
  /-- Probe object for generalized elements. -/
  A : CategoryD
  /-- Partial order on generalized elements `A ⟶ reality.U`. -/
  elementOrder : PartialOrder (A ⟶ reality.U)
  /-- Extensionality: generalized elements separate universe endomorphisms. -/
  elementsSeparateTransitions :
    ∀ {t₁ t₂ : reality.UniverseTransition},
      (∀ e : A ⟶ reality.U, e ≫ t₁ = e ≫ t₂) → t₁ = t₂

namespace OrderedReality

/-- Pointwise `PartialOrder` on universe transitions `O.reality.UniverseTransition` derived from
`O.elementOrder` and `O.elementsSeparateTransitions`. -/
@[expose, instance_reducible] def derivedTransitionPartialOrder
    {CategoryD : Type uD} [Category.{vD} CategoryD]
    {CategoryV : Type uV} [Category.{vV} CategoryV]
    {CategoryM : Type uM} [Category.{vM} CategoryM]
    {CollectionFunctorM : CategoryM ⥤ CategoryM}
    {ProfunctorMV : Profunctor.{w} CategoryV CategoryM}
    (O : OrderedReality CategoryD CategoryV CategoryM CollectionFunctorM ProfunctorMV) :
    PartialOrder O.reality.UniverseTransition :=
  letI := O.elementOrder
  { le := fun t₁ t₂ => ∀ e : O.A ⟶ O.reality.U, e ≫ t₁ ≤ e ≫ t₂
    le_refl := fun _ _ => le_refl _
    le_trans := fun _ _ _ h₁₂ h₂₃ e => le_trans (h₁₂ e) (h₂₃ e)
    le_antisymm := fun _ _ h₁₂ h₂₁ =>
      O.elementsSeparateTransitions fun e => le_antisymm (h₁₂ e) (h₂₁ e) }

end OrderedReality

end

end Papers.time_hybrids_paper
