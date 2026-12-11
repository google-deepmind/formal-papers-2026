/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Category.KleisliCat
public import Mathlib.Algebra.Group.Defs

public import PaperLib.CategoryTheory.Monad.Idempotent.Basic

/-!
# Core Definitions for CoEndoYoneda and Pointfree Computational Purity

Defines **Basic Functional Categories**, **Functional Categories**, the CoYoneda endofunctor
`CYEF`, the global-like endofunctor `G`, the global-element generator `g`, the CoEndoYoneda
witness maps (`τz_to_fz`, `fz_to_τz_hom`), the purity predicates (`Idempotent`, `IsPure`), the
Kleisli functional functor `KFF`, the `PaperLib` categorical monad bridge `catMonad`, and the
concrete effect monads used in the classification theorems.
-/

namespace Papers.co_endo_yoneda_paper

open CategoryTheory
open Opposite
open Functor

universe u

public section

/-!
## 1. Basic Functional Category and Functional Category
-/

/-- The CoYoneda embedding `CYF Z : C ⥤ Type u` mapping `Y` to `Z ⟶ Y` and `y2x` to `(· ≫ y2x)`. -/
abbrev CYF {C : Type (u + 1)} [LargeCategory.{u} C] (Z : C) : C ⥤ Type u where
  obj Y := Z ⟶ Y
  map y2x := TypeCat.ofHom (fun z2y => z2y ≫ y2x)
  map_id _ := by
    ext z2y
    exact Category.comp_id z2y
  map_comp y2x x2w := by
    ext z2y
    exact (Category.assoc z2y y2x x2w).symm

/-- The CoYoneda endofunctor `CYEF FF Z = CYF Z ⋙ FF : C ⥤ C`. -/
abbrev CYEF {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C) (Z : C) :
    C ⥤ C :=
  CYF Z ⋙ FF

/-- Terminal type `T` in `Type u`. -/
abbrev T : Type u := PUnit.{u + 1}

/-- The unique element `tt*` of `T`. -/
abbrev ttStar : T := PUnit.unit

/-- The global-like endofunctor `G FF = CYEF FF (FF.obj T) : C ⥤ C`. -/
abbrev G {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C) : C ⥤ C :=
  CYEF FF (FF.obj T)

/-- Action of the functional functor `FF : Type u ⥤ C` on a function `f : Z → Y`. -/
@[expose] def ffHom {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)
    {Z Y : Type u} (f : Z → Y) : FF.obj Z ⟶ FF.obj Y :=
  FF.map (TypeCat.ofHom f)

/-- Global-element generator `g : Z → (FF.obj T ⟶ FF.obj Z)` lifting constant functions via `FF`. -/
@[expose] def g {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)
    {Z : Type u} (z : Z) : FF.obj T ⟶ FF.obj Z :=
  ffHom FF (fun (_ : T) => z)

/-- A `BasicFunctionalCategory C FF` packages a unit-like natural transformation
`η : 𝟭 C ⟶ G FF` together with the parametric equational law `η_eq`. -/
class BasicFunctionalCategory (C : Type (u + 1)) [LargeCategory.{u} C] (FF : Type u ⥤ C) where
  /-- Monad unit-like natural transformation `η : 𝟭 C ⟶ G FF`. -/
  η : 𝟭 C ⟶ G FF
  /-- Parametric equational law `η.app (FF.obj Z) = ffHom FF (g FF)`. -/
  η_eq : ∀ (Z : Type u), η.app (FF.obj Z) = ffHom FF (g FF)

/-- A `FunctionalCategory C FF` extends `BasicFunctionalCategory C FF` with a multiplication-like
natural transformation `μ : G FF ⋙ G FF ⟶ G FF` satisfying the left identity law `id_left`. -/
class FunctionalCategory (C : Type (u + 1)) [LargeCategory.{u} C] (FF : Type u ⥤ C)
    extends BasicFunctionalCategory C FF where
  /-- Monad multiplication-like natural transformation `μ : G FF ⋙ G FF ⟶ G FF`. -/
  μ : (G FF ⋙ G FF) ⟶ G FF
  /-- Monadic left identity law `η.app ((G FF).obj Z) ≫ μ.app Z = 𝟙 ((G FF).obj Z)`. -/
  id_left : ∀ (Z : C), η.app ((G FF).obj Z) ≫ μ.app Z = 𝟙 ((G FF).obj Z)

/-!
## 2. CoEndoYoneda Isomorphism Setup
-/

/-- Diagrammatic composition `EF ⋙ G FF` (written `G ∘ EF` in standard mathematical order). -/
abbrev compGEF {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C) (EF : C ⥤ C) :
    C ⥤ C :=
  EF ⋙ G FF

/-- Diagrammatic composition `G FF ⋙ CYF (FF.obj T)`. -/
abbrev compCYFG {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C) : C ⥤ Type u :=
  G FF ⋙ CYF (FF.obj T)

/-- Diagrammatic composition `EF ⋙ compCYFG FF`, whose value at `Z` is `FF.obj T ⟶ G(EF(Z))`. -/
abbrev compCYFGEF {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)
    (EF : C ⥤ C) : C ⥤ Type u :=
  EF ⋙ compCYFG FF

/-- Universal global-element morphism `ι_Z = g (𝟙 Z) : FF.obj T ⟶ (CYEF FF Z).obj Z`. -/
@[expose] def fft2cyefz {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C) (Z : C) :
    FF.obj T ⟶ (CYEF FF Z).obj Z :=
  g FF (𝟙 Z)

/-- Forward extraction map `τz ↦ ι_Z ≫ τz.app Z` of the CoEndoYoneda isomorphism. -/
@[expose] def τzToFz {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)
    {EF : C ⥤ C} {Z : C} (τz : CYEF FF Z ⟶ compGEF FF EF) : (compCYFGEF FF EF).obj Z :=
  fft2cyefz FF Z ≫ τz.app Z

/-- Auxiliary function `z2y ↦ fz ≫ (compGEF FF EF).map z2y` used in the backward map. -/
@[expose] def fzToGlobal {C : Type (u + 1)} [LargeCategory.{u} C]
    (FF : Type u ⥤ C) {EF : C ⥤ C} {Z : C} (fz : (compCYFGEF FF EF).obj Z) (Y : C) (z2y : Z ⟶ Y) :
    FF.obj T ⟶ (compGEF FF EF).obj Y :=
  fz ≫ (compGEF FF EF).map z2y

/-- Component morphism `(fz ↦ τz)_Y : (CYEF FF Z).obj Y ⟶ (compGEF FF EF).obj Y`. -/
@[expose] def fzToτzHom {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)
    [FunctionalCategory C FF] {EF : C ⥤ C} {Z : C}
    (fz : (compCYFGEF FF EF).obj Z) (Y : C) :
    (CYEF FF Z).obj Y ⟶ (compGEF FF EF).obj Y :=
  ffHom FF (fzToGlobal FF fz Y) ≫ FunctionalCategory.μ.app (EF.obj Y)

/-- The image of `𝟙 (G FF)` under the forward map `τzToFz` at `EF = 𝟭 C` and `Z = FF.obj T`. -/
@[expose] def ηFFT {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C) :
    FF.obj T ⟶ (G FF).obj (FF.obj T) :=
  τzToFz FF (EF := 𝟭 C) (Z := FF.obj T) (𝟙 (G FF))

/-!
## 3. Purity, Kleisli Categories, and the `PaperLib` Categorical Monad Bridge
-/

/-- An `Idempotent` monad on `Type u` satisfies `(pure <$> mz) = pure mz` for all `mz : M Z`. -/
class Idempotent (M : Type u → Type u) [Monad M] : Prop where
  /-- Functoriality of `pure` coincides with wrapping in `pure`. -/
  idempotent : ∀ {Z : Type u} (mz : M Z), (pure <$> mz) = (pure mz : M (M Z))

/-- `IsPure M` (enforcing purity) states that `(mz >>= (pure ∘ pure)) = pure mz`. -/
class IsPure (M : Type u → Type u) [Monad M] : Prop where
  /-- Bind-form purity law `(mz >>= (pure ∘ pure)) = pure mz`. -/
  enforcingPurity : ∀ {Z : Type u} (mz : M Z),
    (mz >>= ((pure : M Z → M (M Z)) ∘ (pure : Z → M Z))) = (pure mz : M (M Z))

/-- Canonical identity-on-objects functional functor `KFF M : Type u ⥤ KleisliCat M`. -/
@[expose] def KFF (M : Type u → Type u) [Monad M] [LawfulMonad M] : Type u ⥤ KleisliCat M where
  obj Z := Z
  map f := fun z => pure (f z)
  map_id _ := by
    ext
    dsimp [CategoryStruct.id, KleisliCat.id_def]
    rfl
  map_comp _ _ := by
    ext
    dsimp [CategoryStruct.comp, KleisliCat.comp_def, Bind.kleisliRight]
    rw [pure_bind]
    rfl

/-- `KleisliBasicFunctionalCategory M` is `BasicFunctionalCategory (KleisliCat M) (KFF M)`. -/
abbrev KleisliBasicFunctionalCategory (M : Type u → Type u) [Monad M] [LawfulMonad M] :=
  BasicFunctionalCategory (KleisliCat M) (KFF M)

/-- `MonadicTerminalTypeSubSingleton M` states that every `mt : M T` equals `pure ttStar`. -/
class MonadicTerminalTypeSubSingleton (M : Type u → Type u) [Monad M] : Prop where
  /-- Every terminal computation equals `pure ttStar`. -/
  monadic_terminal_type_sub_singleton : ∀ (mt : M T), mt = pure ttStar

/-- Underlying endofunctor of a Lean `LawfulMonad M` on `Type u`. -/
@[expose] def catMonadFunctor (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    Type u ⥤ Type u where
  obj Z := M Z
  map f := TypeCat.ofHom (fun mz => f <$> mz)
  map_id _ := by
    ext mz
    exact id_map mz
  map_comp f h := by
    ext mz
    exact comp_map f h mz

/-- The categorical `CategoryTheory.Monad (Type u)` associated to a Lean `LawfulMonad M`,
providing a direct bridge to `PaperLib.CategoryTheory.Monad.Idempotent.Basic`. -/
@[expose] def catMonad (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    CategoryTheory.Monad (Type u) where
  toFunctor := catMonadFunctor M
  η := {
    app := fun Z => TypeCat.ofHom (pure : Z → M Z)
    naturality := fun _ _ f => by
      ext z
      exact (map_pure f z).symm
  }
  μ := {
    app := fun Z => TypeCat.ofHom (fun (mmz : M (M Z)) => (Bind.bind (m := M) mmz id : M Z))
    naturality := fun X Y f => by
      ext (mmz : M (M X))
      simp only [catMonadFunctor, Functor.comp_map, TypeCat.Fun.toFun_apply,
        types_comp_apply, TypeCat.ofHom_apply]
      rw [← bind_pure_comp, bind_assoc, ← bind_pure_comp, bind_assoc]
      congr 1
      funext mz
      rw [pure_bind, id_eq]
      simp only [TypeCat.ofHom_apply, ← bind_pure_comp, id_eq]
  }
  assoc Z := by
    ext (mmmz : M (M (M Z)))
    simp only [catMonadFunctor, TypeCat.Fun.toFun_apply,
      types_comp_apply, TypeCat.ofHom_apply]
    rw [← bind_pure_comp, bind_assoc, bind_assoc]
    congr 1
    funext mmz
    rw [pure_bind, id_eq]
    simp only [TypeCat.ofHom_apply, id_eq]
  left_unit Z := by
    ext (mz : M Z)
    simp only [catMonadFunctor, TypeCat.Fun.toFun_apply, types_comp_apply,
      types_id_apply, TypeCat.ofHom_apply]
    rw [pure_bind, id_eq]
  right_unit Z := by
    dsimp only [catMonadFunctor]
    ext (mz : M Z)
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply,
      types_id_apply, TypeCat.ofHom_apply]
    rw [← bind_pure_comp, bind_assoc]
    have h : (fun z : Z => (pure (pure z : M Z) : M (M Z)) >>= id) = (pure : Z → M Z) := by
      funext z
      rw [pure_bind, id_eq]
    simp only [TypeCat.ofHom_apply]
    rw [h, bind_pure]

/-!
## 4. Concrete Effect Monads for the Purity Examples
-/

/-- The `ListM` (nondeterminism) monad wrapper around `List`, avoiding an orphan global instance. -/
@[expose] def ListM (Z : Type u) : Type u := List Z

/-- Monad instance for `ListM` (`pure z = [z]`, `zs >>= f = zs.flatMap f`). -/
instance instMonadListM : Monad ListM where
  pure z := [z]
  bind zs z_to_my := List.flatMap z_to_my zs

/-- The `Read R` (Reader) monad `R → Z`. -/
@[expose] def Read (R Z : Type u) : Type u := R → Z

/-- Monad instance for `Read R`. -/
instance instMonadRead (R : Type u) : Monad (Read R) where
  pure z := fun _ => z
  bind m z_to_ry := fun r => z_to_ry (m r) r

/-- `LawfulMonad` instance for `Read R` (used in the strict separation theorem). -/
instance instLawfulMonadRead (R : Type u) : LawfulMonad (Read R) :=
  LawfulMonad.mk' (Read R)
    (id_map := fun _ => rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun _ _ _ => rfl)

/-- The `Write W` (Writer) monad `Z × W` over a monoid `W`. -/
@[expose] def Write (W Z : Type u) : Type u := Z × W

/-- Monad instance for `Write W`. -/
instance instMonadWrite (W : Type u) [Monoid W] : Monad (Write W) where
  pure z := (z, 1)
  bind mz z_to_wy :=
    let (z, w₁) := mz
    let (y, w₂) := z_to_wy z
    (y, w₁ * w₂)

/-- The `State S` monad `S → Z × S`. -/
@[expose] def State (S Z : Type u) : Type u := S → Z × S

/-- Monad instance for `State S`. -/
instance instMonadState (S : Type u) : Monad (State S) where
  pure z := fun s => (z, s)
  bind mz z_to_sy := fun s =>
    let (z, s') := mz s
    z_to_sy z s'

/-- The `Cont R` (Continuation) monad `(Z → R) → R`. -/
@[expose] def Cont (R Z : Type u) : Type u := (Z → R) → R

/-- Monad instance for `Cont R`. -/
instance instMonadCont (R : Type u) : Monad (Cont R) where
  pure z := fun k => k z
  bind mz z_to_my := fun k => mz (fun z => z_to_my z k)

/-- The `ErrorState E S` monad `S → (E × S) ⊕ (Z × S)` simulating `IO` with exceptions. -/
@[expose] def ErrorState (E S Z : Type u) : Type u := S → (E × S) ⊕ (Z × S)

/-- Monad instance for `ErrorState E S`. -/
instance instMonadErrorState (E S : Type u) : Monad (ErrorState E S) where
  pure z := fun s => Sum.inr (z, s)
  bind mz z_to_my := fun s =>
    match mz s with
    | Sum.inl err => Sum.inl err
    | Sum.inr (z, s') => z_to_my z s'

end

end Papers.co_endo_yoneda_paper
