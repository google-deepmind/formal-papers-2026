/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Papers.co_endo_yoneda_paper.Defs

/-!
# The CoEndoYoneda Isomorphism Theorem and Canonical `SET` Instance

Establishes:
1. Basic Functional Category lemmas (`lemma_g`, `lemma_T`, and Proposition 2.5 `η_eq_T`).
2. The **CoEndoYoneda Isomorphism Theorem** (Theorem 3.4):
   `coEndoYonedaIso : (CYEF FF Z ⟶ compGEF FF EF) ≃ (compCYFGEF FF EF).obj Z`.
3. The universal origin of `η` at `FF.obj T` (Proposition 3.5 `ηFFT_is_η_at_FFT`).
4. The canonical concrete instance `(Type u, 𝟭 (Type u))` as a `FunctionalCategory`
   (Proposition 3.6 `set_is_functional_category`).

*Remark (Duality):* By duality, a contravariant *EndoYoneda* formulation (based on `Hom(-, Z)`
rather than `Hom(Z, -)`) could equally well be pursued and leads to analogous results.
-/

namespace Papers.co_endo_yoneda_paper

open CategoryTheory
open Opposite
open Functor

universe u

public section

/-!
## 1. Basic Functional Category Lemmas
-/

section BasicFunctionalCategoryLemmas

variable {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)

/-- Definitional unfolding of `ffHom`. -/
theorem ffHom_eq {Z Y : Type u} (f : Z → Y) :
    ffHom FF f = FF.map (TypeCat.ofHom f) :=
  rfl

/-- `ffHom` preserves the identity function. -/
@[simp]
theorem ffHom_id (Z : Type u) :
    ffHom FF (fun z : Z => z) = 𝟙 (FF.obj Z) :=
  FF.map_id Z

/-- `ffHom` preserves composition of functions. -/
@[simp]
theorem ffHom_comp {Z Y X : Type u} (f : Z → Y) (h : Y → X) :
    ffHom FF f ≫ ffHom FF h = ffHom FF (fun z => h (f z)) := by
  dsimp only [ffHom]
  rw [← FF.map_comp]
  rfl

/-- Action of `CYEF FF Z` on morphisms expressed via `ffHom`. -/
theorem CYEF_map_eq {Z Y X : C} (y2x : Y ⟶ X) :
    (CYEF FF Z).map y2x = ffHom FF (fun (z2y : Z ⟶ Y) => z2y ≫ y2x) :=
  rfl

/-- Action of `G FF` on morphisms expressed via `ffHom`. -/
theorem G_map_eq {Y X : C} (y2x : Y ⟶ X) :
    (G FF).map y2x = ffHom FF (fun (fft2y : FF.obj T ⟶ Y) => fft2y ≫ y2x) :=
  rfl

/-- **Lemma 2.3:** For every `t : T`, `g FF t = 𝟙 (FF.obj T)`. -/
@[simp]
theorem lemma_g (t : T) : g FF t = 𝟙 (FF.obj T) := by
  have h_fun : (fun (_ : T) => t) = (fun z : T => z) := by
    funext z
    cases t
    cases z
    rfl
  dsimp only [g]
  rw [h_fun]
  exact ffHom_id FF T

/-- Specialization of `lemma_g` at `ttStar`. -/
theorem lemma_T : g FF ttStar = 𝟙 (FF.obj T) :=
  lemma_g FF ttStar

/-- **Proposition 2.5 (Terminal unit law):** `η.app (FF.obj T) = g FF (g FF ttStar)`. -/
theorem η_eq_T [BasicFunctionalCategory C FF] :
    (BasicFunctionalCategory.η (C := C) (FF := FF)).app (FF.obj T) =
      g FF (g FF ttStar) := by
  have h1 := BasicFunctionalCategory.η_eq (C := C) (FF := FF) T
  have h_g_T : (g FF (Z := T)) = (fun (_ : T) => g FF ttStar) := by
    funext t
    cases t
    rfl
  rw [h1, h_g_T]
  rfl

end BasicFunctionalCategoryLemmas

/-!
## 2. CoEndoYoneda Isomorphism Theorem (Theorem 3.4)
-/

section CoEndoYonedaIsoSection

variable {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)

/-- Helper associativity lemma for `compGEF FF EF`. -/
theorem fz_to_τz_commute_lemma {EF : C ⥤ C} {Z Y X : C}
    (fz : (compCYFGEF FF EF).obj Z) (y2x : Y ⟶ X) (z2y : Z ⟶ Y) :
    fz ≫ (compGEF FF EF).map (z2y ≫ y2x) =
      (fz ≫ (compGEF FF EF).map z2y) ≫ (compGEF FF EF).map y2x := by
  rw [(compGEF FF EF).map_comp, Category.assoc]

/-- Helper identity lemma for `compGEF FF EF`. -/
theorem to_from_proof_lemma {EF : C ⥤ C} {Z : C} (fz : (compCYFGEF FF EF).obj Z) :
    fz ≫ (compGEF FF EF).map (𝟙 Z) = fz ≫ 𝟙 ((compGEF FF EF).obj Z) := by
  rw [(compGEF FF EF).map_id]

variable [FunctionalCategory C FF]

/-- **Theorem 3.4(i):** Naturality of the reconstructed family `fzToτzHom`. -/
theorem fz_to_τz_commute {EF : C ⥤ C} {Z Y X : C}
    (fz : (compCYFGEF FF EF).obj Z) (y2x : Y ⟶ X) :
    (CYEF FF Z).map y2x ≫ fzToτzHom FF fz X =
      fzToτzHom FF fz Y ≫ (compGEF FF EF).map y2x := by
  dsimp only [fzToτzHom]
  rw [← Category.assoc]
  rw [CYEF_map_eq FF y2x]
  rw [ffHom_comp FF (fun z2y : Z ⟶ Y => z2y ≫ y2x) (fzToGlobal FF fz X)]
  have h_comm :
      (fun z2y : Z ⟶ Y => fzToGlobal FF fz X (z2y ≫ y2x)) =
        (fun z2y : Z ⟶ Y =>
          (fzToGlobal FF fz Y z2y) ≫ (compGEF FF EF).map y2x) := by
    funext z2y
    exact fz_to_τz_commute_lemma FF fz y2x z2y
  rw [h_comm]
  rw [← ffHom_comp FF (fzToGlobal FF fz Y)
        (fun fft2gefy => fft2gefy ≫ (compGEF FF EF).map y2x)]
  rw [Category.assoc]
  have h_mu_nat := (FunctionalCategory.μ (C := C) (FF := FF)).naturality (EF.map y2x)
  rw [← G_map_eq FF ((compGEF FF EF).map y2x)]
  dsimp only [compGEF, G, CYEF, Functor.comp_map] at h_mu_nat ⊢
  rw [h_mu_nat, ← Category.assoc]

/-- Backward reconstruction map
`fzToτz : (compCYFGEF FF EF).obj Z → (CYEF FF Z ⟶ compGEF FF EF)`. -/
@[expose, simps]
def fzToτz {EF : C ⥤ C} {Z : C} (fz : (compCYFGEF FF EF).obj Z) :
    CYEF FF Z ⟶ compGEF FF EF where
  app Y := fzToτzHom FF fz Y
  naturality _ _ y2x := fz_to_τz_commute FF fz y2x

/-- **Theorem 3.4(ii) (Section):** `τzToFz (fzToτz fz) = fz`. -/
theorem to_from_proof {EF : C ⥤ C} {Z : C} (fz : (compCYFGEF FF EF).obj Z) :
    τzToFz FF (fzToτz FF fz) = fz := by
  dsimp only [τzToFz, fzToτz, fzToτzHom, fft2cyefz, g]
  rw [← Category.assoc]
  rw [ffHom_comp FF (fun _ : T => 𝟙 Z) (fzToGlobal FF fz Z)]
  have h1 :
      (fun _ : T => fzToGlobal FF fz Z (𝟙 Z)) =
        (fun t : T => g FF t ≫ fz) := by
    funext t
    dsimp only [fzToGlobal]
    have hcomp : fz ≫ (compGEF FF EF).map (𝟙 Z) = fz := by
      rw [to_from_proof_lemma FF fz]
      exact Category.comp_id (f := fz)
    rw [hcomp, lemma_g FF t]
    exact (Category.id_comp (f := fz)).symm
  rw [h1]
  rw [← ffHom_comp FF (g FF (Z := T)) (fun fft2fft : FF.obj T ⟶ FF.obj T => fft2fft ≫ fz)]
  have h_eta_T := BasicFunctionalCategory.η_eq (C := C) (FF := FF) T
  rw [← h_eta_T]
  have h_G_fz :
      ffHom FF (fun fft2fft : FF.obj T ⟶ FF.obj T => fft2fft ≫ fz) =
        (G FF).map fz := rfl
  rw [h_G_fz]
  have h_nat_eta := (BasicFunctionalCategory.η (C := C) (FF := FF)).naturality fz
  dsimp only [Functor.id_map] at h_nat_eta
  rw [← h_nat_eta, Category.assoc]
  rw [FunctionalCategory.id_left (C := C) (FF := FF) (EF.obj Z)]
  exact Category.comp_id fz

/-- Component form of `to_from_proof`. -/
theorem to_from_proof_hom {EF : C ⥤ C} {Z : C} (fz : (compCYFGEF FF EF).obj Z) :
    fft2cyefz FF Z ≫ fzToτzHom FF fz Z = fz :=
  to_from_proof FF fz

/-- **Theorem 3.4(iii) (Componentwise retraction):** `fzToτzHom (τzToFz τz) Y = τz.app Y`. -/
theorem from_to_proof' {EF : C ⥤ C} {Z : C}
    (τz : CYEF FF Z ⟶ compGEF FF EF) (Y : C) :
    fzToτzHom FF (τzToFz FF τz) Y = τz.app Y := by
  dsimp only [fzToτzHom, τzToFz]
  have h_inner :
      fzToGlobal FF (fft2cyefz FF Z ≫ τz.app Z) Y =
        (fun z2y : Z ⟶ Y => g FF z2y ≫ τz.app Y) := by
    funext z2y
    dsimp only [fzToGlobal]
    rw [Category.assoc, ← τz.naturality z2y, ← Category.assoc]
    congr 1
    dsimp only [fft2cyefz, g]
    rw [CYEF_map_eq FF z2y]
    rw [ffHom_comp FF (fun _ : T => 𝟙 Z) (fun z2z : Z ⟶ Z => z2z ≫ z2y)]
    congr 1
    funext _
    exact Category.id_comp z2y
  rw [h_inner]
  rw [← ffHom_comp FF (g FF (Z := (Z ⟶ Y)))
        (fun fft2cyefy : FF.obj T ⟶ (CYEF FF Z).obj Y => fft2cyefy ≫ τz.app Y)]
  have h_eta := BasicFunctionalCategory.η_eq (C := C) (FF := FF) (Z ⟶ Y)
  rw [← h_eta]
  have h_G_map :
      ffHom FF (fun fft2cyefy : FF.obj T ⟶ (CYEF FF Z).obj Y => fft2cyefy ≫ τz.app Y) =
        (G FF).map (τz.app Y) := rfl
  rw [h_G_map]
  have h_nat := (BasicFunctionalCategory.η (C := C) (FF := FF)).naturality (τz.app Y)
  dsimp only [Functor.id_map] at h_nat
  dsimp only [CYEF, compGEF, Functor.comp_obj] at h_nat ⊢
  rw [← h_nat, Category.assoc]
  have h_id_l := FunctionalCategory.id_left (C := C) (FF := FF) (EF.obj Y)
  dsimp only [G, CYEF, Functor.comp_obj] at h_id_l
  rw [h_id_l]
  exact Category.comp_id (τz.app Y)

/-- **Theorem 3.4(iii) (Retraction):** `fzToτz (τzToFz τz) = τz`. -/
theorem from_to_proof {EF : C ⥤ C} {Z : C} (τz : CYEF FF Z ⟶ compGEF FF EF) :
    fzToτz FF (τzToFz FF τz) = τz := by
  ext Y
  exact from_to_proof' FF τz Y

/-- **Theorem 3.4 (CoEndoYoneda Isomorphism Theorem):**
`(CYEF FF Z ⟶ compGEF FF EF) ≃ (compCYFGEF FF EF).obj Z`. -/
@[expose] def coEndoYonedaIso (EF : C ⥤ C) (Z : C) :
    (CYEF FF Z ⟶ compGEF FF EF) ≃ (compCYFGEF FF EF).obj Z where
  toFun := τzToFz FF
  invFun := fzToτz FF
  left_inv := from_to_proof FF
  right_inv := to_from_proof FF

end CoEndoYonedaIsoSection

/-!
## 3. Universal Origin of `η` at `FF.obj T` (Proposition 3.5)
-/

section UniversalOriginOfEta

variable {C : Type (u + 1)} [LargeCategory.{u} C] (FF : Type u ⥤ C)

/-- **Proposition 3.5:** Evaluating the forward CoEndoYoneda map on `𝟙 (G FF)` at `EF = 𝟭 C`
and `Z = FF.obj T` recovers `η.app (FF.obj T)`. -/
theorem ηFFT_is_η_at_FFT [BasicFunctionalCategory C FF] :
    ηFFT FF = (BasicFunctionalCategory.η (C := C) (FF := FF)).app (FF.obj T) := by
  calc
    ηFFT FF = fft2cyefz FF (FF.obj T) ≫ 𝟙 ((G FF).obj (FF.obj T)) := rfl
    _ = g FF (𝟙 (FF.obj T)) := Category.comp_id _
    _ = g FF (g FF ttStar) := congrArg (g FF) (lemma_T FF).symm
    _ = (BasicFunctionalCategory.η (C := C) (FF := FF)).app (FF.obj T) := (η_eq_T FF).symm

end UniversalOriginOfEta

/-!
## 4. Canonical Concrete Instance: `SET` (`Type u`) as a Functional Category (Proposition 3.6)
-/

section SetFunctionalCategory

/-- Canonical `BasicFunctionalCategory` structure on `(Type u, 𝟭 (Type u))`. -/
instance setBasicFunctionalCategory : BasicFunctionalCategory (Type u) (𝟭 (Type u)) where
  η := {
    app := fun Z => TypeCat.ofHom (fun (z : Z) => TypeCat.ofHom (fun (_ : T) => z))
    naturality := fun _ _ _ => rfl
  }
  η_eq := fun _ => rfl

/-- Canonical `FunctionalCategory` structure on `(Type u, 𝟭 (Type u))`. -/
instance setFunctionalCategory : FunctionalCategory (Type u) (𝟭 (Type u)) where
  toBasicFunctionalCategory := setBasicFunctionalCategory
  μ := {
    app := fun Z => TypeCat.ofHom (fun (h : T ⟶ (T ⟶ Z)) => TypeCat.ofHom (fun (t : T) => h t t))
    naturality := fun _ _ _ => rfl
  }
  id_left := fun _ => rfl

/-- **Proposition 3.6:** `Type u` with the identity functor is a `FunctionalCategory`
(providing a non-vacuity witness for `BasicFunctionalCategory` and `FunctionalCategory`). -/
theorem set_is_functional_category :
    Nonempty (FunctionalCategory (Type u) (𝟭 (Type u))) :=
  ⟨setFunctionalCategory⟩

/-- Specialization of `coEndoYonedaIso` to `(Type u, 𝟭 (Type u))`. -/
@[expose] def setCoEndoYonedaIso (EF : Type u ⥤ Type u) (Z : Type u) :
    (CYEF (𝟭 (Type u)) Z ⟶ compGEF (𝟭 (Type u)) EF) ≃ (compCYFGEF (𝟭 (Type u)) EF).obj Z :=
  coEndoYonedaIso (𝟭 (Type u)) EF Z

end SetFunctionalCategory

end

end Papers.co_endo_yoneda_paper
