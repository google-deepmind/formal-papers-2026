/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Papers.co_endo_yoneda_paper.CoEndoYoneda

/-!
# Kleisli Purity Equivalence, `PaperLib` Idempotent-Monad Bridge, and Terminal Subsingleton

Establishes:
1. **Lemma 4.2** (`idempotent_iff_isPure`): `Idempotent M ↔ IsPure M`.
2. **`PaperLib` bridge** (`idempotent_iff_catMonad_isIdempotent`):
   `Idempotent M ↔ (catMonad M).IsIdempotent`, connecting to `CategoryTheory.Monad.IsIdempotent`
   from `PaperLib.CategoryTheory.Monad.Idempotent.Basic`.
3. **Theorem 4.3** (`kleisliBasicFunctionalCategory_iff_idempotent` and
   `kleisliBasicFunctionalCategory_iff_catMonad_isIdempotent`):
   `Nonempty (KleisliBasicFunctionalCategory M) ↔ Idempotent M` (and `↔ (catMonad M).IsIdempotent`).
4. **Theorem 4.4** (`isPure_implies_monadicTerminalTypeSubSingleton` and
   `isPure_implies_subsingleton_M_T`): every pure monad satisfies `∀ mt : M T, mt = pure ttStar`.
-/

namespace Papers.co_endo_yoneda_paper

open CategoryTheory
open Opposite
open Functor

universe u

public section

variable (M : Type u → Type u) [Monad M] [LawfulMonad M]

/-- **Lemma 4.2:** A lawful monad `M` satisfies `Idempotent M` if and only if it satisfies
`IsPure M`. -/
theorem idempotent_iff_isPure : Idempotent M ↔ IsPure M := by
  constructor
  · intro h_idem
    refine ⟨fun {Z} mz => ?_⟩
    have h_bind :
        (mz >>= ((pure : M Z → M (M Z)) ∘ (pure : Z → M Z))) = (pure <$> mz : M (M Z)) :=
      bind_pure_comp pure mz
    rw [h_bind]
    exact h_idem.idempotent mz
  · intro h_pure
    refine ⟨fun {Z} mz => ?_⟩
    have h_bind :
        (mz >>= ((pure : M Z → M (M Z)) ∘ (pure : Z → M Z))) = (pure <$> mz : M (M Z)) :=
      bind_pure_comp pure mz
    rw [← h_bind]
    exact h_pure.enforcingPurity mz

/-- **`PaperLib` bridge:** A lawful monad `M` on `Type u` satisfies `Idempotent M` if and only if
its associated categorical monad `catMonad M : CategoryTheory.Monad (Type u)` satisfies
`PaperLib`'s `CategoryTheory.Monad.IsIdempotent`. -/
theorem idempotent_iff_catMonad_isIdempotent :
    Idempotent M ↔ (catMonad M).IsIdempotent := by
  constructor
  · intro h_idem
    refine CategoryTheory.Monad.IsIdempotent.of_η_app_eq_map_η (fun Z => ?_)
    ext mz
    exact (h_idem.idempotent mz).symm
  · intro h_cat
    refine ⟨fun {Z} mz => ?_⟩
    have h := CategoryTheory.Monad.η_app_obj_eq_map_η (catMonad M) Z
    exact (congrArg (fun f => f mz) h).symm

/-- Forward direction of Theorem 4.3: every `KleisliBasicFunctionalCategory M` implies
`Idempotent M`, using only `η_eq_T` (Proposition 2.5) and naturality of `η`. -/
theorem kleisliBasicFunctionalCategory_to_idempotent
    (kfc : KleisliBasicFunctionalCategory M) : Idempotent M := by
  let ηK : ∀ (W : Type u), W → M (T → M W) :=
    fun W => (BasicFunctionalCategory.η (C := KleisliCat M) (FF := KFF M)).app ((KFF M).obj W)
  refine ⟨fun {Z} mz => ?_⟩
  have eval_lemma : ∀ {W : Type u} (mw : M W),
      (mw >>= ηK W) = (pure (fun (_ : T) => mw) : M (T → M W)) := by
    intro W mw
    let t_to_mw : (KFF M).obj T ⟶ (KFF M).obj W := fun (_ : T) => mw
    have h_nat :=
      (BasicFunctionalCategory.η (C := KleisliCat M) (FF := KFF M)).naturality t_to_mw
    have h_nat_tt := congrFun h_nat ttStar
    have h_lhs_eval :
        ((𝟭 (KleisliCat M)).map t_to_mw ≫
          (BasicFunctionalCategory.η (C := KleisliCat M) (FF := KFF M)).app ((KFF M).obj W))
            ttStar = (mw >>= ηK W) := rfl
    have h_eta_T := η_eq_T (C := KleisliCat M) (FF := KFF M)
    have h_eta_T_tt :
        (ηK T ttStar : M (T → M T)) =
          (pure (fun (_ : T) => (pure ttStar : M T)) : M (T → M T)) :=
      congrFun h_eta_T ttStar
    have left_eq :
        (((BasicFunctionalCategory.η (C := KleisliCat M) (FF := KFF M)).app ((KFF M).obj T) ≫
          (G (KFF M)).map t_to_mw) ttStar) =
          (pure (fun (_ : T) => mw) : M (T → M W)) := by
      have h_comp :
          (((BasicFunctionalCategory.η (C := KleisliCat M) (FF := KFF M)).app ((KFF M).obj T) ≫
            (G (KFF M)).map t_to_mw) ttStar) =
          ((ηK T ttStar : M (T → M T)) >>= fun (h : T → M T) =>
            (pure (fun t : T => h t >>= (fun (_ : T) => mw)) : M (T → M W))) := rfl
      rw [h_comp, h_eta_T_tt, pure_bind]
      congr 1
      funext t
      exact pure_bind ttStar (fun (_ : T) => mw)
    rw [← h_lhs_eval, h_nat_tt, left_eq]
  let mgz_to_mmz : M (T → M Z) → M (M Z) :=
    fun m_t2mz => m_t2mz >>= fun t2mz => pure (t2mz ttStar)
  have idempotent_lemma : ∀ (z : Z),
      mgz_to_mmz (ηK Z z) = (pure (pure z : M Z) : M (M Z)) := by
    intro z
    calc
      mgz_to_mmz (ηK Z z)
        = mgz_to_mmz ((pure z : M Z) >>= ηK Z) := by
          rw [pure_bind]
      _ = mgz_to_mmz (pure (fun (_ : T) => (pure z : M Z))) := by
          rw [eval_lemma (pure z)]
      _ = (pure (pure z : M Z) : M (M Z)) := by
          dsimp only [mgz_to_mmz]
          rw [pure_bind]
  calc
    (pure <$> mz : M (M Z))
      = (mz >>= fun z => (pure (pure z : M Z) : M (M Z))) :=
        (bind_pure_comp pure mz).symm
    _ = (mz >>= fun z => mgz_to_mmz (ηK Z z)) := by
        congr 1
        funext z
        exact (idempotent_lemma z).symm
    _ = mgz_to_mmz (mz >>= ηK Z) := by
        dsimp only [mgz_to_mmz]
        rw [bind_assoc]
    _ = mgz_to_mmz (pure (fun (_ : T) => mz)) := by
        rw [eval_lemma mz]
    _ = (pure mz : M (M Z)) := by
        dsimp only [mgz_to_mmz]
        rw [pure_bind]

/-- Backward direction of Theorem 4.3: every `Idempotent M` induces a
`KleisliBasicFunctionalCategory M`, where `η_eq` holds definitionally by `rfl`. -/
@[expose, instance_reducible] def idempotentToKleisliBasicFunctionalCategory
    (h_idem : Idempotent M) : KleisliBasicFunctionalCategory M := by
  have mApply_lemma : ∀ {Z : Type u} (mz : M Z),
      (mz >>= fun z => (pure (fun (_ : T) => (pure z : M Z)) : M (T → M Z))) =
        (pure (fun (_ : T) => mz) : M (T → M Z)) := by
    intro Z mz
    let mz_to_mgmz : M Z → M (T → M Z) := fun m => pure (fun (_ : T) => m)
    have h_step1 :
        (fun z : Z => (pure (fun (_ : T) => (pure z : M Z)) : M (T → M Z))) =
          (fun z : Z => (pure (pure z : M Z) : M (M Z)) >>= mz_to_mgmz) := by
      funext z
      dsimp only [mz_to_mgmz]
      rw [pure_bind]
    have h_bind_map :
        ((mz >>= fun z => (pure (pure z : M Z) : M (M Z))) >>= mz_to_mgmz) =
          ((pure <$> mz : M (M Z)) >>= mz_to_mgmz) :=
      congrArg (· >>= mz_to_mgmz) (bind_pure_comp pure mz)
    calc
      (mz >>= fun z => (pure (fun (_ : T) => (pure z : M Z)) : M (T → M Z)))
        = (mz >>= fun z => ((pure (pure z : M Z) : M (M Z)) >>= mz_to_mgmz)) := by
          rw [h_step1]
      _ = ((mz >>= fun z => (pure (pure z : M Z) : M (M Z))) >>= mz_to_mgmz) := by
          rw [← bind_assoc]
      _ = ((pure <$> mz : M (M Z)) >>= mz_to_mgmz) := h_bind_map
      _ = ((pure mz : M (M Z)) >>= mz_to_mgmz) := by
          rw [h_idem.idempotent mz]
      _ = (pure (fun (_ : T) => mz) : M (T → M Z)) := by
          dsimp only [mz_to_mgmz]
          rw [pure_bind]
  have comm : ∀ {Y X : Type u} (y_to_mx : Y → M X) (y : Y),
      (y_to_mx y >>= fun x => (pure (fun (_ : T) => (pure x : M X)) : M (T → M X))) =
        ((pure (fun (_ : T) => (pure y : M Y)) : M (T → M Y)) >>=
          fun gmy => (pure (fun t : T => gmy t >>= y_to_mx) : M (T → M X))) := by
    intro Y X y_to_mx y
    have h_rhs :
        ((pure (fun (_ : T) => (pure y : M Y)) : M (T → M Y)) >>=
          fun gmy => (pure (fun t : T => gmy t >>= y_to_mx) : M (T → M X))) =
          (pure (fun (_ : T) => ((pure y : M Y) >>= y_to_mx)) : M (T → M X)) :=
      pure_bind (fun (_ : T) => (pure y : M Y))
        (fun gmy => (pure (fun t : T => gmy t >>= y_to_mx) : M (T → M X)))
    calc
      (y_to_mx y >>= fun x => (pure (fun (_ : T) => (pure x : M X)) : M (T → M X)))
        = (pure (fun (_ : T) => y_to_mx y) : M (T → M X)) := mApply_lemma (y_to_mx y)
      _ = (pure (fun (_ : T) => ((pure y : M Y) >>= y_to_mx)) : M (T → M X)) := by
          congr 1
          funext _
          exact (pure_bind y y_to_mx).symm
      _ = ((pure (fun (_ : T) => (pure y : M Y)) : M (T → M Y)) >>=
            fun gmy => (pure (fun t : T => gmy t >>= y_to_mx) : M (T → M X))) := h_rhs.symm
  exact {
    η := {
      app := fun Y => fun (y : Y) => (pure (fun (_ : T) => (pure y : M Y)) : M (T → M Y))
      naturality := fun Y X y_to_mx => by
        ext y
        exact comm y_to_mx y
    }
    η_eq := fun _ => rfl
  }

/-- **Theorem 4.3:** `(KleisliCat M, KFF M)` admits a `BasicFunctionalCategory` structure if and
only if `M` is an `Idempotent` (pure) monad. -/
theorem kleisliBasicFunctionalCategory_iff_idempotent :
    Nonempty (KleisliBasicFunctionalCategory M) ↔ Idempotent M :=
  ⟨fun ⟨kfc⟩ => kleisliBasicFunctionalCategory_to_idempotent M kfc,
   fun h_idem => ⟨idempotentToKleisliBasicFunctionalCategory M h_idem⟩⟩

/-- **Theorem 4.3 (`PaperLib` form):** `(KleisliCat M, KFF M)` admits a `BasicFunctionalCategory`
structure iff `catMonad M` is idempotent in `PaperLib.CategoryTheory.Monad.Idempotent`. -/
theorem kleisliBasicFunctionalCategory_iff_catMonad_isIdempotent :
    Nonempty (KleisliBasicFunctionalCategory M) ↔ (catMonad M).IsIdempotent :=
  (kleisliBasicFunctionalCategory_iff_idempotent M).trans (idempotent_iff_catMonad_isIdempotent M)

/-- **Theorem 4.4 (Terminal Subsingleton Theorem):** Direct equational derivation showing that
`IsPure M` implies every terminal computation `mt : M T` equals `pure ttStar`. -/
theorem isPure_implies_monadicTerminalTypeSubSingleton
    (ep : IsPure M) : MonadicTerminalTypeSubSingleton M := by
  refine ⟨fun mt => ?_⟩
  let mmt_to_mt : M (M T) → M T := fun mmt => mmt >>= fun _ => pure ttStar
  have h_unit : (pure : T → M T) = (fun (_ : T) => pure ttStar) := by
    funext t
    cases t
    rfl
  have h_step :
      (fun (_ : T) => (pure ttStar : M T)) =
        (fun t : T => mmt_to_mt (((pure : M T → M (M T)) ∘ (pure : T → M T)) t)) := by
    funext t
    dsimp only [mmt_to_mt, Function.comp]
    rw [pure_bind]
  calc
    mt = (mt >>= (pure : T → M T)) := (bind_pure mt).symm
    _ = (mt >>= fun (_ : T) => pure ttStar) := by rw [h_unit]
    _ = (mt >>= fun t : T => mmt_to_mt (((pure : M T → M (M T)) ∘ (pure : T → M T)) t)) := by
        rw [h_step]
    _ = mmt_to_mt (mt >>= ((pure : M T → M (M T)) ∘ (pure : T → M T))) := by
        dsimp only [mmt_to_mt]
        rw [bind_assoc]
    _ = mmt_to_mt (pure mt) := by
        rw [ep.enforcingPurity mt]
    _ = pure ttStar := by
        dsimp only [mmt_to_mt]
        rw [pure_bind]

/-- Corollary of Theorem 4.4: `IsPure M` implies `Subsingleton (M T)`. -/
theorem isPure_implies_subsingleton_M_T (ep : IsPure M) : Subsingleton (M T) := by
  have h :=
    (isPure_implies_monadicTerminalTypeSubSingleton M ep).monadic_terminal_type_sub_singleton
  refine ⟨fun m1 m2 => ?_⟩
  rw [h m1, h m2]

end

end Papers.co_endo_yoneda_paper
