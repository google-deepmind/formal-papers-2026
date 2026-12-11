/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Papers.co_endo_yoneda_paper.Purity

/-!
# Classification of Concrete Computational Effects and Strict Separation Theorem

Establishes:
1. **Theorem 5.1**: Purity classifications for seven standard computational effects:
   `Option` (`maybe_not_pure`), `ListM` (`list_not_pure`), `Read R` (`read_purity_implies`),
   `Write W` (`write_purity_implies`), `State S` (`state_purity_implies`), `Cont R`
   (`cont_purity_implies`), and `ErrorState E S` (`io_not_pure`).
2. **Theorem 5.2 (Strict Separation Theorem)**: `BasicFunctionalCategory (KleisliCat M) (KFF M)`
   implies `MonadicTerminalTypeSubSingleton M` for all lawful monads `M`, while for any `R` with
   distinct elements `r₁ ≠ r₂`, `Read R` satisfies `MonadicTerminalTypeSubSingleton (Read R)` yet
   fails `KleisliBasicFunctionalCategory (Read R)`.
-/

namespace Papers.co_endo_yoneda_paper

universe u

public section

/-!
## 1. Classification of Seven Standard Computational Effects (Theorem 5.1)
-/

/-- **Theorem 5.1(1):** Partiality (`Option`) is not pure. -/
theorem maybe_not_pure : ¬ IsPure (Option : Type u → Type u) := by
  intro h
  have h1 := h.enforcingPurity (none : Option T)
  have h_lhs :
      ((none : Option T) >>=
        ((pure : Option T → Option (Option T)) ∘ (pure : T → Option T))) = none := rfl
  have h_rhs : (pure (none : Option T) : Option (Option T)) = some none := rfl
  rw [h_lhs, h_rhs] at h1
  nomatch h1

/-- **Theorem 5.1(2):** Nondeterminism (`ListM`) is not pure. -/
theorem list_not_pure : ¬ IsPure (ListM : Type u → Type u) := by
  intro h
  let xs : ListM T := [ttStar, ttStar]
  have h1 := h.enforcingPurity xs
  have h_lhs :
      (xs >>= ((pure : ListM T → ListM (ListM T)) ∘ (pure : T → ListM T))) =
        ([[ttStar], [ttStar]] : ListM (ListM T)) := rfl
  have h_rhs :
      (pure xs : ListM (ListM T)) = ([[ttStar, ttStar]] : ListM (ListM T)) := rfl
  rw [h_lhs, h_rhs] at h1
  obtain ⟨_, h2⟩ := List.cons.inj h1
  nomatch h2

/-- **Theorem 5.1(3):** Environment reading (`Read R`) is pure only if `R` is a subsingleton. -/
theorem read_purity_implies (R : Type u) :
    IsPure (Read R) → Subsingleton R := by
  intro h
  refine ⟨fun r1 r2 => ?_⟩
  have h1 := h.enforcingPurity (Z := R) (fun r : R => r)
  exact congrFun (congrFun h1 r1) r2

/-- **Theorem 5.1(4):** Logging (`Write W`) is pure only if `W` is a subsingleton. -/
theorem write_purity_implies (W : Type u) [Monoid W] :
    IsPure (Write W) → Subsingleton W := by
  intro h
  have lemma_w : ∀ w : W, w = 1 := by
    intro w
    have h1 := h.enforcingPurity (Z := W) ((1 : W), w)
    have h_fst := congrArg Prod.fst h1
    have h_snd := congrArg Prod.snd h_fst
    exact h_snd.symm
  refine ⟨fun w1 w2 => ?_⟩
  rw [lemma_w w1, lemma_w w2]

/-- **Theorem 5.1(5):** Mutable state (`State S`) is pure only if `S` is a subsingleton. -/
theorem state_purity_implies (S : Type u) :
    IsPure (State S) → Subsingleton S := by
  intro h
  refine ⟨fun s1 s2 => ?_⟩
  have h1 := h.enforcingPurity (Z := S) (fun s : S => (s, s))
  have h_s1 := congrArg Prod.fst (congrFun h1 s1)
  have h_s2 := congrArg Prod.fst (congrFun h_s1 s2)
  exact h_s2

/-- **Theorem 5.1(6):** Continuations (`Cont R`) is pure only if `R` is a subsingleton. -/
theorem cont_purity_implies (R : Type u) :
    IsPure (Cont R) → Subsingleton R := by
  intro h
  refine ⟨fun r1 r2 => ?_⟩
  have h1 := h.enforcingPurity (Z := R) (fun (_ : R → R) => r1)
  exact congrFun h1 (fun (_ : Cont R R) => r2)

/-- **Theorem 5.1(7):** Input/Output with exceptions (`ErrorState E S`) is not pure whenever
`E` and `S` are inhabited. -/
theorem io_not_pure {E S : Type u} (e : E) (s : S) :
    ¬ IsPure (ErrorState E S) := by
  intro h
  let m : ErrorState E S T := fun s' => Sum.inl (e, s')
  have h1 := congrFun (h.enforcingPurity m) s
  have h_lhs :
      (m >>= ((pure : ErrorState E S T → ErrorState E S (ErrorState E S T)) ∘
        (pure : T → ErrorState E S T))) s = Sum.inl (e, s) := rfl
  have h_rhs : (pure m : ErrorState E S (ErrorState E S T)) s = Sum.inr (m, s) := rfl
  rw [h_lhs, h_rhs] at h1
  nomatch h1

/-!
## 2. Strict Separation Theorem (Theorem 5.2)
-/

/-- **Theorem 5.2(i):** For every lawful monad `M`, `KleisliBasicFunctionalCategory M` implies
`MonadicTerminalTypeSubSingleton M`. -/
theorem kleisliBasicFunctionalCategory_implies_monadicTerminalTypeSubSingleton
    (M : Type u → Type u) [Monad M] [LawfulMonad M]
    (h : Nonempty (KleisliBasicFunctionalCategory M)) :
    MonadicTerminalTypeSubSingleton M := by
  have h_idem : Idempotent M := (kleisliBasicFunctionalCategory_iff_idempotent M).mp h
  have h_pure : IsPure M := (idempotent_iff_isPure M).mp h_idem
  exact isPure_implies_monadicTerminalTypeSubSingleton M h_pure

/-- **Theorem 5.2(ii)(a):** `Read R` satisfies `MonadicTerminalTypeSubSingleton (Read R)` for
every environment type `R`. -/
theorem read_monadicTerminalTypeSubSingleton (R : Type u) :
    MonadicTerminalTypeSubSingleton (Read R) := by
  refine ⟨fun mt => ?_⟩
  funext r
  cases mt r
  rfl

/-- **Theorem 5.2(ii)(b):** For any environment type `R` with distinct elements `r₁ ≠ r₂`,
`Read R` does not admit a `KleisliBasicFunctionalCategory` structure. -/
theorem read_not_kleisliBasicFunctionalCategory {R : Type u} {r₁ r₂ : R} (hne : r₁ ≠ r₂) :
    ¬ Nonempty (KleisliBasicFunctionalCategory (Read R)) := by
  intro h
  have h_idem : Idempotent (Read R) :=
    (kleisliBasicFunctionalCategory_iff_idempotent (Read R)).mp h
  have h_pure : IsPure (Read R) := (idempotent_iff_isPure (Read R)).mp h_idem
  have h_sub : Subsingleton R := read_purity_implies R h_pure
  exact hne (h_sub.elim r₁ r₂)

/-- **Theorem 5.2 (Strict Separation Theorem):** `KleisliBasicFunctionalCategory` is strictly
stronger than `MonadicTerminalTypeSubSingleton`, separated by `Read (ULift Bool)`. -/
theorem strict_separation :
    (∀ (M : Type u → Type u) [Monad M] [LawfulMonad M],
      Nonempty (KleisliBasicFunctionalCategory M) → MonadicTerminalTypeSubSingleton M) ∧
    (MonadicTerminalTypeSubSingleton (Read (ULift.{u} Bool)) ∧
      ¬ Nonempty (KleisliBasicFunctionalCategory (Read (ULift.{u} Bool)))) := by
  refine ⟨fun M _ _ h =>
      kleisliBasicFunctionalCategory_implies_monadicTerminalTypeSubSingleton M h,
    read_monadicTerminalTypeSubSingleton (ULift.{u} Bool),
    read_not_kleisliBasicFunctionalCategory (r₁ := ULift.up false) (r₂ := ULift.up true) ?_⟩
  intro h
  have h' : false = true := congrArg ULift.down h
  nomatch h'

end

end Papers.co_endo_yoneda_paper
