/-
Copyright (c) 2026 Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Duponcheel
-/
module

public import Papers.co_endo_yoneda_paper.Defs

import Papers.co_endo_yoneda_paper.Purity

/-!
# Main Entry Point: CoEndoYoneda and Pointfree Computational Purity

Indexes the headline results and provides the unconditional Kleisli non-vacuity witness for
*A CoEndoYoneda Lemma and its Relationship to a Pointfree Categorical Characterization of Purity*.

## Headline Results

- `η_eq_T` (**Proposition 2.5**): terminal unit law `η.app (FF.obj T) = g FF (g FF ttStar)`.
- `coEndoYonedaIso` (**Theorem 3.4**): `(CYEF FF Z ⟶ compGEF FF EF) ≃ (compCYFGEF FF EF).obj Z`.
- `ηFFT_is_η_at_FFT` (**Proposition 3.5**): universal origin of `η` at `FF.obj T`.
- `set_is_functional_category` (**Proposition 3.6**): `(Type u, 𝟭 (Type u))` is a
  `FunctionalCategory` (unconditional non-vacuity witness).
- `idempotent_iff_isPure` (**Lemma 4.2**): `Idempotent M ↔ IsPure M`.
- `idempotent_iff_catMonad_isIdempotent` (**`PaperLib` bridge**):
  `Idempotent M ↔ (catMonad M).IsIdempotent`.
- `kleisliBasicFunctionalCategory_iff_idempotent` (**Theorem 4.3**):
  `Nonempty (KleisliBasicFunctionalCategory M) ↔ Idempotent M`.
- `kleisliBasicFunctionalCategory_iff_catMonad_isIdempotent` (**Theorem 4.3, `PaperLib` form**):
  `Nonempty (KleisliBasicFunctionalCategory M) ↔ (catMonad M).IsIdempotent`.
- `isPure_implies_monadicTerminalTypeSubSingleton` (**Theorem 4.4**):
  `IsPure M → MonadicTerminalTypeSubSingleton M`.
- `maybe_not_pure`, `list_not_pure`, `read_purity_implies`, `write_purity_implies`,
  `state_purity_implies`, `cont_purity_implies`, `io_not_pure` (**Theorem 5.1**).
- `strict_separation` (**Theorem 5.2**): strict separation via `Read (ULift Bool)`.
-/

namespace Papers.co_endo_yoneda_paper

public section

/-- Unconditional non-vacuity witness: `Id` is an idempotent (pure) lawful monad whose Kleisli
category is a `BasicFunctionalCategory`. -/
theorem id_kleisliBasicFunctionalCategory :
    Nonempty (KleisliBasicFunctionalCategory Id) :=
  (kleisliBasicFunctionalCategory_iff_idempotent Id).mpr ⟨fun _ => rfl⟩

end

end Papers.co_endo_yoneda_paper
