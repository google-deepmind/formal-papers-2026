# A CoEndoYoneda Lemma and its Relationship to a Pointfree Categorical Characterization of Purity

Standalone Formal Papers Lean 4 package formalizing *A CoEndoYoneda Lemma and its Relationship to
a Pointfree Categorical Characterization of Purity* on top of
[`PaperLib.CategoryTheory.Monad.Idempotent.Basic`](https://github.com/google-deepmind/formal-papers).

## Source & Attribution

- **Author:** Luc Duponcheel (2026)
- **Paper (aiXiv):** <https://aixiv.science/abs/aixiv.261121.000001>
- **Palomar Lean repository:** <https://github.com/LucDuponcheelAtGitHub/coEndoYoneda-and-purity>
- **Companion Cubical Agda formalization:** <https://github.com/LucDuponcheelAtGitHub/utrecht_2026_10_26/blob/main/src/CoEndoYoneda.lagda.md>
- **License:** Apache-2.0

### Provenance

- The categorical definitions of Basic Functional Categories and Functional Categories, the
  CoEndoYoneda Isomorphism Theorem, and its pointfree equational proof proper were conceived and
  proved by Luc Duponcheel.
- The Lean 4 mechanization, the `PaperLib` categorical idempotent-monad bridge, and the equivalence
  with computational purity for Kleisli categories were developed with AI assistance (Gemini)
  guided by prompts from the author.

## Structure

All modules live under `Papers/co_endo_yoneda_paper/` in `namespace Papers.co_endo_yoneda_paper` and use the
Lean 4 `module` system:

| Module | Contents |
|---|---|
| `Papers/co_endo_yoneda_paper/Defs.lean` | Core definitions (`CYF`, `CYEF`, `T`, `G`, `ffHom`, `g`, `BasicFunctionalCategory`, `FunctionalCategory`, `τzToFz`, `fzToτzHom`, `ηFFT`), purity predicates (`Idempotent`, `IsPure`, `KFF`, `KleisliBasicFunctionalCategory`, `MonadicTerminalTypeSubSingleton`), the `PaperLib` categorical monad bridge (`catMonad`), and concrete effect monads (`ListM`, `Read`, `Write`, `State`, `Cont`, `ErrorState`). |
| `Papers/co_endo_yoneda_paper/CoEndoYoneda.lean` | Basic Functional Category lemmas (`lemma_g`, `lemma_T`, Proposition 2.5 `η_eq_T`), Theorem 3.4 (`fz_to_τz_commute`, `to_from_proof`, `from_to_proof`, `coEndoYonedaIso`), Proposition 3.5 (`ηFFT_is_η_at_FFT`), and Proposition 3.6 (`set_is_functional_category`, `setCoEndoYonedaIso`). |
| `Papers/co_endo_yoneda_paper/Purity.lean` | Lemma 4.2 (`idempotent_iff_isPure`), `PaperLib` bridge (`idempotent_iff_catMonad_isIdempotent`), Theorem 4.3 (`kleisliBasicFunctionalCategory_iff_idempotent`, `kleisliBasicFunctionalCategory_iff_catMonad_isIdempotent`), and Theorem 4.4 (`isPure_implies_monadicTerminalTypeSubSingleton`, `isPure_implies_subsingleton_M_T`). |
| `Papers/co_endo_yoneda_paper/Examples.lean` | Theorem 5.1 (`maybe_not_pure`, `list_not_pure`, `read_purity_implies`, `write_purity_implies`, `state_purity_implies`, `cont_purity_implies`, `io_not_pure`) and Theorem 5.2 (`kleisliBasicFunctionalCategory_implies_monadicTerminalTypeSubSingleton`, `read_monadicTerminalTypeSubSingleton`, `read_not_kleisliBasicFunctionalCategory`, `strict_separation`). |
| `Papers/co_endo_yoneda_paper/Main.lean` | Main entry point re-exporting all modules and providing the unconditional Kleisli non-vacuity witness `id_kleisliBasicFunctionalCategory`. |

## Formalization Notes

- Connects directly to `PaperLib.CategoryTheory.Monad.Idempotent.Basic` via `catMonad` and
  `idempotent_iff_catMonad_isIdempotent`, showing that `Idempotent M` coincides with
  `PaperLib`'s `CategoryTheory.Monad.IsIdempotent (catMonad M)` and hence that
  `Nonempty (KleisliBasicFunctionalCategory M) ↔ (catMonad M).IsIdempotent`.
- To avoid an orphan global `Monad` instance on Lean's `List`, the nondeterminism example uses the
  definitional wrapper `ListM Z := List Z` (`instMonadListM`).
- **Dual EndoYoneda perspective:** By duality, a contravariant *EndoYoneda* development (using
  contravariant presheaves `Hom(-, Z)` rather than covariant co-presheaves `Hom(Z, -)`) could be
  pursued along parallel lines and yields analogous results.
- Every proof compiles `sorry`-free with `0` warnings under standard Lean axioms.

## Building

```bash
lake exe cache get
lake build
```
