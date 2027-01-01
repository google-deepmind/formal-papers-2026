# Time Hybrids: A Formalization of Reality, Movement, Zero Absorption, and Order

Standalone Formal Papers Lean 4 package (`leanprover/lean4:v4.36.0`) formalizing a pointfree
categorical model of dynamic reality inspired by Fred Van Oystaeyen's *Time Hybrids* book
<https://novapublishers.com/shop/time-hybrids-a-new-generic-theory-of-reality/>.

## Source & Attribution

- **Author:** Luc Duponcheel (2026)
- **Companion repository:** <https://github.com/LucDuponcheelAtGitHub/time-hybrids-paper>
- **License:** Apache-2.0

## Structure

All modules live under `Papers/time_hybrids_paper/` in `namespace Papers.time_hybrids_paper` and use the Lean 4
`module` system:

| Module | Contents |
|---|---|
| `Papers/time_hybrids_paper/Defs.lean` | Profunctor heteromorphisms and hom-action laws (`Het`, `leftAct`, `rightAct`, `leftAct_id`, `leftAct_comp`, `rightAct_id`, `rightAct_comp`, `action_comm`), `ObjectConstrainedFunctor` with `mapTransition`, `Reality` (`IsMovementAt`, `IsImmobileAt`, `IsMovement`, `IsImmobile`, `isImmobileAt_iff`, `ThereIsNoEscapeFromZeroTransition`), and `OrderedReality` (`derivedTransitionPartialOrder`). |
| `Papers/time_hybrids_paper/Models.lean` | Four concrete non-degenerate models: `staticSpaceReality` (moving matter in static space), `coMovingReality` (co-moving space and matter), `zeroReality` (pointed types `PSet` with strict morphisms `PMor` and `Option Bool` satisfying `ThereIsNoEscapeFromZeroTransition`), and `orderedBoolReality` (`OrderedReality` with strictly ordered transitions). |
| `Papers/time_hybrids_paper/Main.lean` | Main unconditional existence, non-collapse, co-moving invariance, zero-absorption, and ordered-reality theorems (`exists_reality_with_movement_and_not_immobile`, `exists_comoving_reality_immobile_at_swap`, `exists_zero_reality_noEscape_and_nonCollapse`, `exists_nontrivial_orderedReality`). |

## Formalization Notes

- Uses Mathlib's native `CategoryTheory.Profunctor` (`CategoryV ⥤ CategoryMᵒᵖ ⥤ Type w`) for the
  material-to-virtual connectivity, obtaining the hom-action interchange law `action_comm` directly
  from naturality.
- `ThereIsNoEscapeFromZeroTransition` ("no thing evolves from nothing") is realized structurally
  using the category `PSet` of pointed types and basepoint-preserving morphisms `PMor`.
- Every proof compiles `sorry`-free with `0` warnings under standard Lean axioms.

## Building & Auditing

```bash
lake build
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root . --audit-package
```
