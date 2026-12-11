# Formalization of arXiv:2612.09406 — *An elementary proof of Thomassé's directed path conjecture*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with no `sorry` or custom axioms) of Jake Brukhman, *An elementary proof of Thomassé's directed path conjecture*, [arXiv:2612.09406](https://arxiv.org/abs/2612.09406) (`arXiv:2612.09406v1`), built on `Mathlib`, `TauCeti` and `PaperLib` (`lake build`).

**Scope**: The main result (Theorem 1.1, `main`: every finite nonempty oriented graph of minimum outdegree at least `d ≥ 1` has a directed path of length at least `2d`) is formalized and proved in full by the paper's argument, together with every lemma, claim and step it uses: Lemma 2.1 (`endpoints`, Endpoint assignments), the Section 3 extremal choices and the Cheng–Keevash joining observation, the return to a fixed prefix (Section 4, `eq:prefix`, `eq:shift`, `eq:return`, `eq:spares`), Claim 5.1 (`cl:common`) and the size bounds `eq:sizes` (Section 5), Lemma 6.1 (`local`, both parts) and the interval count of Section 7 (`eq:surplus`, `eq:miss`, `eq:charge`). The sharpness example of the introduction (the rotational tournament on `2d + 1` vertices) is also formalized; it doubles as the non-vacuity witness. The historical survey of the introduction is outside the formalization scope. No `megatheorem` is used.

## Source & Attribution

- **Title**: *An elementary proof of Thomassé's directed path conjecture*
- **Author**: Jake Brukhman
- **Copyright**: Copyright © 2026 Jake Brukhman (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2612.09406](https://arxiv.org/abs/2612.09406) (`arXiv:2612.09406v1`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of CC BY 4.0 (see the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 1.1 (`main`) | `Papers.arxiv_2612_09406.thomasse` |
| Theorem 1.1, exact length `2d` (remark after the theorem) | `Papers.arxiv_2612_09406.thomasse_length_eq` |
| Sharpness: the rotational tournament has no path of length `2d + 1` (Section 1) | `Papers.arxiv_2612_09406.rot_not_long` |
| Non-vacuity: the rotational tournament satisfies the hypotheses and attains `2d` | `Papers.arxiv_2612_09406.rot_hypotheses`, `Papers.arxiv_2612_09406.rot_exists_path` |

An oriented graph is a `Digraph V` on a `Fintype` with `Digraph.IsOriented` (`Adj u v → ¬ Adj v u`, which excludes loops and pairs of opposite arcs; parallel arcs cannot occur in a `Digraph`). A directed path is a `List V` with `Digraph.IsDirectedPath` (nonempty, duplicate-free, consecutive vertices joined by arcs); its length is `P.length - 1`, so "length at least `2d`" is `2 * d + 1 ≤ P.length`. Minimum outdegree is `∀ v, d ≤ G.outDegree v`.

## Overview of Results

1. **Systems and moves (`Basic`, `Moves`)**: systems (one path plus vertex-disjoint cycles, Section 1) as `Sys` (a path list and a permutation whose nontrivial cycles are the spare cycles), validity `Sys.Valid`, support `Sys.supp`, successor assignment `Sys.asg` (Section 2), long cycles `LongCycles a`, and the moves used throughout: opening a cycle (`Sys.ofCycle`), appending an opened cycle (`Sys.appendCycle`), cutting off a suffix as a cycle (`Sys.detach`), extending by a fresh vertex (`Sys.extend`) and closing the path (`Sys.closePerm`).
2. **Lemma 2.1, Endpoint assignments (`Endpoints`)**: parts (a)–(d) for an abstract family of configurations (`endR`, `mem_endR_of_expose`, `mem_endR_of_switch`, `card_endR_eq`, `sum_extra_heads`, `two_mul_card_eq_window`, `two_mul_card_le_window`), and the oriented arc count `two_mul_sum_card_adj_le` (`binom s 2` arcs among `s` vertices).
3. **Joining observation (`Connector`)**: `exists_connector`, the shortest-route observation of Cheng and Keevash used in Sections 3 and 5.
4. **Section 3 (`Support`, `SupportAux`, `SupportBigAux`)**: `exists_big_system` (some system has order greater than `2d`) and `exists_threshold` (the threshold `a`, `3 ≤ a ≤ d - 2`, the reserved set `F` and the support `W`).
5. **Section 4 (`Prefix`, `PrefixAux`)**: `exists_prefix` (the lower bound `k`, the chosen path `P` with end `h` and excess `b`, and the return closing `J`).
6. **Section 5 (`Starts`)**: `exists_spares` (no route from `F` to `J` avoiding `U`, the sets `A` and `Y`, Claim 5.1 `cl:common`, and `eq:sizes`).
7. **Lemma 6.1 (`Local`, `LocalAux`, `LocalBShared`, `LocalB1`, `LocalB2`, `LocalB3`)**: `local_a` (part (a)) and `local_b` (part (b), cases (i) and (ii)).
8. **Section 7 (`Laps`, `Intervals`)**: `laps` (counting intervals over successive laps on one spare cycle) and `spares_false` (`eq:miss`, `eq:charge`, contradiction with `eq:surplus`).
9. **Conclusion (`Core`, `Main`)**: `setting_false` chains Sections 3–7; `thomasse` sets up the least failing degree and a strongly connected component with no outgoing arc, and `thomasse_length_eq` takes a prefix.
10. **Sharpness (`Sharpness`)**: the rotational tournament `rot d` on `ZMod (2d + 1)` (`rot_isOriented`, `rot_adj_or_adj`, `rot_outDegree`, `rot_length_le`, `rot_not_long`, `rot_hypotheses`, `rot_exists_path`).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2612.09406v1`) | Section | Lean Declaration |
|:--- |:--- |:--- |
| Theorem 1.1 (`main`) | Sec. 1 | `thomasse`, `thomasse_length_eq` |
| Rotational tournament example (sharpness) | Sec. 1 | `rot`, `rot_not_long`, `rot_exists_path` |
| Systems, support, long cycles, legal systems | Sec. 1 | `Sys`, `Sys.Valid`, `Sys.supp`, `LongCycles` |
| Successor assignments, opening and appending cycles | Sec. 2–3 | `Sys.asg`, `Sys.ofCycle`, `Sys.appendCycle`, `Sys.detach`, `Sys.extend` |
| Lemma 2.1 (`endpoints`), parts (a)–(d), `eq:lower`, `eq:shift` | Sec. 2 | `Endpoints.lean` (see Overview item 2) |
| Some system has order greater than `2d` | Sec. 3 | `exists_big_system` |
| The threshold `a`, reserved set `F`, support `W` | Sec. 3 | `Threshold`, `exists_threshold` |
| Cheng–Keevash joining observation | Sec. 3 | `exists_connector` |
| Return to a fixed prefix (`eq:prefix`, `eq:return`, `eq:spares`) | Sec. 4 | `Prefix`, `exists_prefix` |
| Claim 5.1 (`cl:common`), `eq:sizes` | Sec. 5 | `CommonDeg`, `Spares`, `exists_spares` |
| Lemma 6.1 (`local`) (a), (b) (`eq:long`, `eq:short`) | Sec. 6 | `local_a`, `local_b` |
| Counting intervals over successive laps | Sec. 7 | `laps` |
| `eq:surplus`, `eq:miss`, `eq:charge`, final contradiction | Sec. 7 | `spares_false`, `setting_false` |

## Formalization Notes

The main theorem is stated exactly as in the paper and proved without additional hypotheses. No gap was found in the argument. The following are representation choices and minor reorganizations; none of them changes a result of the paper.

- **Systems as a list and a permutation.** A system is a duplicate-free path list together with a permutation `cyc` whose nontrivial cycles are the spare cycles (`IsArcPerm G cyc`: each moved vertex sends an arc to its image). A fixed point of `cyc` is not a cycle; since every cycle of an oriented graph has at least three vertices (`IsArcPerm.three_le`), this matches the paper's cycles.
- **Section interfaces as structures.** The proof by contradiction is split along the paper's sections. The outcome of each section is a `Prop`-valued structure in `Setting.lean` (`Setting`, `Threshold`, `Prefix`, `CommonDeg`, `Spares`), proved by one theorem per section (`exists_threshold`, `exists_prefix`, `exists_spares`) and refuted by `spares_false`. `Setting` records the least failing degree (as the induction hypothesis `ih` on vertex subsets) and the passage to a strongly connected component with no outgoing arc.
- **The reserved set `F`.** As in the paper, `F` is the union of the order-`a` cycles of a minimizing system. The paper's notation table remarks that `F` is shown in Section 4 to be a single cycle; the formalized argument does not need this, so it is neither stated nor proved.
- **Lemma 2.1 in abstract form.** Lemma `endpoints` is stated for an arbitrary family of configurations given through their successor assignments and free ends, and applied to the concrete families of systems in Sections 3, 4 and 6.
- **Extremal choices.** Where the paper chooses a system "maximizing" or "minimizing" a quantity, the formalization makes the same choices via `Nat.find`/finite maxima; tie-breaking and the order of the choices may differ in inessential ways.
- **Sharpness.** The rotational tournament example appears in the introduction as an explanation rather than as a numbered result. It is formalized as `rot_not_long` and also serves as the non-vacuity witness for `thomasse` for every `d ≥ 1`.
