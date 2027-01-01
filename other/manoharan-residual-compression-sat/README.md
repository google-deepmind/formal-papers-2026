# Residual Compression in SAT Search and the P versus NP Problem

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml). The author may have revised or updated the work since then or published a newer version elsewhere. The mapping below refers to Preprints.org version 1.

Ilakkuvaselvi Manoharan
Independent Researcher, Naperville, Illinois, USA
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

## Source & Attribution

- Ilakkuvaselvi Manoharan. *Residual Compression in SAT Search and the P versus NP Problem*. Preprints.org, version 1, 7 December 2026. [DOI 10.20944/preprints202612.0693.v1](https://doi.org/10.20944/preprints202612.0693.v1). [Canonical preprint](https://www.preprints.org/manuscript/202612.0693).
- The source paper uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The submitted Lean formalization and package documentation use Apache 2.0.
- The main module adapts parts of the author's [original companion proof](https://github.com/ilakkmanoharan/LemmaPilot-evidence/blob/a4b6be7d065ab797dac7c3460eab0f260081fbc7/research/pnp-resolution-replay/SatBoundary.lean) pinned at `a4b6be7d065ab797dac7c3460eab0f260081fbc7`. The adaptation uses the Formal Papers namespace and Lean 4.36.0. The new clause-count module formalizes the Section 4 proof that was given in prose.
- The preprint cites eight Left to Solve research notes. The supporting research PR is [lefttosolve2/open-math-agents#251062](https://github.com/lefttosolve2/open-math-agents/pull/251062).
- Codex assisted with the original manuscript and Lean evidence, adapted the pinned formalization, and translated Section 4's clause-count argument to Lean for this package.

## Main Results

Declaration names are relative to `Papers.manoharan_residual_compression_sat.SatBoundary` for the companion proofs and `Papers.manoharan_residual_compression_sat.HiddenSelectors` for the new clause-count proof.

| Preprint section | Lean declarations | Exact scope |
| --- | --- | --- |
| §2, Proposition 1 | `residual_eq_of_agree_on_boundary`, `TaskBound.fixed_order_task_bound` | Count the root and both generated children for each retained assignment. At every cut the supplied boundary must cover all active assigned variables and have length at most (b). Retained assignments must satisfy all fully assigned clauses, and their residual list must have no duplicates. |
| §3, order dependence and compression | `SharedVariableFamily.ungate`, `SharedVariableFamily.pair_step`, `SharedVariableFamily.total_tasks`, `ResidualSubsumption.patterns_eq_of_entails`, `SharedCircuits.gated_group_is_true`, `ResidualCache.distinct_residual_keys` | The one-pair transition and count prove the displayed gated-family schedule. The implication test with (z=0) distinguishes the (x)-first patterns, and the disjunction admits its matching pattern for every visible assignment. |
| §4, hidden selectors | `HiddenSelectors.eliminate_selectors`, `HiddenSelectors.compilePairs_correct`, `HiddenSelectors.compilePairs_gates`, `projection_clause_lower_bound` | The selector formula projects to a disjunction of conjunctions of pairs, with two gates per pair in the stated basis. Every equivalent CNF over the visible variables alone needs at least (2^m) clauses. |
| §5, caching and adaptive splits | `InputCache.keys_length`, `InputCache.keys_nodup`, `AdaptiveOrdering.full_expansion_leaves`, `ConflictCaching.prune_by_learned_clause`, `ConflictCaching.cached_unsat_after_learning` | Complete exhaustive keys and full adaptive expansions obey their stated counts. The conflict rules require entailment and falsification by the partial assignment, or prior residual unsatisfiability. |

## Formalization Notes

The residual model preserves clause order in a list so that the task-bound statement and proofs refer to the exact source interface. Soundness is expressed in terms of assignments that satisfy the list. The §4 lower bound indexes visible variables by `Fin m × Bool`. A critical assignment sets precisely one bit per pair. An equivalent CNF must reject each critical assignment, so the proof assigns it a rejecting clause index. If two critical assignments shared that index, the clause could contain neither bit of a pair where they differ. Setting both of those bits to true would then satisfy the projection while the clause remains false. The map to clause indices is injective. The unit-clause witness verifies the one-pair case.

Coverage concerns the listed mathematical claims in Sections 2–5. The encoded-time estimate, uniform circuit construction equivalence, reduction to a separately established resolution lower bound, and literature discussion remain prose. A polynomial work bound for general SAT and the P versus NP problem remain open.
