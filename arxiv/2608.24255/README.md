# A Non-CDCL SAT Solver with Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver (`arXiv:2608.24255`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes in Lean 4 (`v4.36.0`) all mathematical definitions, lemmas, theorems, corollaries, and algorithms from Sections 3, 4, and 5 of Gábor Kusper's paper *A Non-CDCL SAT Solver with Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver* (`arXiv:2608.24255`, DOI `10.4204/EPTCS.451.15`), proved unconditionally under standard Lean axioms on top of `CslibFrontier` propositional logic carriers (`Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.ClauseSet`, `Cslib.Logic.PL.ClauseSet.Sat`, `Cslib.Logic.PL.ClauseSet.Satisfiable`, `Cslib.Logic.PL.ClauseSet.relabel`, and `Cslib.BitString.PartialAssignment`). The experimental runtime comparisons on SATLIB benchmarks in Section 6 are empirical measurements outside the scope of formal theorem proving.

## Source & Attribution

- **Title**: *A Non-CDCL SAT Solver with Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver*
- **Author(s)**: Gábor Kusper
- **Copyright**: Copyright © 2026 Gábor Kusper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24255 (`arXiv:2608.24255v1`); DOI: https://doi.org/10.4204/EPTCS.451.15
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2608_24255`. To use the concrete solver and its correctness theorem, import `Papers.arxiv_2608_24255.WatchedLiteral`.

- **`Papers/arxiv_2608_24255/Defs.lean`** — Clause semantics (`ClauseSat`, `Entails`, `IsTautology`), set-based resolution (`resolutionStep`, `resolvent`, `Derives`), full-length clauses (`IsFullLengthClause`, `fullLengthClauses`), MSB-first counter encoding (`counterBit`, `flc`, `flcComplement`, `counterAssign`), last-variable and last-positive-bit indices (`lastVar`, `lastPos`), level-$j$ block arithmetic (`blockSize`, `nextBoundary`, `jumpIncrement`), subsumption and jump causes (Definition 1), partial-assignment prefix propagation predicates (`prefixAssign`, `IsUnitUnder`, `IsConflictUnder`, `IsRelevantLit`), and prefix-valid causes (Definition 2).
- **`Papers/arxiv_2608_24255/Preliminaries.lean`** — Lemma 1 (`lem:clear`, Clear Clause Rule), Corollary 1 (`cor:coverage`, Full-Length Coverage), Lemma 2 (`lem:block`, Consecutive Block Property and sound block jumps), Algorithm 1 (`alg:csfloc`, executable `csfloc` with its last-positive-bit invariant and soundness/completeness), and variable-renaming satisfiability invariance (Section 5.1).
- **`Papers/arxiv_2608_24255/PrefixPropagation.lean`** — Lemma 3 (`lem:subsumption-unit`), Lemma 4 (`lem:unit-jump`), Theorem 1 (`thm:early-conflict-detection`), Corollary 2 (`cor:early-jump` together with a sharpness refinement), abstract Algorithm 2 (`alg:csfloc-wl`, `csflocWL`), and Theorem 2 (`thm:wl-sound-complete`).
- **`Papers/arxiv_2608_24255/WatchedClause.lean`** — Executable two-watched-literal data structure (`WatchedClause`, `WatchSafe`, `watchList`, `inspectWatch`, `initWatches`), watch-invariant reset preservation (Section 5), prefix-propagation trail (`TrailEntry`, `trailAssign`, `TrailInv`), and resolution-based explanation builder (`explainClause`).
- **`Papers/arxiv_2608_24255/WatchedLiteral.lean`** — Concrete watched-literal prefix propagator with early conflict detection (`wlPropagateList`, `wlPropagate`) proved to satisfy `ValidPrefixPropagator`, instantiated solver `csflocWLSolveList` / `csflocWLSolve`, and non-degenerate intended-domain witnesses (`early_conflict_witness`, `sat_solver_witness`, `unsat_solver_witness`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2608_24255` |
| :--- | :--- |
| Section 3 notation (L139–181) | `IsFullLengthClause`, `fullLengthClauses`, `counterBit`, `flc`, `flcComplement`, `counterAssign`, `lastVar`, `lastPos`, `Entails` |
| Definition 1: Subsumption and jump cause (L183–193) | `Subsumes`, `IsJumpCause` |
| Lemma 1: Clear Clause Rule (`lem:clear`, L195–208) | `clear_clause_rule`, `not_subsumes_iff_sat`, `clear_clause_rule_flc` |
| Corollary 1: Full-length coverage (`cor:coverage`, L210–214) | `full_length_coverage_sat`, `full_length_coverage_unsat`, `unsat_iff_forall_flc_subsumed`, `cnf_satisfiable_iff_subsumed_card_lt` |
| Lemma 2: Consecutive block property (`lem:block`, L216–227) | `consecutive_block_property`, `consecutive_block_same_quot`, `consecutive_block_counter_order`, `jump_block_unsat` |
| Algorithm 1: `CSFLOC(S)` & last-positive-bit observation (`alg:csfloc`, L229–264) | `csflocBucket`, `csflocFindLevel`, `csfloc`, `csfloc_lastPos_invariant`, `csfloc_sound`, `csfloc_complete`, `csfloc_unsat_iff` |
| Section 4.1 terminology & block boundary arithmetic (L275–342) | `prefixAssign`, `IsUnitUnder`, `IsConflictUnder`, `IsRelevantLit`, `blockSize`, `nextBoundary`, `jumpIncrement`, `WatchedClause`, `WatchSafe`, `watchList`, `inspectWatch`, `explainClause` |
| Definition 2: Prefix-valid cause (`def:prefix-valid`, L310–329) | `IsPrefixValid`, `IsPrefixValid.isJumpCause_iff`, `OppositePrefixValid` |
| Algorithm 2: `CSFLOC-WL(S)` (`alg:csfloc-wl`, L347–394) | `PropagationEvent`, `csflocWLStepIncrement`, `csflocWL`, `jumpIncrement_eq_blockSize_of_lastPos_le` |
| Lemma 3: Subsuming clause gives a prefix unit (`lem:subsumption-unit`, L397–408) | `subsuming_clause_gives_prefix_unit`, `subsuming_clause_gives_prefix_unit_of_mem` |
| Lemma 4: Relevant prefix unit gives a jump cause (`lem:unit-jump`, L410–421) | `relevant_prefix_unit_gives_jump_cause`, `lastVar_eq_of_isUnitUnder_prefixAssign` |
| Theorem 1: Early Conflict Detection (`thm:early-conflict-detection`, L442–466) | `early_conflict_detection`, `early_conflict_empty_unsat`, `early_conflict_not_tautology`, `early_conflict_entails`, `early_conflict_subset_flc` |
| Corollary 2: Early jump (`cor:early-jump`, L468–473) | `early_jump`, `early_jump_strict_increment_of_zero_bit` |
| Theorem 2: Soundness and completeness of `CSFLOC-WL` (`thm:wl-sound-complete`, L475–489) | `ValidPrefixPropagator`, `csflocWL_sound_and_complete`, `validPrefixPropagator_wlPropagate`, `csflocWLSolve_sound_and_complete`, `csflocWLSolve_cnf_satisfiable_iff` |
| Section 5 watch-reset invariance & variable renaming (L510, L523) | `watchSafe_empty`, `watchSafe_of_unassign`, `relabel_equiv_satisfiable` |

## Formalization Notes

- **Zero-based variable indexing**: The paper indexes variables as $x_1, \dots, x_n$ with level-$i$ block size $2^{n-i}$ and default $\mathsf{lastpos}(C) \ge 1$. The formalization uses Lean's canonical `Fin n` (zero-based, where `i : Fin n` corresponds to $x_{i+1}$), so `blockSize n i = 2 ^ (n - 1 - i.val)` and `lastPos` takes its maximum over $\{i \mid (i, \mathrm{true}) \in C\} \cup \{0\}$ for $n > 0$.
- **Non-empty clauses in Algorithm 1**: In Algorithm 1 (`alg:csfloc`, `main.tex:235`), clauses are partitioned into buckets $S_i = \{D \in S \mid \mathsf{last}(D) = i\}$, where $\mathsf{last}(D)$ is defined for non-empty clauses (`main.tex:151`). Accordingly, `csfloc_sound`, `csfloc_complete`, and `csfloc_unsat_iff` take the explicit hypothesis `∀ D ∈ S, D.Nonempty` (while Algorithm 2, `csflocWL` / `csflocWLSolve`, handles the empty clause directly via event (b) and the final increment $2^n - \mathit{count}$ for all $n \ge 0$).
- **Unique pivot literal in Definition 2**: Definition 2 (`def:prefix-valid`, `main.tex:314`) refers to "$p_i(D)$, the literal of $D$ over $x_i$". Formalizing this definite description as a unique literal over $x_i$ (`pivot_mem : p ∈ D` and `pivot_neg_notMem : p.negate ∉ D`) ensures that $\mathsf{Res}_i(N, P) = (N \cup P) \setminus \{\bar{x}_i, x_i\}$ coincides with standard resolution `(P.erase (i, true)) ∪ (N.erase (i, false))` and is automatically non-tautological because it is contained in $\mathsf{FLC}(b)$.
- **Block size vs. remaining jump increment in Corollary 2**: When $\mathsf{last}(D) < \mathsf{lastpos}(\mathsf{FLC}(b))$, the level-$\mathsf{last}(D)$ block size $2^{n - 1 - \mathsf{last}(D)}$ is strictly larger than the block size $2^{n - 1 - k}$ of every ordinary search level $k \ge \mathsf{lastpos}(\mathsf{FLC}(b))$, and the remaining counter increment `jumpIncrement n b (lastVar D hD)` is always at least `jumpIncrement n b k` (`early_jump`). When all counter bits strictly between $\mathsf{last}(D)$ and $\mathsf{lastpos}(\mathsf{FLC}(b))$ are $1$, the remaining distance to the next block boundary can coincide with the level-$\mathsf{lastpos}$ block size; `early_jump_strict_increment_of_zero_bit` proves strict inequality on the remaining increment whenever at least one intermediate bit is $0$, witnessed concretely by `early_conflict_witness` ($n = 4$, $b = 2$, increment $6 > 2$).
