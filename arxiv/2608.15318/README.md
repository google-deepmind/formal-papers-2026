# Formalization of *A proper Euler magic matrix of order 6* (`arXiv:2608.15318v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A proper Euler magic matrix of order 6*
- **Author(s)**: Sanjit Singh Mehat
- **Copyright**: Copyright © 2026 Sanjit Singh Mehat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15318 (`arXiv:2608.15318v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, structural properties, lower bounds, explicit order-`6` witnesses, and permutation-search characterizations in `arXiv:2608.15318v1` (`order6_euler_magic.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Euler magic matrices and structural properties (`Papers/arxiv_2608_15318/Defs.lean`)**:
  - Definition of an Euler magic matrix of order `n ≥ 1` with constant `γ ≠ 0` (`IsEulerMagic`), properness (`IsProper`), entrywise square magic squares (`IsMagicSquare`), and primitivity (`IsPrimitive`).
  - Proof that `0 < γ`, two-sided orthogonality `Mᵀ * M = γ • 1`, constant row and column square sums equal to `γ`, induced magic squares of pairwise distinct squares, and the determinant identity `(det M) ^ 2 = γ ^ n`.
  - Independent row and column permutation analysis (`IsGoodPerm`): invariance of `M * Mᵀ = γ • 1` under `M.submatrix σ τ`, characterization of Euler magic rearrangements via `τ * σ⁻¹` and `τ * Fin.revPerm * σ⁻¹`, conjugation invariance of the main diagonal sum when `τ = σ`, construction of Euler magic rearrangements from compatible good permutations, and the characterization for even `n` in terms of fixed-point-free involutions.
- **Elementary lower bound (`Papers/arxiv_2608_15318/LowerBound.lean`)**:
  - General lower bound `∑ k ∈ Finset.range (n ^ 2), (k : ℤ) ^ 2 ≤ (n : ℤ) * γ` for any proper Euler magic matrix of order `n`, specialized at `n = 6` to `2485 ≤ γ`.
- **Explicit order-`6` witnesses (`Papers/arxiv_2608_15318/Witnesses.lean`)**:
  - Verification that `witnessM` (`γ = 18500`, `det = -6331625000000`) and `witnessM'` (`γ = 43290`, `det = 81126503289000`) are primitive proper Euler magic matrices of order `6`, yielding `exists_proper_eulerMagic_six`.
  - Proof that `witnessM` and `witnessM'` have distinct multisets of entrywise absolute values and are not related by integer scaling, entrywise sign changes, or row/column permutations.

- **Exhaustive permutation check (`Papers/arxiv_2608_15318/GoodPermutations.lean`)**. For each published witness, the identity and the reversal are exactly the permutations giving squared diagonal sum equal to its magic constant. The proof enumerates all 720 column permutations in the Lean kernel.

## Source Correspondence

| Source Item (`order6_euler_magic.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Definition (`def:emm`) | `IsEulerMagic`, `IsProper` | `Papers/arxiv_2608_15318/Defs.lean` |
| Section 1 & Section 6 (magic square of squares) | `IsEulerMagic.row_sq_sum`, `IsEulerMagic.col_sq_sum`, `IsEulerMagic.entrySq_isMagicSquare` | `Papers/arxiv_2608_15318/Defs.lean` |
| Theorem (`thm:main`) | `witnessM`, `witnessM_isEulerMagic`, `witnessM_isProper`, `exists_proper_eulerMagic_six` | `Papers/arxiv_2608_15318/Witnesses.lean` |
| Remark 1.3 (primitivity & determinant) | `IsPrimitive`, `det_sq_of_mul_transpose`, `IsEulerMagic.det_sq`, `witnessM_isPrimitive`, `witnessM_det` | `Defs.lean`, `Witnesses.lean` |
| Proposition (`prop:second`) & independence | `witnessM'`, `witnessM'_isEulerMagic`, `witnessM'_isProper`, `witnessM'_isPrimitive`, `witnessM'_det`, `witnessM_absMultiset_ne_witnessM'`, `witnessM'_not_smul_witnessM`, `witnessM'_not_signed_perm_witnessM` | `Papers/arxiv_2608_15318/Witnesses.lean` |
| Proposition (`prop:bound`) | `sum_sq_finset_ge_range`, `order_mul_constant_ge_sum_range_sq`, `constant_ge_of_order_six` | `Papers/arxiv_2608_15318/LowerBound.lean` |
| Section (`sec:method`) | `IsGoodPerm`, `isEulerMagic_submatrix_iff`, `submatrix_conj_diag_sq_sum`, `isEulerMagic_submatrix_of_goodPerm`, `exists_conj_revPerm_iff_fixedPointFree_involution` | `Papers/arxiv_2608_15318/Defs.lean` |
| Section 4, exhaustive permutation search for the two witnesses | `witnessM_goodPerm_iff`, `witnessM'_goodPerm_iff` | `Papers/arxiv_2608_15318/GoodPermutations.lean` |

## Formalization Notes

The finite check in §4 exhausts the column permutations of each of the two displayed matrices. For each permutation it compares the sum of the six selected squares with the witness's own magic constant. The two equivalences use the same `IsGoodPerm` predicate as the paper's structural results.
