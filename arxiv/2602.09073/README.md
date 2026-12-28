# Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.09073v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups*
- **Author(s)**: Sagar Mandal, Neetu
- **Copyright**: Copyright © 2026 Sagar Mandal, Neetu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09073 (`arXiv:2602.09073v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All main theorem statements in Sagar Mandal and Neetu, *Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups* (`arXiv:2602.09073v1`), hold verbatim and are formalized without modification to their hypotheses or conclusions. Below are two internal proof-presentation notes observed and resolved during formalization:

1. **Index overlap in the step-by-step construction of Section 5, Claim 3 (`Main.tex:759-767`, `arXiv:2602.09073v1`)**:
   - In the proof of Claim 3 for even $n \ge 6$ (`Main.tex:759-767`), the paper constructs families of $n$-subsets $\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ by fixing $\{m, m + n, m + 2r + n - 1 \pmod{2n}\}$ at step $m$ while avoiding $\{0, n, \dots, m - 1, n + m - 1\}$.
   - At step (2) (`Main.tex:762`), when $n = 6$ and $r = 0$, the third fixed element $2r + n \pmod{2n}$ equals $n = 6$, which lies in the excluded antipodal pair $\{0, n\}$ from step (1). This collision is witnessed formally under standard Lean axioms by `Papers.arxiv_2602_09073.claim3_step2_overlap_counterexample` (`Papers/arxiv_2602_09073/BoundaryHalfGroup.lean`).
   - The stated lower bound in Theorem 1.8(1) (`Main.tex:272`) and Theorem 1.9(1) (`Main.tex:291`),
     $$\mathrm{B}_{\mathrm{Dic}_{4n}}(2n, A) \ge (n + 1) \sum_{\substack{i=3 \\ i \text{ odd}}}^{n+3} \binom{2n - i}{n - 3},$$
     nonetheless holds verbatim for every even $n \ge 6$, as proved in `Papers.arxiv_2602_09073.familyMulDivBalancedCount_halfGroupArcType_ge_of_even` and `Papers.arxiv_2602_09073.mulDivBalancedCardCount_two_mul_ge_of_even` by inductively selecting disjoint antipodal pairs outside previously chosen pairs and their $l_r$-translates (and accounting for the final $m = n/2$ term via an explicit cardinality excess witness).
2. **Upper endpoint notation in Section 5, Claim 2 (`Main.tex:744`, `arXiv:2602.09073v1`)**:
   - In `Main.tex:744`, the even residue class in $\mathbb{Z}/2n\mathbb{Z}$ is written $\{0, 2, 4, \dots, 2n\}$; since $2n \equiv 0 \pmod{2n}$, the $n$-element subset of $\mathbb{Z}/2n\mathbb{Z}$ is $\{0, 2, 4, \dots, 2n - 2\}$.

## Scope & Overview

This formalization covers all compiled definitions, auxiliary lemmas, exact counting theorems, asymptotic limit statements, boundary cardinality lower bounds, small-group table checks, and Section 6 observations/questions/conjectures from `arXiv:2602.09073v1`, using canonical `QuaternionGroup n` (`Mathlib.GroupTheory.SpecificGroups.Quaternion`) and sum-dominant / difference-dominant / balanced subset APIs (`PaperLib.Combinatorics.Additive.SumDominant`).

- `Papers/arxiv_2602_09073.lean`: root module exporting the complete formalization under `namespace Papers.arxiv_2602_09073`.
- `Papers/arxiv_2602_09073/Defs.lean`: explicit coordinates (`genA`, `genB`, `rot`, `refl`) for $\mathrm{Dic}_{4n}$, presentation relations, Lemma 1.3 (Cheng–Feng–Huang Lemma 2.6), Conjecture 1.2 (`millerVissuetConjecture`), universal balancedness for $n = 1$ ($\mathrm{Dic}_4 \simeq \mathbb{Z}/4\mathbb{Z}$) and for $|A| > 2n$ (`isMulDivBalanced_of_two_mul_lt_card`), restricted subset-family counts, and exact subset-type partitions for cardinalities $2$, $3$, and $2n$.
- `Papers/arxiv_2602_09073/PreliminariesMod2n.lean`: Section 2 modular arithmetic lemmas (Lemma 2.1, Remark 2.2, and Lemmas 2.3–2.6).
- `Papers/arxiv_2602_09073/SizeTwo.lean`: Section 3 exact counts for cardinality $2$ (Theorem 1.4), asymptotic equivalence $\mathrm{S}_{\mathrm{Dic}_{4n}}(2) \sim \mathrm{B}_{\mathrm{Dic}_{4n}}(2)$ (Remark 1.5), and small-group table verifications.
- `Papers/arxiv_2602_09073/SizeThreeMixed.lean`: Section 4 exact counts for mixed and reflection subsets of cardinality $3$ (Lemmas 4.2, 4.3, and 4.4, with explicit `3 * count` exact-divisibility companions).
- `Papers/arxiv_2602_09073/SizeThreeMain.lean`: Section 4 rotation-triple count (Lemma 4.1), combined exact counts for cardinality $3$ (Theorem 1.6, with explicit `3 * count` exact-divisibility companions), asymptotic ratios (Remark 1.7), MSTD-versus-MDTS comparison for odd $n \ge 3$ (Corollary 1.1), $\mathrm{Dic}_{20}$ size-$3$ table witnesses, and Section 6 divisibility/parity observations (`m = 2, 3`), Questions 6.1–6.3, and Conjectures 6.1–6.2.
- `Papers/arxiv_2602_09073/BoundaryHalfGroup.lean`: Section 5 lower and upper bounds at the half-group boundary cardinality $2n$ (Theorem 1.8 and Theorem 1.9), concrete witnesses at $n = 6$ and $n = 7$, and the Section 5 Claim 3 step-2 overlap counterexample (`claim3_step2_overlap_counterexample`; see `## Formalization Notes`).
- `Papers/arxiv_2602_09073/SectionSixRefutation.lean`: pure-kernel refutation of all three Section 6 finite open questions (`DivisibilityByFourQuestion`, `DivisibilityByFourMulQuestion`, `ParityOfCountsQuestion`) via the exact $\mathrm{Dic}_{12}$ (`QuaternionGroup 3`) four-subset count $\mathrm{S}_{\mathrm{Dic}_{12}}(4) = 126$ ($4 \nmid 126$, $12 \nmid 126$) and total partition $\mathrm{S} + \mathrm{D} + \mathrm{B} = \binom{12}{4} = 495$ (odd).
