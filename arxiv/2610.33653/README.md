# Formalization of *A new arrangement inequality (revised and extended version)* (`arXiv:2610.33653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Mohammad Javaheri
- **Title:** *A new arrangement inequality (revised and extended version)*
- **Source:** `arXiv:2610.33653v1` (`arrangement_revised.tex`, CC BY 4.0)
- **Root Module:** [`Papers.arxiv_2610_33653`](Papers/arxiv_2610_33653/)
- **Namespace:** `Papers.arxiv_2610_33653`

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 1–7 and Appendix A of `arXiv:2610.33653v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Cyclic arrangement inequality & threshold functions** (Section 1, Equations (1.1), (1.3)–(1.4)):
  $\sum_{i=1}^n x_i \sum_{i=1}^n x_i^a x_{i+1}^b \le (\sum_{i=1}^n x_i^{(a+b+1)/2})^2$ for $x_1, \dots, x_n \ge 0$ and $a, b \ge 0$, the threshold $N(a, b) \in \mathbb{N} \cup \{\infty\}$, the spectral bound $N^*(a, b)$, and the open conjecture `ArrangementConjecture` (Conjecture 1.3, stated as a `Prop` predicate).
- **Spectral upper bound & boundary cases** (Section 1 Theorem 1.2, Section 4 Proposition 4.1, Corollary 4.2, Lemma 4.3):
  $N(a, b) \le N^*(a, b)$, finiteness $N(a, b) < \infty$ whenever $a + b \ne 1$, exact evaluation for $a = 0$ or $b = 0$, necessary condition $N(a, b) \ge n$, and characterization $N^*(a, b) \ge 4 \iff \sqrt{a}, \sqrt{b}, 1$ satisfy the strict triangle inequalities.
- **Sharp $n = 4$ inequality in the triangle region** (Section 3 Proposition 3.1):
  Identity with remainder $(1 - 1/c)(x^c - y^c + z^c - t^c)^2 \ge 0$ and exact characterization of equality cases.
- **Exact threshold $N(1, 1) = 8$ and $n = 7$ symmetric verification** (Section 1 Theorem 1.1, Section 5 Lemma 5.1, Lemma 5.3, Remark 5.4, Appendix A):
  Spectral splitting with $\kappa_0 = 99/140$, Lagrange multiplier reduction to $44$ four-level tuple shapes, and exact rational Sturm-sequence and Bernstein-subdivision certificates verifying $N(1, 1) = 8$ and its equality cases, plus the $28$-case $n = 7$ symmetric verification.
- **Monotonicity along rays and completeness limit** (Section 1 Theorem 1.4, Sections 2 & 6):
  Log-convexity of power means $\sigma_t$, Karamata majorization $(p, p, 1) \prec (q, q, r)$, monotonicity of $N(\lambda a, \lambda b)$ on rays from $a + b = 1$ and along the diagonal $N(u, u)$, and $\lim_{a+b \to 1} A_n(a, b) = 0$ for fixed $n$.
- **Directed Hamiltonian cycle covers & arrangement volume bounds** (Section 1 Theorem 1.6, Section 7 Proposition 7.1, Lemma 7.2):
  Pair-sum bound $S T \le (n - 1)(\sum x_i^c)^2$, Walecki's $(n - 1)$-cycle decomposition for odd $n \ge 3$, explicit covers for $n = 2$ and $n = 8$, the $10$-cycle double cover for $n = 6$, non-existence of $(n - 1)$-cycle decompositions for $n \in \{4, 6\}$, Tillson's (1980) $(n - 1)$-cycle decomposition for all even $n \ge 10$, unconditional existence of a valid rearrangement for every $n \ge 0$ in the triangle region (`thm_arrangement_exists`), and the unconditional Lebesgue volume bounds $\operatorname{vol}\lambda(R) \ge \operatorname{vol}R / (n - 1)$ ($n \ne 6$) and $\operatorname{vol}\lambda(R) \ge \operatorname{vol}R / 10$ ($n = 6$) for all $n \ge 2$ (`thm_arrangement_volume`).

Section 8 presents numerical optimization experiments (Nelder–Mead and BFGS) supporting Conjecture 1.3 and contains no formal mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Equations (1.1), (1.3)–(1.4), Conjecture 1.3) | [`Defs.lean`](Papers/arxiv_2610_33653/Defs.lean) | `cyclicSum`, `HoldsFor`, `thresholdN`, `starCond`, `thresholdNStar`, `InTriangleRegion`, `ArrangementConjecture`, `holdsFor_of_add_eq_one` |
| Section 1 (Theorem 1.2), Section 4 (Proposition 4.1, Corollary 4.2, Lemma 4.3) | [`SpectralUpper.lean`](Papers/arxiv_2610_33653/SpectralUpper.lean) | `holdsFor_of_holdsFor_succ`, `thresholdN_le_thresholdNStar`, `thresholdN_lt_top_of_add_ne_one`, `thresholdN_zero_left`, `thresholdN_zero_right`, `le_max_one_div_of_holdsFor`, `four_le_thresholdNStar_iff` |
| Section 3 (Proposition 3.1, Equation (3.1)) | [`CaseFour.lean`](Papers/arxiv_2610_33653/CaseFour.lean) | `prop_n4_ineq`, `holdsFor_four`, `prop_n4_eq_iff` |
| Section 5.3 & Appendix A (polynomial certificates) | [`BernsteinCert.lean`](Papers/arxiv_2610_33653/BernsteinCert.lean) | `sturmPolyNonneg`, `bernsteinBoxNonneg`, `eval_nonneg_of_sturmPolyNonneg`, `eval_nonneg_of_bernsteinBoxNonneg` |
| Section 5.1–5.2 (Lemma 5.1, Lemma 5.3, Equations (5.1)–(5.2)) | [`CaseEightSpec.lean`](Papers/arxiv_2610_33653/CaseEightSpec.lean) | `phi8`, `kappa0`, `prop_split_eight`, `SatisfiesPropertyC`, `lem_lagrange_eight` |
| Section 5.3 (44 tuple shapes) | [`CaseEightShapes.lean`](Papers/arxiv_2610_33653/CaseEightShapes.lean) | `TupleShape`, `mkVec8Sq`, `exists_perm_tupleShape`, `shapePoly` |
| Section 5.3 & Appendix A ($n = 8$ box data) | [`CaseEightBoxes.lean`](Papers/arxiv_2610_33653/CaseEightBoxes.lean) | `BoxCert8`, `allCasesVerified8` |
| Section 5.3 & Appendix A (certificate soundness) | [`CaseEightEngine.lean`](Papers/arxiv_2610_33653/CaseEightEngine.lean) | `shapePoly_pos_of_cert` |
| Section 5.3 (Remark 5.4, $n = 7$ box data) | [`CaseSevenBoxes.lean`](Papers/arxiv_2610_33653/CaseSevenBoxes.lean) | `n7Const_1_0` .. `n7FactorOne_6_1` |
| Section 5.3 (Remark 5.4, 28 symmetric cases) | [`CaseSevenShapes.lean`](Papers/arxiv_2610_33653/CaseSevenShapes.lean) | `phi7`, `n7Vec`, `n7_all_nonneg` |
| Section 1 (Theorem 1.1), Section 5.3 (Remark 5.4) | [`CaseEightVerify.lean`](Papers/arxiv_2610_33653/CaseEightVerify.lean) | `phi8_nonneg_of_propertyC`, `holdsFor_one_one_eight`, `thresholdN_one_one_eq_eight`, `thm_N11_eq_iff`, `lem_spectral_symm_seven`, `holdsFor_seven_of_symm` |
| Section 1 (Theorem 1.4), Sections 2 & 6 (power means, Karamata's inequality, completeness limit) | [`Rays.lean`](Papers/arxiv_2610_33653/Rays.lean) | `powerMean`, `powerMean_rpow_inv_mono`, `convexOn_log_powerMean`, `karamata_power_sum_three`, `thresholdN_ray_antitone`, `thresholdN_ray_monotone`, `tendsto_excessSup_zero` |
| Section 7 (Lemma 7.2) | [`HamiltonCycles.lean`](Papers/arxiv_2610_33653/HamiltonCycles.lean) | `IsDirectedCycleCover`, `exists_directedCycleCover_two`, `exists_directedCycleCover_six`, `exists_directedCycleCover_eight`, `not_exists_directedCycleCover_four_one`, `not_exists_directedCycleCover_six_one`, `exists_directedCycleCover_odd` |
| Section 7 (Lemma 7.2, Tillson cycles) | [`TillsonCycles.lean`](Papers/arxiv_2610_33653/TillsonCycles.lean) | `zigzagRaw`, `tillsonRaw`, `tillsonDirPerm` |
| Section 7 (Lemma 7.2, endpoint & step-2 inverses) | [`TillsonEndpointInv.lean`](Papers/arxiv_2610_33653/TillsonEndpointInv.lean) | `endpointArcInv_spec`, `dTwoArcInv_spec` |
| Section 7 (Lemma 7.2, Tillson decomposition) | [`TillsonDecomposition.lean`](Papers/arxiv_2610_33653/TillsonDecomposition.lean) | `exists_directedCycleCover_even_ge_ten`, `exists_directedCycleCover_even`, `lem_hamilton` |
| Section 1 (Theorem 1.6), Section 7 (Proposition 7.1, Equation (7.1)) | [`Arrangements.lean`](Papers/arxiv_2610_33653/Arrangements.lean) | `offDiagPairSum`, `prop_arr_ineq`, `prop_arr_cycleCover`, `thm_arrangement_exists`, `validArrangementSet`, `thm_arrangement_volume` |
| Section 1 (Conjecture 1.3 refutation) | [`ConjectureRefutation.lean`](Papers/arxiv_2610_33653/ConjectureRefutation.lean) | `conjectureWitnessA`, `conjectureWitnessB`, `conjectureWitnessRoots`, `conjectureWitnessTuple`, `conjectureWitnessTuple_pos`, `not_holdsFor_conjectureWitness_three`, `thresholdNStar_conjectureWitness_eq_three`, `thresholdN_conjectureWitness_le_two`, `thresholdN_conjectureWitness_lt_thresholdNStar`, `not_arrangementConjecture` |

## Formalization Notes

### Counterexample to Conjecture 1.3 (`ArrangementConjecture`, Section 1 & Section 8)

- **Compiled source**: `arrangement_revised.tex` (`arXiv:2610.33653v1`, Section 1 `\label{conj:main}` and Section 8 `\label{sec:conj}`).
- **Finding**: Conjecture 1.3 asserts that $N(a, b) = N^*(a, b)$ for all $a, b \ge 0$ with $a + b \ne 1$ (`ArrangementConjecture` in `Defs.lean`). This conjecture is **false**, witnessed by an explicit strictly positive $n = 3$ tuple (`ConjectureRefutation.lean`):
  - **Parameters**: $a = 17/8$, $b = 1/8$ (`conjectureWitnessA`, `conjectureWitnessB`), so $a, b > 0$, $a + b = 9/4 \ne 1$, and $c = (a + b + 1)/2 = 13/8$.
  - **Spectral bound**: $(a + b - 1)^2 / (8ab) = 25/34 \le 3/4 = \sin^2(\pi/3)$ while $25/34 > 1/2 = \sin^2(\pi/4)$, yielding $N^*(17/8, 1/8) = 3$ (`thresholdNStar_conjectureWitness_eq_three`).
  - **Explicit $n = 3$ counterexample**: Taking $x_i = r_i^{16}$ with $(r_1, r_2, r_3) = (10064, 10000, 9936)$ (`conjectureWitnessRoots`, `conjectureWitnessTuple`, `conjectureWitnessTuple_pos`) reduces all real powers to exact positive integers ($x_i^a = r_i^{34}$, $x_i^b = r_i^2$, $x_i^c = r_i^{26}$) and yields $\sum x_i \sum x_i^a x_{i+1}^b > (\sum x_i^c)^2$ (`not_holdsFor_conjectureWitness_three`).
  - **Consequence**: Combined with downward closure of `HoldsFor` (`holdsFor_of_le` in `SpectralUpper.lean`), this proves $N(17/8, 1/8) \le 2 < 3 = N^*(17/8, 1/8)$ (`thresholdN_conjectureWitness_le_two`, `thresholdN_conjectureWitness_lt_thresholdNStar`) and refutes `ArrangementConjecture` (`not_arrangementConjecture`).

## Source & Attribution

- **Title:** *A new arrangement inequality (revised and extended version)*
- **Creator:** Mohammad Javaheri
- **Identifier:** `arXiv:2610.33653v1` (<https://arxiv.org/abs/2610.33653>); earlier version: M. Javaheri, *A new arrangement inequality*, J. Inequal. Pure Appl. Math. 7 (2006), no. 5, Article 162
- **Copyright Notice:** Copyright © 2026 Mohammad Javaheri (retained under CC BY 4.0)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see Section 5 of the CC BY 4.0 legal code)
- **Adaptation Notice:** This directory contains an adapted (AI-generated Lean 4) formalization translating the mathematical definitions, statements, and proofs of the source paper into Lean 4; no endorsement by or affiliation with the original author or copyright holders is implied.
