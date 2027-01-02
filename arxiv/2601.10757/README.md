# Rank Duality of Circulant Matrices from Primitive Roots

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenichi Takemura, *Rank Duality of Circulant Matrices from Primitive Roots* (`arXiv:2601.10757v1`).

## Source & Attribution

- **Title**: *Rank Duality of Circulant Matrices from Primitive Roots*
- **Author(s)**: Kenichi Takemura
- **Copyright**: Copyright © 2026 Kenichi Takemura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10757 (`arXiv:2601.10757v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (the paper's open conjecture on the Smith normal form diagonal $\mathrm{diag}(1, p, \dots, p, 0, \dots, 0)$ of $T_p$ for odd primes $p$, `main.tex`, Section 7, lines 340–346, is stated as a standalone `Prop` in `Papers.arxiv_2601_10757.smithNormalFormConjecture` without being assumed as a hypothesis or axiom; the $p = 5, 7, 11$ cases are proved unconditionally, and the general conjecture is formally **refuted** at the minimal counterexample prime $p = 23, g = 5$ in `Papers.arxiv_2601_10757.not_smithNormalFormConjecture` (`Papers/arxiv_2601_10757/ConjectureRefutation.lean`)).

## Overview

For an odd prime $p$ and a primitive root $g$ modulo $p$, let $(a_0, a_1, \dots, a_{p-2})$ be the canonical integer representatives in $\{1, \dots, p - 1\}$ of $(1, g, \dots, g^{p-2}) \bmod p$, and let $T_p = \mathrm{circ}(a_0, \dots, a_{p-2})$ be the $(p - 1) \times (p - 1)$ circulant matrix with first row $(a_0, \dots, a_{p-2})$ and right-shifted subsequent rows.

This formalization establishes the paper's main rank duality theorem and all supporting results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **First-Moment Character Sums (Section 3 & Appendix, Lemma 1)**:
   - $G(1) = -1$, $G(\chi) \neq 0$ for every multiplicative character $\chi$, and $\|G(\chi)\| = \sqrt{p}$ for $\chi \neq 1$ (`gaussSum_one_eq_neg_one`, `gaussSum_ne_zero_of_all`, `norm_gaussSum_eq_sqrt_prime`).
   - $S(\chi_0) = \sum_{x=1}^{p-1} x = \frac{p(p-1)}{2} \neq 0$ (`firstMoment_trivial`, `firstMoment_trivial_ne_zero`, `firstMoment_primRootChar_zero`, `firstMoment_primRootChar_zero_ne_zero`).
   - $S(\chi_k) = 0$ for every nontrivial even character ($k \neq 0$ even) via the reflection $x \mapsto -x$ (`firstMoment_parity_eq`, `firstMoment_eq_zero_of_even`, `firstMoment_eq_zero_iff_even_of_ne_one`, `firstMoment_primRootChar_eq_zero_of_even`).
   - $S(\chi) = \frac{i p}{\pi} G(\chi) L(1, \chi^{-1}) \neq 0$ for every odd Dirichlet character $\chi$ modulo $p$ (`firstMoment_odd_eq_dirichletL`, `firstMoment_ne_zero_of_odd`, `firstMoment_ne_zero_iff_odd_of_ne_one`, `firstMoment_primRootChar_ne_zero_of_odd`), together with explicit $p = 5$ counterexamples and universal refutations (`lemma_gauss_odd_counterexample`, `lemma_gauss_odd_witness`, `not_forall_firstMoment_odd_eq_gauss_ratio`, `not_forall_jacobiSum_odd_eq_neg_char_gauss_ratio`) resolving the closed-form Gauss-sum expression in Lemma 1(2) (see `## Formalization Notes` below).
   - The Jacobi–Gauss sum convolution identity $J(\chi, \psi) = G(\chi)G(\psi)/G(\chi\psi)$ for $\chi\psi \neq 1$ (`gaussSum_mul_eq_jacobiSum_mul_gaussSum`, `jacobiSum_eq_gaussSum_div`).
2. **Spectral Count & Rank Duality (Sections 3–4, Corollary 1 & Theorem 1)**:
   - Discrete Fourier diagonalization $F^{-1} T_p F = \mathrm{diag}(S(\chi_0), \dots, S(\chi_{p-2}))$ and complex eigenvalue membership (`primRootCirculantComplex_conj_fourierVandermonde`, `hasEigenvalue_primRootCirculantComplex`, `charpoly_primRootCirculantComplex`, `roots_charpoly_primRootCirculantComplex`).
   - Exactly $(p + 1)/2$ nonzero eigenvalues among $S(\chi_0), \dots, S(\chi_{p-2})$ (`card_nonzero_primRootCirculantEigenvalues`), giving $\mathrm{rank}_{\mathbb{C}}(T_p) = \mathrm{rank}_{\mathbb{R}}(T_p) = (p + 1)/2$ (`rank_primRootCirculantComplex`, `rank_primRootCirculantReal`, `rank_real_eq_rank_complex_primRootCirculant`).
   - Row proportionality $R_i = g^{-i} R_0$ modulo $p$ (`primRootCirculantZMod_row_eq_smul`, `primRootCirculantZMod_five_two_row_one_ne_g_smul`), giving $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$ (`rank_primRootCirculantZMod`) and the combined rank duality (`rank_duality_primRootCirculant`, `standing_hypotheses_witness`).
3. **Numerical Examples, Applications & Small-$p$ Witnesses (Sections 5–7)**:
   - Explicit verification at $p = 5, g = 2$, $p = 7, g = 3$, and $p = 11, g = 2$ (`primRootCirculantNat_five_two`, `rank_primRootCirculantReal_five_two`, `rank_primRootCirculantZMod_five_two`, `rank_primRootCirculantReal_seven_three`, `rank_primRootCirculantReal_eleven_two`).
   - Coding-theoretic properties over $\mathbb{F}_p$: the 1-dimensional code generated by $T_p \bmod p$, full Hamming weight and pairwise distance $p - 1$ for nonzero/distinct codewords, the $p = 5$ specialization $C = \{(c, 2c, 4c, 3c) \mid c \in \mathbb{F}_5\}$ with minimum distance $4$, and block-diagonal $m$-copy code dimension $m$ with full block weight $p - 1$ (`finrank_primRootCodeZMod`, `hammingNorm_eq_sub_one_of_mem_primRootCodeZMod`, `hammingDist_eq_sub_one_of_mem_primRootCodeZMod`, `primRootCodeZMod_five_two_hammingDist`, `finrank_blockDiagonalPrimRootCodeZMod`, `hammingNorm_block_eq_sub_one_of_mem_blockDiagonalPrimRootCodeZMod`).
   - Spectral graph zero-eigenspace dimension and multiplicity $(p - 3)/2$, plus $m$-block concatenation rank $m(p + 1)/2$ and zero-eigenspace dimension $m(p - 3)/2$ (`finrank_ker_primRootCirculantReal`, `card_zero_primRootCirculantEigenvalues`, `rank_blockDiagonal_primRootCirculantReal`, `finrank_ker_blockDiagonal_primRootCirculantReal`).
   - Unimodular integer Smith normal form equivalences $U T_p V = \mathrm{diag}(1, p, \dots, p, 0, \dots, 0)$ for $p = 5, 7, 11$ and the general open Smith normal form conjecture (`smithNormalForm_witness_five_two`, `smithNormalForm_witness_seven_three`, `smithNormalForm_witness_eleven_two`, `smithNormalFormConjecture`).

## Formalization Notes

1. **Odd-character closed-form expression in Lemma 1(2) (`main.tex:128, 186, 192`, `arXiv:2601.10757v1`)**:
   - **Source statement**: For a nontrivial odd Dirichlet character $\chi$ modulo an odd prime $p$ ($\chi(-1) = -1$) and the quadratic (Legendre) character $\rho$ modulo $p$, Lemma 1(2) writes $S(\chi) = -G(\chi)\,G(\chi\rho)/G(\rho)$ (`main.tex:128, 192`) via $J(\chi, \rho) = -\chi(-1)\,G(\chi)\,G(\chi\rho)/G(\rho)$ (`main.tex:186`).
   - **Observation**: Since $|G(\psi)|^2 = p$ for every nontrivial character $\psi$ modulo $p$, the expression $-G(\chi)\,G(\chi\rho)/G(\rho)$ has squared modulus $p$ whenever $\chi, \rho, \chi\rho$ are nontrivial, whereas $S(\chi)$ need not have squared modulus $p$. In the paper's primary example $p = 5$, $g = 2$, $k = 1$ (`main.tex:244`), $(a_0, a_1, a_2, a_3) = (1, 2, 4, 3)$ and $\chi_1(g^j) = i^j$, giving $S(\chi_1) = 1 + 2i - 4 - 3i = -3 - i$ with $|S(\chi_1)|^2 = 10 \neq 5 = |-G(\chi_1)\,G(\chi_1\rho)/G(\rho)|^2$, and $J(\chi_1, \rho) = 1 + 2i \neq -\chi_1(-1)\,G(\chi_1)\,G(\chi_1\rho)/G(\rho)$.
   - **Formalization resolution**: Both counterexamples and universal refutations are proved under standard Lean axioms in `Papers.arxiv_2601_10757.lemma_gauss_odd_counterexample`, `Papers.arxiv_2601_10757.lemma_gauss_odd_witness`, `Papers.arxiv_2601_10757.not_forall_firstMoment_odd_eq_gauss_ratio`, and `Papers.arxiv_2601_10757.not_forall_jacobiSum_odd_eq_neg_char_gauss_ratio` (`Papers/arxiv_2601_10757/GaussJacobi.lean`). The exact classical evaluation $S(\chi) = \frac{i p}{\pi} G(\chi) L(1, \chi^{-1})$ is proved in `Papers.arxiv_2601_10757.firstMoment_odd_eq_dirichletL`, establishing the nonvanishing conclusion $S(\chi) \neq 0$ unconditionally (`firstMoment_ne_zero_of_odd`, `firstMoment_ne_zero_iff_odd_of_ne_one`, `firstMoment_primRootChar_ne_zero_of_odd`) so that Corollary 1, Theorem 1, and all downstream results hold unconditionally.
2. **Row-scaling exponent in the proof of Theorem 1(2) (`main.tex:237`, `arXiv:2601.10757v1`)**:
   - **Source proof step**: Under the right cyclic shift definition of $T_p$ (`main.tex:73`, illustrated by $T_5$ at `main.tex:248–253`), the proof of Theorem 1(2) writes $R_j = g^{j-1} R_1$ (`main.tex:237`).
   - **Observation & resolution**: Right cyclic shifting multiplies the first row by $g^{-i}$ rather than $g^i$ (for $p = 5, g = 2$, row $1$ is $(3, 1, 2, 4) = 2^{-1} R_0 \neq 2 R_0 = (2, 4, 3, 1)$, verified in `Papers.arxiv_2601_10757.primRootCirculantZMod_five_two_row_one_ne_g_smul`). The exact right-shift relation $R_i = g^{-i} R_0$ is proved in `Papers.arxiv_2601_10757.primRootCirculantZMod_row_eq_smul` (`Papers/arxiv_2601_10757/RankDuality.lean`), yielding $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$ unchanged (`rank_primRootCirculantZMod`).
3. **Refutation of the Section 7 Smith normal form conjecture (`main.tex:340–346`, `arXiv:2601.10757v1`)**:
   - **Source conjecture**: Section 7 conjectures that for every odd prime $p$ and primitive root $g \bmod p$, the Smith normal form of $T_p$ is $\mathrm{diag}(1, p, \dots, p, 0, \dots, 0)$ with $(p - 1)/2$ copies of $p$ (`Papers.arxiv_2601_10757.smithNormalFormConjecture`).
   - **Counterexample & formal proof**: At the minimal counterexample prime $p = 23$ with primitive root $g = 5$ (reflecting the first nontrivial relative cyclotomic class number $h^-(\mathbb{Q}(\zeta_{23})) = 3$, giving invariant factor $69 = 3 \cdot 23$), the reduction of $T_{23}$ modulo $3$ annihilates an explicit linearly independent family of $11$ vectors over $\mathbb{F}_3$, so $\operatorname{rank}_{\mathbb{F}_3}(T_{23}) \le 11 < 12 = \operatorname{rank}_{\mathbb{F}_3}(\mathrm{diag}(1, 23, \dots, 23, 0, \dots, 0))$. Because integer unimodular equivalence preserves rank modulo $3$, `Papers/arxiv_2601_10757/ConjectureRefutation.lean` proves `not_smithEquivalent_primRootCirculantNat_twentyThree_five` and `not_smithNormalFormConjecture : ¬ smithNormalFormConjecture` under standard Lean axioms.

## Module Map

- [Papers/arxiv_2601_10757.lean](Papers/arxiv_2601_10757/): Top-level export module.
- [Papers/arxiv_2601_10757/Defs.lean](Papers/arxiv_2601_10757/Defs.lean): Primitive-root residue sequence $a_j$, circulant matrices $T_p$ over $\mathbb{N}, \mathbb{R}, \mathbb{C}, \mathbb{F}_p$, discrete logarithm isomorphism, multiplicative characters $\chi_k$, and the first moment $S(\chi)$.
- [Papers/arxiv_2601_10757/GaussJacobi.lean](Papers/arxiv_2601_10757/GaussJacobi.lean): Gauss sum nonvanishing/modulus, Jacobi–Gauss sum relation, Lemma 1 evaluation and nonvanishing of $S(\chi_k)$, and $p = 5$ counterexamples/universal refutations for the closed-form ratios in Lemma 1(2).
- [Papers/arxiv_2601_10757/RankDuality.lean](Papers/arxiv_2601_10757/RankDuality.lean): Discrete Fourier diagonalization, Corollary 1 eigenvalue count, row proportionality over $\mathbb{F}_p$, and Theorem 1 rank duality.
- [Papers/arxiv_2601_10757/ExamplesAndApplications.lean](Papers/arxiv_2601_10757/ExamplesAndApplications.lean): Section 5 examples ($p = 5, 7, 11$), Section 6 coding-theoretic and spectral graph applications, Section 7 Smith normal form witnesses ($p = 5, 7, 11$) and open conjecture, and standing-hypothesis non-vacuity witness.
- [Papers/arxiv_2601_10757/ConjectureRefutation.lean](Papers/arxiv_2601_10757/ConjectureRefutation.lean): Explicit $p = 23, g = 5$ mod-$3$ rank certificate (`witness_circulant_kernel_certificate`) refuting Section 7 `smithNormalFormConjecture` (`not_smithNormalFormConjecture`).
- [Papers/arxiv_2601_10757/formalization.yaml](formalization.yaml): Machine-readable formalization metadata (`v0.4`).
