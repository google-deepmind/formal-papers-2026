# Formalization of `arXiv:2610.22693v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Thomas Nagler, *Optimal approximation of smooth functions by ReLU neural networks*,
arXiv:2610.22693v1 (2026).

This package formalizes the paper's main results: Theorem 3.1 (approximation of
Hölder-smooth functions on `[0,1]^D` by deep ReLU networks at rate `(N² L² log N)^{-s/D}`)
with every proposition and lemma of its proof (Section 4, Appendices A and B), the lower
bound and entropy optimality (Theorem 3.2, Corollary 3.3, Appendix C), and the regression
result (Theorem 3.4). Results that the paper cites from the literature are proved here as
well (see the Formalization Notes).

## Source & Attribution

- **Source:** <https://arxiv.org/abs/2610.22693v1>
- **Author:** Thomas Nagler (who also took part in this formalization)
- **License:** arXiv.org perpetual, non-exclusive license 1.0
  (`LicenseRef-arXiv-nonexclusive-distrib-1.0`,
  <https://arxiv.org/licenses/nonexclusive-distrib/1.0/>); the Lean 4 formalization is
  licensed under Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 3.1 (Approximation) | `Papers.arxiv_2610_22693.approximation` |
| Theorem 3.1, `A` and `C` polynomial in `D` | `Papers.arxiv_2610_22693.approximation_poly` |
| Theorem 3.2 (Lower bound) | `Papers.arxiv_2610_22693.lowerBound` |
| Corollary 3.3 (Entropy optimality) | `Papers.arxiv_2610_22693.entropyOptimality` |
| Corollary 3.3, for any constants `A`, `C` | `Papers.arxiv_2610_22693.entropyOptimality_of_constants` |
| Theorem 3.4 (Optimal regression) | `Papers.arxiv_2610_22693.regression` |
| Theorem 3.4, for any constants satisfying Theorem 3.1 | `Papers.arxiv_2610_22693.regression_of_approxError` |

## Section map

All declarations live in `namespace Papers.arxiv_2610_22693`, in
`Papers/arxiv_2610_22693/`.

| Paper | Lean declaration | File |
| :--- | :--- | :--- |
| Definition 2.1 (Hölder class) | `holderClass`, `multiIndexPartial` | `Defs.lean` |
| Definition 2.2 (network class `𝓕_{d₀,d₁}(N,L,B)`) | `fnnClass`, `scalarFnnClass` | `Defs.lean` |
| Rate `ε_{N,L}` | `approxRate` (basic facts in `Rate.lean`) | `Defs.lean` |
| Definition 2.3 (covering number and entropy) | `cubeDist`, `coveringNumber`, `metricEntropy` | `Entropy.lean` |
| Uniform approximation error `sup_f inf_g ‖f − g‖_∞`; scalar network functions | `approxError`, `netFns` | `Entropy.lean` |
| Lemma A.1 (i)–(iv) (network calculus) | `fnnClass_parallel`, `fnnClass_comp`, `fnnClass_pad`, `fnnClass_affineComb` | `NetworkCalculus.lean` |
| Lemma A.2 (magnitude-to-width transfer) | `fnnClass_subset_magnitudeWidth` | `NetworkCalculus.lean` |
| Lemma A.3 (ReLU realization of CPwL functions) | `exists_fnnClass_cpwl` | `Gadgets.lean` |
| Lemma A.4 (maximum and max-norm networks) | `exists_fnnClass_max`, `exists_fnnClass_supNorm` | `Gadgets.lean` |
| Lemma A.5 (median network) | `exists_fnnClass_median` | `Gadgets.lean` |
| Lemma A.6 (scalar amplification) | `exists_fnnClass_amplification` | `Gadgets.lean` |
| Lemma A.7 (clipping network) | `exists_fnnClass_clip` | `Gadgets.lean` |
| Lemma A.8 (i)–(iii) (discrete selection networks) | `exists_fnnClass_eqIndicator`, `exists_fnnClass_gate`, `exists_fnnClass_rowSelect` | `Gadgets.lean` |
| Lemma B.1 (two-layer interpolation) | `cpwlInterp_mem_twoLayer` | `PiecewiseLinear.lean` |
| Proposition 4.1 (piecewise-linear interpolation) | `cpwlInterp_mem` | `PiecewiseLinear.lean` |
| Proposition 4.2 (digit extraction) | `digitExtraction` | `DigitExtraction.lean` |
| Lemma B.2 (block evaluator) | `blockEvaluator` | `PointFitting.lean` |
| Proposition 4.3 (smooth point fitting) | `smoothPointFitting` | `PointFitting.lean` |
| Proposition 4.4 (smooth flattening of Taylor arrays) | `smoothFlattening` | `Flattening.lean` |
| Proposition 4.5 (simultaneous Taylor-coefficient retrieval) | `coefficientRetrieval` | `CoefficientRetrieval.lean` |
| Lemma B.3 (approximation of `x²`) | `squareApprox` | `Monomials.lean` |
| Proposition 4.6 (monomial networks) | `monomialApprox` | `Monomials.lean` |
| Proposition 4.7 (localization) | `localization` | `Localization.lean` |
| Proposition 4.8 (median smoothing) | `medianSmoothing` | `MedianSmoothing.lean` |
| Network bookkeeping for Theorem 3.1 (linear-cost stacking and sums) | `IsNet`, `PolyBd` | `NetFamily.lean` |
| Theorem 3.1 (approximation) | `approximation`, `approximation_poly` | `Main.lean` |
| Lemma C.1 (approximation and entropy) | `coveringNumber_le_of_approxError` | `Entropy.lean` |
| Hölder-ball entropy lower bound (cited in App. C, Polyanskiy–Wu Thm. 27.14) | `holderClass_metricEntropy_ge` | `HolderEntropy.lean` |
| Network covering bound (cited in App. C, Ou–Bölcskei Thm. 2.1) | `netFns_metricEntropy_le` | `NetworkEntropy.lean` |
| Theorem 3.2 (lower bound) | `lowerBound` | `LowerBound.lean` |
| Corollary 3.3 (entropy optimality) | `entropyOptimality`, `entropyOptimality_of_constants` | `EntropyOptimality.lean` |
| Regression model of Section 3.2 (sample, empirical risk, `L₂(P)` distance) | `Sample`, `sampleLaw`, `empRisk`, `l2DistSq` | `OracleInequality.lean` |
| Oracle inequality (replaces the cited Ou–Bölcskei Thm. 4.1) | `oracleInequality` | `OracleInequality.lean` |
| Clipped class `𝓖_n`, rate `r_n` | `clippedNetFns`, `regRate` | `Regression.lean` |
| Theorem 3.4 (optimal regression) | `regression`, `regression_of_approxError` | `Regression.lean` |
| Non-vacuity witnesses | see `Witnesses.lean` | `Witnesses.lean` |

## Formalization Notes

These notes record the main deviations from the paper's statements. They are not claims of
errors in the paper.

- **Lemma A.1 (i).** `fnnClass_parallel` assumes that the coordinate selections `π₁`, `π₂`
  are injective, as in every use in the paper.
- **Cited results.** The results the paper cites are proved here:
  the entropy lower bound for the Hölder ball (`holderClass_metricEntropy_ge`;
  Polyanskiy–Wu, Thm. 27.14), the covering bound for network classes
  (`netFns_metricEntropy_le`; Ou–Bölcskei, Thm. 2.1, for `N ≥ 2`, `L ≥ 1`), and an oracle
  inequality for approximate empirical risk minimizers (`oracleInequality`), which replaces
  Ou–Bölcskei, Thm. 4.1. The oracle inequality allows sub-Gaussian noise and any uniformly
  bounded class with a finite sup-norm cover. 
- **Theorem 3.4, measurability.** The paper implicitly assumes that the estimator `f̂` is
  measurable. The Lean statement assumes no measurability. It gives a measurable `U` with
  `‖f̂ − f₀‖²_{L₂(P)} ≤ U` almost surely and `∫ U ≤ C r_n²`, a bound on the outer
  expectation. For measurable `f̂` this is the paper's bound.
- **Theorem 3.4, constants.** The balance condition reads
  `n^{D/(2s+D)} ≤ N² L² log N ≤ K n^{D/(2s+D)}`, and the constant `C` depends on `s`, `D`,
  `γ` and `K`. The paper's "depends only on `s`, `D`, and `γ`" treats the `≲` in the balance
  condition as a fixed constant.

## Differences from the paper's proofs

The Lean proofs follow the paper's proofs except at the points below; the statements are
unchanged. Smaller differences (constants, radii, local reformulations) are noted in the module
docstrings.

- **Lemma B.2, output selection.** Instead of the index clip `i_q(k)`, the row-select network
  (Lemma A.8 (iii)) and the gate (Lemma A.8 (ii)), each segment computes the `q` candidates
  `Y(1), …, Y(q)` as affine maps, clips each to `[−H, H]`, gates it with a one-layer indicator
  `1_{k=i}`, and sums. This needs only `|ȳ_k| ≤ H`. Lemma A.8 is formalized but not used.
- **Theorem 3.1, coefficient times monomial.** The paper's `φ_prod` uses the multiplication
  network from the proof of Proposition 4.6 and `φ_mon ≥ 0`, neither of which Proposition 4.6
  states. The Lean proof uses only the statement: with `c = (clip_{[−1,1]}(a) + 1)/2 ∈ [0, 1]`,
  `(2c − 1) u^α = 2 (u, c)^{(α,1)} − (u, c)^{(α,0)}` is a difference of two monomials in `D + 1`
  variables of degree at most `⌈s⌉`.
- **Theorem 3.1, grid size.** `K = K₁ K₂` with `K₁ = ⌊(N² L)^{1/D}⌋` and `K₂ = ⌊(L q)^{1/D}⌋` for
  every `D`, instead of separate choices for `D = 1` and `D ≥ 2`. Then `K₁, K₂ ≤ N² L`, as
  Proposition 4.7 requires, and `K^D ≤ N² L² q ≤ (4K)^D`.
