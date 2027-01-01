# Computational Framework for Bézier Distributions (`arXiv:2606.23841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, optimization reformulations, approximation guarantees, first-order algorithms, convolution identities, and stochastic shortest-path pruning conditions in Esteban Leiva, Andrés L. Medaglia, and Luis F. Zuluaga, *"Computational Framework for Bézier Distributions"* (`arXiv:2606.23841v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Computational Framework for Bézier Distributions*
- **Author(s)**: Esteban Leiva, Andrés L. Medaglia, Luis F. Zuluaga
- **Copyright**: Copyright © 2026 Esteban Leiva, Andrés L. Medaglia, Luis F. Zuluaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23841 (`arXiv:2606.23841v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All mathematical statements from Sections 2, 3, 4, 5, and 8 (and Appendices A–B) of `arXiv:2606.23841v1` are formalized inside `namespace Papers.arxiv_2606_23841` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Bézier distributions & densities)**: Degree-$n$ planar Bézier curves, endpoint interpolation, forward control-point differences, closed-form derivatives $P_x'$, $P_z'$, parametric PDFs, linear independence of the Bernstein polynomial basis, Bézier probability measures, CDFs, PDFs, and fundamental-theorem-of-calculus differentiability $F_X'(u) = f_X(u)$.
- **Section 3.1 (Asymptotically lossless monotone restriction)**: Valid Bézier CDF parameter set $\mathcal{S}_n$, monotone control-point restriction $\mathcal{C}_n = \mathcal{C}_{n,x} \times \mathcal{C}_{n,z}$, inner inclusion $\mathcal{C}_n \subseteq \mathcal{S}_n$ (Lemma 1), strictness counterexample at degree $3$ (Example 1), uniform $\mathcal{O}(1/n)$ approximation bound $\sup_{t \in [0,1]} \|\mathbf{P}(t) - \tilde{\mathbf{P}}(t)\|_\infty \le \kappa / (8 n)$ (Theorem 1), and empirical MSE gap bound $(1 + \rho)\kappa / (4 n)$ (Corollary 1).
- **Section 3.2 (Orthogonal projection onto $\mathcal{C}$)**: Cartesian product decoupling $\Pi_{\mathcal{C}}(\mathbf{a}, \mathbf{b}) = (\Pi_{\mathcal{C}_x}(\mathbf{a}), \Pi_{\mathcal{C}_z}(\mathbf{b}))$ and exact equivalence between $(n + 1)$-variable boundary-pinned isotonic regression and $(n - 1)$-variable bounded isotonic regression (Proposition 1).
- **Section 3.3 (Projected gradient descent for fixed-$x$ MSE)**: Fixed-$x$ convex quadratic least-squares problem, empirical quantile initialization, closed-form gradient and Hessian, spectral smoothness constant $\beta = \frac{2}{m}\lambda_{\max}(\mathbf{B}^\top \mathbf{B})$, Algorithm 1 (PGD) with step-size $\eta = 1/\beta$, $\mathcal{O}(1/N)$ sublinear convergence rate, and $N = \mathcal{O}(1/\varepsilon)$ iteration complexity.
- **Section 4 (Maximum likelihood estimation & relative smoothness)**: Negative log-likelihood objective, simplex reparametrization $w_i = \Delta z_i$ onto $\Delta^{n-1}$, gradient and Hessian of $l(\mathbf{w})$, proof that $\nabla l$ fails to be globally Euclidean Lipschitz on $\mathrm{int}(\Delta^{n-1})$, relative smoothness (Definition 1), $m$-relative smoothness of $l(\mathbf{w})$ with respect to the Burg barrier $h(\mathbf{w}) = -\sum_{i=0}^{n-1} \ln(w_i)$ (Proposition 2), unique Lagrange multiplier $\phi(\lambda^*) = 1$, Algorithm 2 (primal gradient scheme), exact KKT optimality, monotone descent, and $\mathcal{O}(1/N)$ sublinear convergence rate.
- **Section 5 (Convolutions & inverse-transform sampling)**: Inverse-transform quantile map $F_X^{-1} = P_x \circ P_z^{-1}$ and integral identities for the CDF of the sum $X + Y$ of independent Bézier random variables.
- **Section 8 (Data-driven reliable shortest paths)**: Shortest $\alpha$-reliable path (S-$\alpha$RP) optimality definition on networks with independent Bézier edge travel times and soundness of optimistic infeasibility pruning in the pulse algorithm.

Sections 6 and 7 report Python software APIs (`bezierv`) and empirical runtime/accuracy benchmarks on synthetic and Chicago road-network datasets, which are empirical/implementation sections rather than mathematical theorems.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2606_23841/BezierCurve.lean` | `bezierPoly`, `bezierCoord`, `bezierCurve`, `controlDiff`, `deriv_bezierCoord`, `bezierParametricPdf`, `bezierPoly_injective` |
| Sections 2.1 & 3.1 | `Papers/arxiv_2606_23841/BezierDistribution.lean` | `bezierValidSet`, `bezierMonotoneSet`, `strictMonoOn_bezierCoord_snd`, `bezierParamInv`, `bezierMonotoneSet_subset_bezierValidSet`, `counterexample_mem_bezierValidSet_diff_bezierMonotoneSet` |
| Sections 2.1, 3 & 5 | `Papers/arxiv_2606_23841/BezierConvolution.lean` | `bezierMeasure`, `bezierCdf`, `bezierPdf`, `hasDerivAt_bezierCdf`, `bezierQuantile`, `bezierCdf_bezierQuantile`, `bezierQuantile_bezierCdf`, `map_volume_Icc_bezierQuantile_eq_bezierMeasure`, `cdf_add_indepFun_bezier_eq_real_integral`, `bezierMseObj` |
| Section 3.1 | `Papers/arxiv_2606_23841/MonotoneApproximation.lean` | `bernsteinSampleCoords`, `bernsteinSampleCoords_mem_and_sSup_norm_sub_le`, `abs_bezierMseObj_sub_le`, `sInf_bezierRestrictedMseFeasibleSet_le_bezierMseObj_add` |
| Section 3.1 & 7.3 | `Papers/arxiv_2606_23841/MonotoneApproximationWitness.lean` | `bezierCurvatureBound_counterexample`, `bezierPdfLipschitzRatio_counterexample`, `counterexample_bernsteinSampleCoords_rate`, `counterexample_mse_gap_witness` |
| Section 3.2 | `Papers/arxiv_2606_23841/IsotonicProjection.lean` | `isotonicBoxSet`, `monotoneEndpointSet`, `metricProj_monotoneEndpointProdSet`, `isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff`, `metricProj_monotoneEndpointSet_eq_extendEndpoints` |
| Section 3.3 | `Papers/arxiv_2606_23841/ProjectedGradientFitting.lean` | `empiricalQuantileCoords`, `bezierFixedXMseObj`, `bezierFixedXMseGrad`, `bezierFixedXMseHessian`, `bezierFixedXMseSmoothConst`, `hasLipschitzGrad_bezierFixedXMseObj` |
| Section 3.3 | `Papers/arxiv_2606_23841/ProjectedGradientConvergence.lean` | `bezierPgdStep`, `bezierPgdStep_eq_extendEndpoints`, `bezierPgdIter`, `bezierFixedXMseObj_bezierPgdIter_sub_le`, `bezierFixedXMseObj_bezierPgdIter_sub_le_eps`, `bezierFixedXMse_fin2_witness` |
| Section 4.1 | `Papers/arxiv_2606_23841/MaximumLikelihoodRelativeSmooth.lean` | `bezierSimplexNllEffectiveDomain`, `bezierSimplexNllObj`, `bezierSimplexNllObjEReal`, `not_lipschitz_bezierSimplexNllGrad`, `IsRelativelySmoothOn`, `burgBarrier`, `isRelativelySmoothOn_posSimplex_bezierSimplexNllObj` |
| Section 4.1 | `Papers/arxiv_2606_23841/PrimalGradientMle.lean` | `mleDualPhi`, `existsUnique_mleLagrangeMultiplier`, `mlePrimalGradStep`, `mlePrimalGradIter`, `isMinOn_mleBregmanSubproblemObj`, `bezierSimplexNllObj_mlePrimalGradIter_sub_le` |
| Section 8 | `Papers/arxiv_2606_23841/ReliableShortestPath.lean` | `pathCost`, `pathTravelTime`, `IsIndepBezierTravelTime`, `IsAlphaReliablePath`, `IsShortestAlphaReliablePath`, `not_isAlphaReliablePath_append_of_optimistic_lt` |

## Formalization Notes

- **Effective domain and extended-real simplex NLL (`MaximumLikelihoodRelativeSmooth.lean`, Section 4.1)**:
  The real-valued objective `bezierSimplexNllObj` evaluates `Real.log` directly, so Lean's totalization `Real.log 0 = 0` assigns a finite value to zero-likelihood boundary points on the closed simplex `probSimplex n` (which can beat interior points; see #47). The formalization explicitly exposes `bezierSimplexNllEffectiveDomain n t := {w | ∀ j, 0 < ⟪mleCoeffVec n (t j), w⟫_ℝ}` (containing `posSimplex n` when `1 ≤ n` and `∀ j, t j ∈ Set.Icc 0 1`) together with the extended-real objective `bezierSimplexNllObjEReal : ... → EReal`, which agrees with `(bezierSimplexNllObj n t w : EReal)` on `bezierSimplexNllEffectiveDomain n t` and equals `⊤` outside it (`bezierSimplexNllObjEReal_lt_of_mem_of_not_mem`). All interior calculus, convexity, relative smoothness, and primal-gradient convergence theorems already operate on `posSimplex n` / `posOrthant n` and remain unchanged.
