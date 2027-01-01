# Bounded Linear Programs for Data-Driven Optimal Control via Moment-Matching

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrea Martinelli, Lucia Pezzetti, Niklas Schmid, Florian Dörfler, and
John Lygeros, *"Bounded Linear Programs for Data-Driven Optimal Control via Moment-Matching"*,
`arXiv:2608.24709v1` (IEEE Control Systems Letters, vol. 10, pp. 2065–2070, 2026,
DOI `10.1109/LCSYS.2026.3706924`).

## Module Map

- [`Papers/arxiv_2608_24709/WeightedSpace.lean`](Papers/arxiv_2608_24709/WeightedSpace.lean):
  Section II background Banach space — weight functions `WeightFunction`, weighted sup-norm
  spaces `WeightedBoundedFun` and $\mathcal{S}(\mathbf{Z})$ (`WeightedMeasurableFun`), and
  finite weighted total variation measures $\mathcal{M}_+(\mathbf{Z})$ (`IsFiniteWeightedTV`).
- [`Papers/arxiv_2608_24709/BellmanLP.lean`](Papers/arxiv_2608_24709/BellmanLP.lean): Section II —
  discrete-time closed-loop rollouts, discounted value and $Q$-functions, monotonicity and Banach
  contraction of the $Q$-Bellman operator $\mathcal{F}$ on both `WeightedBoundedFun w` and
  $\mathcal{S}(\mathbf{Z}) = \text{WeightedMeasurableFun } w$, unique fixed point $q^\star$,
  greedy policy optimality (Eq. (2)), $c$-almost-everywhere optimality over $\mathcal{M}_+(\mathbf{Z})$
  (Eq. (3)), exact LP reformulation of the Bellman inequality (Eq. (3) ↔ Eq. (4)), and the
  unweighted $w \equiv 1$ specialization.
- [`Papers/arxiv_2608_24709/DataDrivenLP.lean`](Papers/arxiv_2608_24709/DataDrivenLP.lean): Section III and Section IV.A —
  linear feature-span approximation $\mathcal{S}^\phi$ (Eq. (5)), sampled data
  matrix $\mathbf{\Phi}$, feature moment vector $\int_{\mathbf{Z}} \phi(z)\,c(dz)$, primal and
  dual approximate linear programs (Eq. (6), Eq. (8)), weak duality,
  finite primal attainment under boundedness, and Theorem 1 (Eq. (7)) characterizing LP boundedness
  by conic-hull membership.
- [`Papers/arxiv_2608_24709/PolynomialFeatures.lean`](Papers/arxiv_2608_24709/PolynomialFeatures.lean): Section IV.B —
  complete multivariate monomial basis of degree at most $d$, dimension formulas
  $\rho = \binom{n+m+d}{d}$ and $r = \rho(\rho+1)/2$, `svec`/`svecInv` and `vec`/`mat`
  quadratic-form isomorphisms $p(z)^\top Q p(z) = (\mathrm{vec}\,Q)^\top \mathrm{vec}(p(z) p(z)^\top)$,
  and Proposition 1 (Eq. (9)) in both the reduced $r = \rho(\rho+1)/2$ symmetric parameterization
  (`polySymmFeatureMapFin`) and the equivalent $\rho^2$ vectorization (`polyFeatureMapFin`).
- [`Papers/arxiv_2608_24709/MomentMatching.lean`](Papers/arxiv_2608_24709/MomentMatching.lean): Section IV.B and Section V.C
  — Proposition 2 (Eq. (10)) proving equivalence between boundedness of
  the quadratic-feature LP and $\mathrm{mat}(\mathbf{\Phi} \lambda) \succeq 0$ via Schur
  complement covariance and spectral square-root Dirac atoms in both the reduced $(k+1)(k+2)/2$
  symmetric parameterization (`quadSymmFeatureMapFin`) and the $(k+1)^2$ parameterization, including
  finite weighted total variation in $\mathcal{M}_+(\mathbb{R}^k)$ and sharpness of the
  unconstrained domain $\mathbf{Z} = \mathbb{R}^k$ (`exists_posSemidef_no_measure_supportedOn_ball`);
  Proposition 3 (Eq. (11)) proving boundedness under polynomial moment-matching
  $\mathrm{mat}(\mathbf{\Phi} \lambda) = \mathrm{mat}(\mathbf{\Phi}_A \mu)$ with
  discrete Dirac mixture $c = \sum_{j=1}^M \mu_j \delta_{y_j}$ in both parameterizations;
  and $\ell_1$ normalization $\|\tilde{\lambda}\|_1 = 1$.
- [`Papers/arxiv_2608_24709/PolicyExtraction.lean`](Papers/arxiv_2608_24709/PolicyExtraction.lean): Section IV.B and
  Section V.A–B — quadratic-in-input class $\mathcal{S}^{\text{poly}}_{u^2}$, closed-form greedy
  policy extraction $\pi(x) = -Q_{uu}^{-1} Q_{xu}^\top p(x)$ (Proposition 4, Eq. (12)) and linear
  state-feedback specialization when $Q_{uu} \succ 0$, and Section V benchmark dynamics, stage
  costs, and exact origin linearization $\dot{p} = v$, $m\dot{v} = (G - K)p - \xi v + B u$.

## Formalization Notes

- **Weighted sup-norm Banach space and Bellman measurability (`WeightedSpace.lean`, `BellmanLP.lean`, Section II)**:
  Section II works in the weighted sup-norm Banach space $\mathcal{S}(\mathbf{Z})$ of measurable
  functions with finite $w$-weighted sup-norm and the cone $\mathcal{M}_+(\mathbf{Z})$ of positive
  finite measures with finite weighted total variation (Hernández-Lerma and Lasserre, Lemma 2.20 and
  Assumptions 4.2.1–4.2.2). Both `WeightedMeasurableFun w` ($\mathcal{S}(\mathbf{Z})$),
  `WeightedBoundedFun w` (requiring no topology or measurability hypotheses), and
  `IsFiniteWeightedTV c w` ($\mathcal{M}_+(\mathbf{Z})$) are formalized directly without any
  discrete-topology restriction, together with the unweighted $w \equiv 1$ specialization. Because
  pointwise infima over uncountable action spaces $\mathbf{U}$ need not preserve Borel measurability
  without additional semicontinuity/selection structure (Assumptions 4.2.1–4.2.2), the measurable
  Bellman contraction `contractingWith_bellmanOpMeasurable` takes measurability preservation `hF_meas`
  explicitly (discharged unconditionally for countable $\mathbf{U}$ by
  `measurable_bellmanOp_of_countable`), and `measurable_optimalQWeighted_of_iterate` deduces
  measurability of `optimalQWeighted` whenever Bellman iterates remain measurable.
- **Optimal value over summable policies and weighted drift hypothesis (`BellmanLP.lean`, Section II)**:
  Because Lean's real-valued `tsum` assigns `0` to nonsummable series, `optimalValue` now infimizes
  only over policies satisfying `PolicySummable`, preventing divergent policies from undercutting
  finite-cost policies. Companion extended-nonnegative-real definitions `extendedPolicyValue` and
  `extendedOptimalValue` (`ENNReal`) assign `⊤` to divergent nonnegative series
  (`extendedPolicyValue_eq_top_of_not_summable`) and agree with `ENNReal.ofReal (policyValue ...)`
  on summable series (`extendedPolicyValue_eq_ofReal`). In addition,
  `contractingWith_bellmanOpWeighted` and `contractingWith_bellmanOpMeasurable` explicitly require
  the weighted drift bound `w(f(x, u), u') ≤ α * w(x, u)` with `γ * α < 1` (contraction factor
  `γ * α`, rather than bare `γ`); without this drift condition, distinct fixed points can coexist
  in `WeightedMeasurableFun w`.
- **Reduced symmetric parameterization in Propositions 1–3 (`PolynomialFeatures.lean`, `MomentMatching.lean`, Section IV.B)**:
  Proposition 1 (`polySymmDataLP_bounded_iff_exists_nonneg_mat`), Proposition 2
  (`quadSymmDataLP_bounded_iff_exists_posSemidef` and
  `quadSymmDataLP_bounded_iff_exists_posSemidef_weighted`), and Proposition 3
  (`polySymmDataLP_bounded_of_momentMatching`) are formalized directly in the paper's reduced
  $r = \rho(\rho+1)/2$ symmetric parameterization via `Matrix.svec` / `Matrix.svecInv`, alongside the
  equivalent $\rho^2$ matrix vectorization (`polySymmDataLP_bounded_iff_polyDataLP_bounded`).
- **Domain and measure quantification in Proposition 2 (`MomentMatching.lean`, Section IV.B)**:
  For quadratic features $p(z) = [1; z]$, Proposition 2 makes explicit two conditions left implicit
  in the paper's prose: (i) the measure $c \in \mathcal{M}_+(\mathbb{R}^k)$ belongs to the weighted
  cone with finite second moments (`quadDataLP_bounded_iff_exists_posSemidef_weighted` and
  `quadSymmDataLP_bounded_iff_exists_posSemidef_weighted`), and
  (ii) the unconstrained Euclidean domain $\mathbf{Z} = \mathbb{R}^k$. The theorem
  `exists_posSemidef_no_measure_supportedOn_ball` formally verifies that on any nontrivial bounded
  ball $\mathbf{Z} = \{z \in \mathbb{R}^1 : |z_0| \le R\}$ with $R > 0$, there exist in-domain data
  $z_i, z_i^+ \in \mathbf{Z}$ and $\lambda \in \mathbb{R}^2_+ \setminus \{0\}$ with
  $\mathrm{mat}(\mathbf{\Phi}\lambda) \succeq 0$ for which no positive finite measure $c$
  supported on $\mathbf{Z}$ with finite second moments yields a bounded data-driven LP.

## Scope & Verification

All definitions, propositions, and theorems in Sections II–V of `L-CSS_Final_Version.tex` are
formalized in Lean 4 without `sorry` and depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The empirical Monte Carlo simulation plots in Section V
(`Fig. 1` and `Fig. 2`) are numerical illustrations rather than mathematical theorems and are not
formalized as empirical curve claims, whereas the underlying benchmark systems, stage costs,
linearization at the unstable equilibrium, and $\ell_1$ scale normalization are formalized.

## Source & Attribution

- **Title**: *Bounded Linear Programs for Data-Driven Optimal Control via Moment-Matching*
- **Author(s)**: Andrea Martinelli, Lucia Pezzetti, Niklas Schmid, Florian Dorfler, John Lygeros
- **Copyright**: Copyright © 2026 Andrea Martinelli, Lucia Pezzetti, Niklas Schmid, Florian Dorfler, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24709 (`arXiv:2608.24709v1`); DOI: https://doi.org/10.1109/LCSYS.2026.3706924; IEEE Control System Letters, vol. 10, pp. 2065-2070, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
