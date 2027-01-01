# How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate Descent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Johan Larsson and Frederik Fabricius-Bjerre,
*"How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate Descent"*
(`arXiv:2610.18043v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2610_18043`.

## Scope

All propositions, numbered display equations, analytical derivations, and asymptotic rate limits in
Sections 1–3 and Supplements S1–S3 and S5 of `arXiv:2610.18043v1` are formalized under standard Lean
axioms without external megatheorems or open-conjecture hypotheses. Empirical wall-clock runtime
curves, random-seed benchmark plots on external LIBSVM/gene-expression datasets, and numerical
Lyapunov-exponent simulations of random permutation matrix products (explicitly noted by the authors
in Supplement S1.1 as numerical validations outside their analytical theorems) are outside the
mathematical theorem scope, while the underlying algebraic pass-matrix identities, centering-sweep
invariances, absent-reference-class nonexistence of finite minimizers, and Fenchel dual
suboptimality bounds used by those diagnostics are proved in Lean.

## Module Map

- `Papers/arxiv_2610_18043.lean` — Top-level umbrella exporting `Papers.arxiv_2610_18043`.
- `Papers/arxiv_2610_18043/Defs.lean` — Observation-averaged GLM objective `empiricalLoss`,
  separable penalized primal objective `primalObjective`, partial derivatives and Hessian blocks
  (`hessian00`, `hessian0j`, `hessianjk`, `hessianDiag`), normalized coupling
  `normalizedCoupling` ($\rho_{0j} \in [-1, 1]$), profiled objective `profiledObjective`,
  Schur-complement curvatures `schurHessian` and `schurDiag` ($\tilde H_{jj} = H_{jj}(1 - \rho_{0j}^2)$),
  canonical-link GLM families (`gaussianLoss`, `binomialLoss`, `poissonLoss`, `multinomialLoss`)
  with generalized residual and curvature-bound properties, and coordinate/intercept update
  operators (`newtonInterceptUpdate`, `dampedNewtonInterceptUpdate`, `gradientInterceptUpdate`,
  `armijoCondition`, `coordProxUpdate`, `coordProxDisp`, and Lasso soft-thresholding equivalence).
- `Papers/arxiv_2610_18043/ProfiledAndNewton.lean` — Proposition 3.1 (`first_update_profile_equiv`,
  first-update profile equivalence via `ContDiffAt.implicitFunction`), Schur-complement Hessian of
  the profiled objective (`eq-schur`, `eq-schur-diag`), Lagrange Taylor expansion and quadratic
  single-step Newton error bounds (`eq-intercept-taylor`, `eq-newton-iterate`, `eq-newton-error`),
  Newton-coupling coordinate gradient expansion and Moreau proximal step perturbation bounds
  (`eq-newton-coupling`, `eq-newton-good-enough`), damped Newton error (`eq-damped-newton-error`),
  gradient-strategy Schur-coupling residual (`eq-grad-residual`), and within-pass intercept drift
  (`eq-intercept-drift`).
- `Papers/arxiv_2610_18043/IRLS.lean` — Iteratively reweighted least squares (IRLS) quadratic
  surrogates (`irlsSurrogate`, `irlsWorkingResponse`), coincidence of exact, Newton, and
  inner-Lipschitz gradient updates under local curvature weights vs. constant-weight MM-IRLS
  equivalence with the global-Lipschitz gradient step (Section 3.5), weighted-centering intercept
  absorption and Frisch–Waugh–Lovell recovery, Armijo backtracking termination and strict descent
  for safeguarded Newton intercept steps, canonical link/inverse-link identities, Binomial/Poisson
  strict convexity, concrete 30-observation logistic example (`eq-logistic-example`), joint
  intended-domain non-vacuity of `first_update_profile_equiv` for Gaussian and Binomial GLMs, and
  Fenchel weak-duality shared relative suboptimality bounds (`eq-shared-suboptimality`), plus
  extended-real dual carriers `glmDualDomainFeasible`, `glmDualObjectiveEReal`, and unconditional
  weak duality `glmDualObjectiveEReal_le_primalObjective`.
- `Papers/arxiv_2610_18043/FrozenBlockRate.lean` — Frozen positive-definite active-set two-block
  Hessian `frozenBlockHessian` and quadratic model `frozenQuadratic`, collective coupling
  `collectiveCoupling` ($\kappa \in [0, 1)$), block Schur-complement `PosDef` characterization,
  exact conditional active-block solve, Newton and gradient pass linear operators, $k$-pass
  intercept contractions $r_{\mathrm{N}} = \kappa$ and $r_{\mathrm{G}} = 1 - q(1 - \kappa)$,
  minimal-polynomial annihilation, and exact spectrum `{0, r}` (Proposition `prp-frozen-block-rate`).
- `Papers/arxiv_2610_18043/FrozenPassAsymptotics.lean` — Guarded integer pass counts
  `newtonPassCount` and `gradientPassCount`, exact $\varepsilon \to 0^+$ ratio limit
  $\log \kappa / \log(1 - q(1 - \kappa))$, strong-coupling limit $1/q = L_0 / H_{00}$ as
  $\kappa \to 1^-$, weak-coupling divergence as $\kappa \to 0^+$ (`eq-frozen-block-rate`),
  curvature-weighted mean squared coupling `weightedMeanSqCoupling`, centering-sweep invariances
  (`eq-centering-sweep`) for $\hat\eta$, $\beta^\star$, $H_{00}$, and $\lambda_{\max}$, frozen sweep
  matrix interpolation $E_{\mathrm{G}} = (1 - q) I + q E_{\mathrm{N}}$, first-trial Armijo
  acceptance of the bare-Lipschitz gradient step, and a $3 \times 3$ correlated active-set
  instantiation.
- `Papers/arxiv_2610_18043/Multinomial.lean` — Reference-class multinomial softmax probabilities
  `multinomialProb` and `multinomialRefProb`, link/inverse-link identities, marginal logistic
  reduction to `binomialLoss`, empirical $(K - 1) \times (K - 1)$ intercept Hessian
  `multinomialInterceptHessian`, strict positive definiteness, Böhning global majorant
  $H_{00} \preceq \frac{1}{2} I_{K-1}$, matrix Schur-coupling residual (`eq-grad-residual-matrix`),
  and spectral eigenmode attenuation bounds $\lambda_r / L_0 \in [0, 1]$.
- `Papers/arxiv_2610_18043/MultinomialRayleigh.lean` — Free-class and common-shift reference-class
  Rayleigh quotients, Jensen concavity bounds, and smallest-eigenvalue bounds
  (`eq-multinomial-free-rayleigh`, `eq-multinomial-reference-rayleigh`), constant-probability
  Sherman–Morrison inverse (`eq-multinomial-intercept-inverse`), stationarity prevalence identity,
  absent reference-class common-shift strict decrease and nonexistence of finite intercept
  minimizers (Supplement S2.2), and concrete $K = 3$ multinomial and binary logistic instantiations.
- `## Formalization Notes` — Documents `(⊤ : EReal).toReal = 0` in real-valued `glmDualObjective`
  and the extended-real dual companion `glmDualObjectiveEReal`.

## Source & Attribution

- **Title**: *How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate Descent*
- **Author(s)**: Johan Larsson, Frederik Fabricius-Bjerre
- **Copyright**: Copyright © 2026 Johan Larsson, Frederik Fabricius-Bjerre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18043 (`arXiv:2610.18043v1`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Out-of-domain Fenchel conjugates in real-valued `glmDualObjective` (`IRLS.lean`)**:
   In `main.tex:3132–3133`, the solver evaluates `glmFenchelConjugate` only after verifying domain
   membership; accordingly, `glmDualObjective_le_primalObjective` carries an explicit `hdom`
   hypothesis. Because Lean's `(⊤ : EReal).toReal = 0` collapses out-of-domain conjugates to `0`
   inside the real-valued `glmDualObjective`, `glmDualFeasible` points outside the conjugate domain
   can exceed `primalObjective` under the real-valued carrier. For an unconditional extended-real
   statement, `glmDualDomainFeasible` bundles `glmDualFeasible` with conjugate domain membership,
   and `glmDualObjectiveEReal` returns `⊥` whenever any conjugate equals `⊤`, satisfying
   `glmDualObjectiveEReal_le_primalObjective` for every `glmDualFeasible` point without `hdom`.
