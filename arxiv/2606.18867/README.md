# Formalization of `arXiv:2606.18867v2`

**Strategic Feature Selection**: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.

## Source & Attribution

- **Source:** <https://arxiv.org/abs/2606.18867> (version 2; numbering follows the HTML render
  <https://arxiv.org/html/2606.18867v2>).
- **Authors:** Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
- **License:** the paper is distributed under the arXiv non-exclusive license
  (`LicenseRef-arXiv-nonexclusive-distrib-1.0`); this Lean 4 formalization is licensed under
  Apache-2.0. The Lean code was written by one of the paper's authors (Pratik Patil), with agent
  assistance; it is jointly credited to all nine paper authors (copyright headers and
  `formalization.yaml`), who have agreed to its release under Apache-2.0.

## Overview

The paper studies prediction when the individuals being scored respond strategically to the
deployed linear predictor `θ`: features shift by the best response `H⁻¹θ` (cost matrix `H ≻ 0`),
so the population strategic MSE is
`MSE_strat(θ, b) = (θ − θ*)ᵀΣ(θ − θ*) + (b + θᵀH⁻¹θ)² + σ²` (Lemma A.4, Eq. 16). It shows that
support-restricted ridge regression nearly attains the best non-strategic-aware benchmark
`OPT~`, with a lower bound (Theorem 1) and an upper bound (Theorem 2) controlled by the
heterogeneity defect `δ_H(S)`, gives a weighted relaxation (convex when `Σ` is diagonal) and
local search for choosing the support, and studies robustness to misspecified costs.

The formalization has two layers:

- **Algebraic core** (`Core.lean`): a `StratData ι` bundles `Σ ≻ 0`, `K = H⁻¹ ≻ 0`, `θ*`, `σ²`,
  and the strategic MSE is the explicit quadratic–quartic function above. Almost all results are
  proved here.
- **Probabilistic layer** (`Model.lean`): a `Population ι` is a centered probability law on
  `(ι → ℝ) × ℝ` with finite second moments and `Σ ≻ 0`; the strategic MSE is the integral of
  Eq. (3) under the organisations' best responses. Lemmas A.2–A.4 connect it to the core, and
  `Population.lean` restates Theorems 1 and 2 for the population.

## Main Results

| Source Result | Lean Declaration | File |
| :--- | :--- | :--- |
| Theorem 1 (lower bound, Eq. 8) | `Papers.arxiv_2606_18867.StratData.thm1_lower_bound`, `…thm1_lower_bound_iInf`, `Papers.arxiv_2606_18867.Population.thm1_lower_bound_population` | `LowerBound.lean`, `Population.lean` |
| Theorem 2 (upper bound, Eq. 9) | `Papers.arxiv_2606_18867.StratData.thm2_upper_bound`, `Papers.arxiv_2606_18867.Population.thm2_upper_bound_population` | `UpperBound.lean`, `Population.lean` |
| ε-optimality (after Theorem 2) | `StratData.epsilon_optimality`, `StratData.epsilon_optimality_iInf` | `UpperBound.lean` |
| Theorem B.1 (fixed-support gap) | `StratData.thmB1_fixed_support` | `FixedSupport.lean` |
| Proposition 1 (binary weights) | `StratData.prop1_binary_equivalence`, `StratData.prop1_PhiStar_eq_binary` | `Algorithm.lean` |
| Proposition 2 (worst case, Eq. 11) | `StratData.prop2_worst_case`, `StratData.prop2_intercept_correction`, `StratData.prop2_best_intercept` | `Robustness.lean` |
| Proposition 3 (X-dependent costs, Eqs. 12–13) | `prop3_rmse_sensitivity`, `prop3_mse_sensitivity`, `prop3_nu_le`, `prop3_opNorm_sensitivity` | `Sensitivity.lean` |
| Proposition 4 (cost misspecification, Eqs. 14–15) | `StratData.prop4_cost_sensitivity`, `StratData.prop4_support_cost_sensitivity`, `StratData.prop4_empty_support` | `Sensitivity.lean` |

(Names below are relative to `Papers.arxiv_2606_18867`.)

## Section Map

### Section 2 and Appendix A (model, benchmarks)

| Paper item | Lean declaration | File |
| :--- | :--- | :--- |
| Eq. (1), projection parameter | `Population.thetaStar`, `Population.eq1_argmin_projRisk`, `Population.thetaStar_isMinOn`, `Population.thetaStar_unique` | `Model.lean` |
| Eq. (2), best response | `Population.orgObj`, `Population.bestResponseSet`, `Population.bestResponse` | `Model.lean` |
| Eq. (3), strategic MSE | `Population.mseStrat`, `Population.mseStrat_eq_of_bestResponse` | `Model.lean` |
| Eq. (4), `OPT`, `OPT~`, `OPT~(S)` | `StratData.OPT`, `StratData.OPTt`, `StratData.OPTtS`; `Population.OPT`, `Population.OPTt`, `Population.OPTtS` (+ `…_eq_core`) | `Core.lean`, `Model.lean` |
| Eqs. (5)–(7), estimators | `StratData.thetaLS`, `StratData.thetaLSS`, `StratData.thetaOR`, `StratData.thetaORS`, `StratData.thetaORSS`, `StratData.Phi` | `Core.lean`, `Estimators.lean` |
| Lemma A.1 (`OPT = σ²`) | `StratData.lemA1_isMinOn`, `StratData.lemA1_OPT_eq`, `Population.lemA1_isMinOn`, `Population.lemA1_OPT_eq` | `Oracle.lean`, `Model.lean` |
| Lemma A.2 (projection decomposition) | `Population.lemA2_projection_decomposition` | `Model.lean` |
| Lemma A.3 (best response) | `Population.lemA3_bestResponseSet_eq` | `Model.lean` |
| Lemma A.4 (MSE identity, Eq. 16) | `Population.lemA4_mseStrat_eq`, `Population.mseStrat_zero_eq` | `Model.lean` |
| Lemma A.5 (ridge minimiser, zero intercept) | `StratData.lemA5_thetaORS_isMinOn`, `StratData.lemA5_thetaORS_unique`, `StratData.lemA5_thetaLS_isMinOn`, `StratData.lemA5_thetaOR_isMinOn`, `Population.lemA5_thetaORS_isMinOn`, `Population.lemA5_thetaORS_unique`, `Population.thetaORS_toData_indep` | `Estimators.lean`, `Model.lean` |
| Corollary A.1 (`λ = 0`, full support) | `StratData.corA1_thetaORS_zero`, `StratData.corA1_thetaORS_univ` | `Estimators.lean` |

### Appendix B (lower and upper bounds)

| Paper item | Lean declaration | File |
| :--- | :--- | :--- |
| Eq. (17), `Σ_Sy` | `StratData.SigSy`, `StratData.SigSy_eq` | `Core.lean` |
| Lemma B.1 (support Pythagorean identity) | `StratData.lemB1_support_pythagorean` | `Core.lean` |
| Eq. (18), `Γ(S)` | `StratData.gammaObj`, `StratData.Gamma`, `StratData.exists_forall_gammaObj_le`, `StratData.Gamma_eq` | `Oracle.lean` |
| `OPT~(S) = σ² + L_pred(S) + Γ(S)` (proof of Proposition B.2) | `StratData.OPTtS_eq`, `StratData.mse0_extend` | `Oracle.lean` |
| Proposition B.1 (irreducible error) | `StratData.propB1_irreducible_bounds` | `LowerBound.lean` |
| Proposition B.2 (support restriction, Eq. (19)) | `StratData.propB2_support_restriction` | `LowerBound.lean` |
| Lemma B.2 (oracle on a support) | `StratData.lemB2_oracleS_unique`, `StratData.lemB2_oracle_gr`, `StratData.lemB2_oracle_gr_inv`, `StratData.eq_oracleS_of_stationary` | `Oracle.lean` |
| Proposition B.3 (full-support oracle) | `StratData.propB3_isMinOn`, `StratData.propB3_unique`, `StratData.propB3_iff`, `StratData.propB3_gr`, `StratData.propB3_gr_inv` | `Oracle.lean` |
| Eq. (20), generalized-ridge fixed point | `StratData.gr_fixed_point` | `Oracle.lean` |
| `δ_H(S)`, `L_H(S)`, `C_H(S)` | `StratData.deltaH`, `StratData.LH`, `StratData.CH`, `StratData.hetOp`, `StratData.kappaW`, `StratData.normLS` | `Whitening.lean` |
| Lemma B.3 (ridge-path distance) | `StratData.lemB3_ridge_path_distance`, `StratData.lemB3_inf` | `FixedSupport.lean` |
| Lemma B.4 (curvature) | `StratData.lemB4_curvature`, `StratData.gammaObj_add_oracleS` | `FixedSupport.lean` |
| Theorem B.1 | `StratData.thmB1_fixed_support` | `FixedSupport.lean` |
| `min_{λ ≥ 0}` attained | `StratData.exists_ridgeMin_attained`, `StratData.continuousOn_thetaORSS`, `StratData.continuousOn_Phi` | `RidgePath.lean` |
| Corollary B.1 (isotropic block) | `StratData.corB1_zero_gap_isotropic` | `UpperBound.lean` |
| Example 1 (isotropic costs) | `StratData.example1_isotropic` | `UpperBound.lean` |
| Proposition B.4 (zero gap iff eigenvector) | `StratData.propB4_ridge_opt_iff` | `UpperBound.lean` |
| Proposition B.5 (two-level costs) | `StratData.propB5_two_level`, `twoLevelData` | `UpperBound.lean` |
| Corollary B.2 | `StratData.corB2_two_level`, `StratData.corB2_two_level_iInf` | `UpperBound.lean` |
| Example 2 | `StratData.example2_two_level` | `UpperBound.lean` |
| Proposition B.6 (infinitesimal ridge helps) | `StratData.propB6_infinitesimal_ridge` | `RidgeTuning.lean` |
| Proposition B.7 (`λ*` increasing in cost scale) | `StratData.propB7_lambda_increasing`, `StratData.Gpath`, `StratData.Qpath`, `StratData.Rpath` | `RidgeTuning.lean` |

### Section 5 and Appendix D (support selection)

| Paper item | Lean declaration | File |
| :--- | :--- | :--- |
| Eq. (10), weighted ridge | `StratData.weightedRidge`, `StratData.weightedRidge_isMinOn`, `StratData.eq10_weightedRidge_isMinOn_EReal`, `StratData.wObjE_eq` | `Algorithm.lean` |
| Lemma D.1 (exact ridge risk) | `StratData.lemD1_exact_risk` | `Estimators.lean` |
| Lemma D.2 (closed form, positive weights) | `StratData.lemD2_weighted_closed_form` | `Algorithm.lean` |
| Proposition 1 | `StratData.prop1_binary_equivalence`, `StratData.prop1_PhiStar_eq_binary`, `StratData.card_wSupp_le_iff_of_binary` | `Algorithm.lean` |
| Proposition D.1 (relaxation lower bound) | `StratData.propD1_relaxation_lb` | `Algorithm.lean` |
| Corollary D.1 (optimality certificate) | `StratData.corD1_certificate`, `StratData.corD1_certificate_of_le` | `Algorithm.lean` |
| Proposition D.2 (local refinement) | `StratData.nbhd`, `StratData.RefineStep`, `StratData.propD2_wellFounded`, `StratData.propD2_monotone`, `StratData.propD2_local_opt`, `StratData.propD2_local_refinement` | `Algorithm.lean` |
| Eqs. (21)–(24), diagonal reparametrization | `StratData.diag_weightedRidge`, `StratData.rOfW`, `StratData.wOfR`, `StratData.budget_iff` | `Diagonal.lean` |
| Proposition D.3 (convex program, Eq. 25) | `StratData.propD3_value_eq`, `StratData.propD3_bijOn`, `StratData.propD3_feasible_iff`, `StratData.propD3_Lwt_eq`, `StratData.propD3_isMinOn_iff`, `StratData.propD3_convex_feasible`, `StratData.propD3_convex` | `Diagonal.lean` |
| Proposition D.4 (diagonal set function) | `StratData.propD4_set_function`, `StratData.propD4_argmin_iff`, `StratData.propD4_argmin_eq` | `Diagonal.lean` |
| Proposition D.5 (submodularity) | `StratData.propD5_submodular` | `Diagonal.lean` |
| Proposition D.6 (bilinear program, Eq. 26) | `StratData.propD6_feasible_iff`, `StratData.propD6_bilinear_equiv`, `StratData.propD6_value_eq_Lwt` | `Algorithm.lean` |
| Eqs. (27)–(30), McCormick envelopes | `StratData.mccormick_valid`, `StratData.abs_r_le_of_pred_le`, `StratData.weightedRidge_pred_le` | `Algorithm.lean` |

### Section 7 and Appendix G (robustness)

| Paper item | Lean declaration | File |
| :--- | :--- | :--- |
| Proposition 2, Eq. (11) | `StratData.prop2_worst_case`, `StratData.prop2_intercept_correction`, `StratData.prop2_best_intercept` | `Robustness.lean` |
| Example 3 | `example3_plugin`, `example3_thetaOR`, `example3_ridge` | `Robustness.lean` |
| Example 4 | `example4_plugin`, `example4_thetaOR`, `example4_ridge`, `example4_thetaORS_two`, `example4_selected_ridge`, `example4_thetaLS_two`, `example4_selected_ls`, `example4_comparison` | `Robustness.lean` |
| Proposition 3, Eqs. (12)–(13) | `prop3_rmse_sensitivity`, `prop3_mse_sensitivity`, `prop3_nu_le`, `prop3_opNorm_sensitivity` | `Sensitivity.lean` |
| Proposition 4, Eqs. (14)–(15) | `StratData.prop4_cost_sensitivity`, `StratData.prop4_support_cost_sensitivity`, `StratData.prop4_empty_support` | `Sensitivity.lean` |

## Formalization Notes

- **Proposition B.7 needs continuity of `λ*`.** The paper derives `dλ*/dτ > 0` from the
  first-order condition at a strict interior minimiser, which tacitly assumes that the selected
  minimiser `λ*(τ)` moves continuously with `τ`. Without this, a selection of minimisers can jump
  where two global minimisers exchange, and is then not differentiable. `propB7_lambda_increasing`
  takes `ContinuousOn lamStar I` as an explicit additional hypothesis (approved by the contributing
  author); with it, the proof uses the mean value theorem rather than the implicit function
  theorem. The paper's global-minimality hypothesis is kept for fidelity but is not needed.
- **Attainment of `min_{λ ≥ 0}`.** The paper writes `min_{λ ≥ 0} MSE_strat(θ^OR(S, λ))` without
  proving that the minimum is attained. We define `ridgeMin S` as an infimum and prove
  attainment (`exists_ridgeMin_attained`): when `Σ_Sy ≠ 0` some finite `λ` beats the
  `λ → ∞` limit, so the infimum is a minimum on a compact interval.
- **Example 1** states `γ ≥ 0`; positive definiteness of `H⁻¹` in fact forces `γ > 0` (for
  `d ≥ 1`). The formal statement keeps the paper's hypothesis.
- **Appendix D.** The display of the convex program in the proof of Proposition D.3 omits the
  additive constant `σ²`; `propD3_value_eq` and `propD3_Lwt_eq` include it.
- **Example 4** reports decimals; we prove the exact rationals (e.g.
  `θ^OR([2], 1) = (2599/7599, 2450/7599)`, worst case `355254714887225/1481983130013156`) and that
  each lies within `0.0005` of the paper's value (`0.240`, `0.172`, `0.270`).
- **Encodings.** Supports are `Finset ι` (the paper's `[d]` is `Finset.univ`; feature `2` of
  Example 4 is index `1 : Fin 2`). The paper's `+∞`-valued perspective function in Eq. (10) is
  formalized both as an `EReal` objective (`wObjE`) and as a real objective on the feasible set
  (`wObj`), with `wObjE_eq` showing they agree. `min` over supports or weights is `sInf` plus
  attainment where the paper uses it.
- **Generalizations and guards.** A few results are proved under weaker hypotheses than stated in
  the paper, where the weaker statement is still meaningful: Eq. (10) and Lemma D.2 for `λ ≥ 0`
  (at `λ = 0` the weighted ridge matrix is still positive definite), Eqs. (12)–(13) of
  Proposition 3 for any measure (not only probability measures), and Eq. (15) of Proposition 4
  for a possibly empty support `Ŝ` (both sides then vanish). Otherwise every statement
  carries the paper's hypotheses, including those that rule out Lean's totalized junk values
  (`0/0 = 0`, `A⁻¹ = 0` for singular `A`, `∫ f = 0` for non-integrable `f`, `sSup ∅ = 0`):
  `λ ≥ 0` in Theorem 1 and Proposition D.2; `λ > 0` in Proposition 1, Proposition D.1,
  Corollary D.1, Eq. (21) and Proposition D.3; `Σ = diag(v)` and `λ ≥ 0` in Proposition D.5; a
  nonempty compact set of positive definite costs in the intercept correction of Proposition 2;
  and `θᵀ(K(X) − K)θ ∈ L²` in the operator-norm bound of Proposition 3. Hypotheses the paper
  imposes but a proof does not use (e.g. `K ≻ 0` in Proposition 3, `λ > 0` in Proposition 1) are
  kept for fidelity and named with a leading underscore.
- **Population witnesses.** The hypothesis structure `Population` (used by
  `Population.thm1_lower_bound_population` and `Population.thm2_upper_bound_population`) is
  inhabited by `examplePopulation2` on `ℝ² × ℝ`, with `Σ = diag(1/3, 1/3)`, `θ* = (1, 0)` and
  residual variance `σ² = 1/3 > 0` (`examplePopulation2_sigmaSq`); `examplePopulation` is a
  smaller one-feature example.
- **Proposition 3** is stated on a general probability space with `X`, `Y` and `K(X)` arbitrary
  random variables; `MSE_K < ∞` and `ν_θ < ∞` are encoded as `MemLp … 2`.
- **Proposition 4** is stated via `StratData.withK` (the data with `H⁻¹` replaced by `K'`);
  `withK_mse` identifies its strategic MSE with `MSE_{K'}`.
- **Not formalized:** the algorithmic pseudocode of Algorithm 1 as an executable procedure (its
  correctness properties are Proposition D.2), the experiments of Section 6 (Eqs. 31–32), and
  the figures.
- Mathematical content proved with only the standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`); no `sorry`. Submodularity uses PaperLib's `IsSubmodularSetFn`.
