# Formalization of `arXiv:2602.05774v6` (*Variational Speculative Decoding: Rethinking Draft Training from Token Likelihood to Sequence Acceptance*)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Variational Speculative Decoding: Rethinking Draft Training from Token Likelihood to Sequence Acceptance*
- **Author(s)**: Xiandong Zou, Jianshu Li, Jing Huang, Pan Zhou
- **Copyright**: Copyright © 2026 Xiandong Zou, Jianshu Li, Jing Huang, Pan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05774 (`arXiv:2602.05774v6`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical theory,
variational optimality theorems, and Monte Carlo EM / top-$K$ distillation components of
`arXiv:2602.05774v6` (*Variational Speculative Decoding: Rethinking Draft Training from Token
Likelihood to Sequence Acceptance*) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All declarations live inside `namespace Papers.arxiv_2602_05774` and are exported
through `Papers/arxiv_2602_05774.lean`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`InformationTheory.AutoregressiveLaw`, `PMF`, and `InformationTheory.klDiv`):

1. **Core Speculative Decoding & Variational Definitions (`Defs.lean`)**:
   Token-level acceptance probability `tokenAcceptProb` ($\alpha_i$), residual
   mass `residualMass` and single-step output probability `speculativeStepProb`
   (`sec/pre.tex:6-10`), prefix survival probability `survivalProb` ($S_k$),
   path-level validity probability `pathValidityProb` ($\kappa$),
   accepted-length distribution `acceptedLengthPMF` and expected accepted length
   `expectedAcceptedLength` ($\mathcal{A}(q_\psi; \mathbf{x})$), marginal path
   validity `marginalValidity` ($Z_\theta(\mathbf{x})$), valid-path
   posterior `validPathPosterior` ($p_\theta(\mathbf{z} \mid \mathbf{x}, \rho = 1)$), general fixed-$\kappa$ variational objective `vsdObjective`,
   self-evaluated objective `selfVsdObjective`, step-level EM surrogate `stepVsdObjective`,
   verification oracle `oracleGate`, ARW coefficient `arwWeight`, CAR weight `carWeight`, and
   top-$K$ renormalized distribution/loss `topKRenorm` / `topKLoss`.
2. **Speculative Decoding Unbiasedness & Theorem 1 (`SpeculativeDecoding.lean`)**:
   - Unbiasedness of single-step draft–verify–resample speculative decoding
     (`speculativeStepProb_eq_target`, `sec/pre.tex:6-10`).
   - Tail-probability identity $\mathbb{P}(A \ge k \mid \mathbf{x}, \mathbf{z}) = S_k$, conditional
     expectation $\mathbb{E}[A \mid \mathbf{x}, \mathbf{z}] = \sum_{k=1}^\ell S_k$, and tower-law
     identity (`acceptedLengthPMF_tail_eq_survivalProb`,
     `expected_acceptedLengthPMF_eq_sum_survivalProb`, `expectedAcceptedLength_eq_tower`).
   - **Theorem 1** (`\label{thm:variational_identity}`, `sec/method.tex:167-178`, Appendix C.1
     `sec/app.tex:217-276`): pointwise and expected survival bounds, discrete Jensen inequality for
     $\exp \circ \log$, ELBO upper bound $\mathcal{L}_{\mathrm{VSD}} \le \mathbb{E}[\log \kappa]$,
     main lower bound $\mathcal{A}(q_\psi; \mathbf{x}) \ge \ell \exp(\mathcal{L}_{\mathrm{VSD}}(q_\psi; \mathbf{x}))$
     (`expectedAcceptedLength_ge_mul_exp_selfVsdObjective`), multiplicative factor $e^\Delta$
     (`mul_exp_vsdObjective_gain`), and global non-positivity of the self-evaluated objective
     (`selfVsdObjective_le_zero`, `selfVsdObjective_self_eq_zero`).
3. **Theorems 2 & 3 — Variational Identity, Optimal Posterior, and Advantage over KL-Only Training (`VariationalOptimality.lean`)**:
   - Finite-PMF KL representation (`toReal_klDiv_pmf_eq_sum_log`), zero characterization
     (`klDiv_pmf_eq_zero_iff`), and KL-only target optimality (`klDiv_minimizer_eq_target`).
   - General fixed-$\kappa$ variational identity $\mathcal{L}_{\mathrm{VSD}}(q; p, \kappa) = \log Z(p, \kappa) - D_{\mathrm{KL}}(q \| p_{\mathrm{post}})$,
     ELBO inequality, and unique posterior maximizer (`vsdObjective_eq_log_marginalValidity_sub_klDiv`,
     `vsdObjective_le_log_marginalValidity`, `vsdObjective_validPathPosterior`,
     `vsdObjective_eq_log_marginalValidity_iff`, `isGreatest_vsdObjective`,
     `existsUnique_maximizer_vsdObjective`).
   - **Theorem 2** (`\label{thm:better_than_kl_only}`, `sec/method.tex:185-226`, Appendix C.2
     `sec/app.tex:279-365`): finite and strict Jensen inequalities for $\log$
     (`expect_log_le_log_marginalValidity`, `expect_log_lt_log_marginalValidity_of_nonconstant`),
     general ELBO and accepted-length bound advantage over $q_{\mathrm{KL}} = p_\theta$
     (`better_than_kl_only`), and autoregressive step-level specialization
     (`step_better_than_kl_only`).
   - **Theorem 3 / Appendix Theorem\*** (`\label{thm:variational_identity2}`,
     `sec/method.tex:267-333`; `\label{thm:variational_identity22}`, `sec/app.tex:372-593`):
     step-level EM variational identity, maximum value $\log Z_{\theta,t}(\mathbf{x})$, unique
     maximizer $p_{\theta,t}(\cdot \mid \mathbf{x}, \rho = 1)$, and realization as an
     `AutoregressiveLaw` (`stepVsdObjective_eq_log_marginalValidity_sub_klDiv`,
     `isGreatest_stepVsdObjective`, `stepVsdObjective_eq_log_marginalValidity_iff`,
     `existsUnique_maximizer_stepVsdObjective`, `exists_autoregressiveLaw_maximizer_stepVsdObjective`).
   - Self-evaluated zero-characterization (`selfVsdObjective_eq_zero_iff`) and concrete
     unconditional non-degenerate witness on `Fin 2 → Bool` (`exists_nondegenerate_vsd_witness`).
4. **EM Algorithm Components and Top-$K$ Distillation Loss (`EmAlgorithmAndTopK.lean`)**:
   - Verification oracle (`\label{alg:oracle}`, `sec/app.tex:142-173`): baseline acceptance,
     monotonicity equivalence with `pathValidityProb`, and bounds (`oracleGate_self`,
     `oracleGate_eq_ite_ge`, `oracleGate_nonneg`, `oracleGate_le`).
   - M-step gradient estimators,
     ARW, and CAR:
     bounds $\beta^{(\ell,s)} \in [0, 1]$, low-reliability ($\beta = 0$) reduction to the basic
     gradient, high-reliability matched-proposal cancellation, CAR positivity, normalization
     $\sum_s \zeta^{(\ell,s)} = 1$, strict confidence monotonicity for $\tau > 0$, and uniform
     constant-confidence evaluation.
   - Top-$K$ renormalized cross-entropy distillation loss (`\label{eq:klv}`, `sec/app.tex:605-615`):
     renormalization sums to $1$, cross-entropy/KL decomposition (`topKLoss_eq_self_add_kl`),
     Gibbs' inequality (`topKLoss_ge_self`), strict optimality characterization
     (`topKLoss_eq_self_iff`), and unconditional non-vacuity witness
     (`exists_nondegenerate_arw_car_topK_witness`).

---

## Section-to-Module Mapping

| Source section / label (`arXiv:2602.05774v6`) | Lean module | Key declarations (`namespace Papers.arxiv_2602_05774`) |
|:--- |:--- |:--- |
| Section 3 (`sec/pre.tex:6-10`) | `Defs.lean`, `SpeculativeDecoding.lean` | `tokenAcceptProb`, `residualMass`, `speculativeStepProb`, `speculativeStepProb_eq_target` |
| Section 4.1 (`sec/method.tex:13-87`, `\label{eq:kappa_vi_polished}`–`\label{eq:vsd_eq5}`) | `Defs.lean`, `VariationalOptimality.lean` | `pathValidityProb`, `marginalValidity`, `validPathPosterior`, `vsdObjective`, `vsdObjective_eq_log_marginalValidity_sub_klDiv`, `vsdObjective_le_log_marginalValidity` |
| Section 4.4 (`sec/method.tex:137-164`) | `Defs.lean`, `SpeculativeDecoding.lean` | `survivalProb`, `acceptedLengthPMF`, `expectedAcceptedLength`, `acceptedLengthPMF_tail_eq_survivalProb`, `expected_acceptedLengthPMF_eq_sum_survivalProb`, `expectedAcceptedLength_eq_tower` |
| Theorem 1 (`\label{thm:variational_identity}`, `sec/method.tex:167-178`, Appendix C.1 `sec/app.tex:217-276`) | `SpeculativeDecoding.lean` | `sum_survivalProb_ge_mul_pathValidityProb`, `expectedAcceptedLength_ge_mul_expect_pathValidityProb`, `expect_ge_exp_expect_log`, `expectedAcceptedLength_ge_mul_exp_expect_log`, `vsdObjective_le_expect_log`, `expectedAcceptedLength_ge_mul_exp_selfVsdObjective`, `mul_exp_vsdObjective_gain` |
| Theorem 2 (`\label{thm:better_than_kl_only}`, `sec/method.tex:185-226`, Appendix C.2 `sec/app.tex:279-365`) | `VariationalOptimality.lean` | `klDiv_minimizer_eq_target`, `expect_log_le_log_marginalValidity`, `expect_log_lt_log_marginalValidity_of_nonconstant`, `better_than_kl_only`, `step_better_than_kl_only` |
| Theorem 3 & Appendix Theorem\* (`\label{thm:variational_identity2}`, `sec/method.tex:267-333`; `\label{thm:variational_identity22}`, `sec/app.tex:372-593`) | `VariationalOptimality.lean` | `stepVsdObjective_eq_log_marginalValidity_sub_klDiv`, `isGreatest_stepVsdObjective`, `stepVsdObjective_eq_log_marginalValidity_iff`, `existsUnique_maximizer_stepVsdObjective`, `exists_autoregressiveLaw_maximizer_stepVsdObjective`, `exists_nondegenerate_vsd_witness` |
| Appendix B (`sec/app.tex:75-213`, `\label{eq:basic}`–`\label{eq:advance}`) | `Defs.lean`, `EmAlgorithmAndTopK.lean` | `oracleGate`, `basicGradient`, `controlVariateGradient`, `arwWeight`, `carWeight`, `oracleGate_eq_ite_ge`, `arwWeight_nonneg`, `arwWeight_le_one`, `controlVariateGradient_eq_basicGradient_of_beta_zero`, `controlVariateGradient_eq_zero_of_matched_unit`, `sum_carWeight_eq_one`, `carWeight_lt_iff` |
| Appendix D (`sec/app.tex:605-615`) | `Defs.lean`, `EmAlgorithmAndTopK.lean` | `topKRenorm`, `topKLoss`, `sum_topKRenorm_eq_one`, `topKLoss_eq_self_add_kl`, `topKLoss_ge_self`, `topKLoss_eq_self_iff`, `exists_nondegenerate_arw_car_topK_witness` |

---

## Formalization Notes

1. **Fixed-$\kappa$ / step-level EM surrogate vs. self-evaluated objective (`\label{thm:better_than_kl_only}`, `sec/method.tex:185-226`, `sec/app.tex:279-365`, `arXiv:2602.05774v6`)**:
   In Theorem 1, the path-level validity probability
   $\kappa(\mathbf{x}, \mathbf{z}) = \prod_{i=1}^\ell \min(1, p_\theta / q_\psi)$ is evaluated at
   the same draft law $q_\psi$ that defines the expectation (`selfVsdObjective`). By contrast, the
   proof of Theorem 2 (`sec/app.tex:279-365`) and the formal statement of Theorem 3 / Appendix
   Theorem\* treat the
   validity function $\kappa$ (specifically the E-step validity $\kappa_t$ induced by the current
   draft model $q_{\psi^{(t)}}$) and $Z_\theta(\mathbf{x}) = \mathbb{E}_{p_\theta}[\kappa]$ as
   fixed while optimizing the candidate distribution $q_\psi$ (`vsdObjective` and
   `stepVsdObjective`). Indeed, under self-evaluation, `selfVsdObjective_le_zero`,
   `selfVsdObjective_self_eq_zero`, and `selfVsdObjective_eq_zero_iff` show that
   $\mathcal{L}_{\mathrm{VSD}}^{\mathrm{self}}(q_\psi; \mathbf{x}) \le 0$ with unique maximum $0$
   attained at $q_\psi = p_\theta$ (where $\kappa(p_\theta, p_\theta) \equiv 1$ is constant on
   $\mathrm{supp}(p_\theta)$), whereas for a fixed non-constant $\kappa$ (such as $\kappa_t$ from
   $q_{\psi^{(t)}} \ne p_\theta$), `better_than_kl_only` and `step_better_than_kl_only` establish
   the exact strict ELBO and exponential-bound advantage over $q_{\mathrm{KL}} = p_\theta$,
   witnessed explicitly by `exists_nondegenerate_vsd_witness`.
2. **Real-valued totalization conventions and extended-real companions (`Defs.lean`, `VariationalOptimality.lean`, `EmAlgorithmAndTopK.lean`)**:
   In Lean, `Real.log 0 = 0` and `(⊤ : ℝ≥0∞).toReal = 0`. Accordingly, the real-valued carriers
   `vsdObjective`, `selfVsdObjective`, and `topKLoss` are kept backward-compatible for their
   guarded theorems (`hsupp`, `hκ`, `hq`) and return totalized real values outside their effective
   domains. To capture the paper's extended-real behavior unconditionally:
   - `oracleGate` compares `pathValidityProb p q z ≥ pathValidityProb p q zBar` directly, agreeing
     with `log κ` comparison on `(0, 1]` while rejecting zero-validity paths against
     positive-validity baselines (`oracleGate_eq_zero_of_lt`).
   - `vsdObjectiveEReal` and `selfVsdObjectiveEReal` return `⊥` outside `vsdEffectiveDomain`,
     giving unconditional optimality theorems (`vsdObjectiveEReal_le_log_marginalValidity`,
     `vsdObjectiveEReal_eq_log_marginalValidity_iff`, `selfVsdObjectiveEReal_le_zero`,
     `selfVsdObjectiveEReal_eq_zero_iff`).
   - `topKLossEReal` returns `⊤` outside `topKLossEffectiveDomain`, giving unconditional Gibbs
     optimality (`topKLossEReal_self`, `topKLossEReal_ge_self`, `topKLossEReal_eq_self_iff`).
