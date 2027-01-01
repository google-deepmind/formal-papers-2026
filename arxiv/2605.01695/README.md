# Relaxation Dynamics of the Inertial Winfree Model (`arXiv:2605.01695v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Caiman Moreno-Earle, Seung-Yeon Ryoo, and Grace To, *Relaxation dynamics of the Inertial Winfree model* (`arXiv:2605.01695v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, and open conjectures in `main_v2.tex` (`arXiv:2605.01695v1`):

- **Model formulation & global well-posedness** (`Defs.lean`): the second-order (inertial) Winfree oscillator system $m\ddot{\theta}_i + \dot{\theta}_i = \nu_i - \kappa R(\Theta) \sin \theta_i$ (Eq. (6)), the first-order Winfree system (Eqs. (2)–(3)), global Cauchy existence and uniqueness (`firstOrderWinfreeSol`, `inertialWinfreeSol`), real-analyticity of trajectories, and asymptotic oscillator death (`HasOscillatorDeath`).
- **Duhamel representations, speed limits, and initial-layer estimates** (`Duhamel.lean`): velocity and phase Duhamel integral formulas (Eqs. (16)–(17)), uniform velocity and order-parameter speed limits (Lemma 2.5), order-parameter lowering (Lemma 2.6), and the initial-layer order-parameter bound (Lemma 2.7).
- **Gradient-flow structure & Winfree potential** (`LojasiewiczPotential.lean`, `LojasiewiczExponent.lean`): the real-analytic Winfree potential $P(\Theta) = -\sum_{k=1}^N \nu_k \theta_k - \frac{\kappa N}{2} R(\Theta)^2$ (Eq. (13)), the gradient identity $\nabla_\Theta P(\Theta) = -F(\Theta)$ (Eq. (14)), and the sharpened real-analytic Łojasiewicz gradient inequality with exponent $\theta_L \in [3/4, 1)$ via $\mathbb{R}_{\mathrm{an}}^*$ definable curve selection and Puiseux reparametrization.
- **Łojasiewicz convergence** (`Lojasiewicz.lean`): Proposition 2.1 establishing convergence of bounded global solutions to an equilibrium with algebraic decay $\|\Theta(t) - \Theta^\infty\|_\infty \le C(1 + t)^{-c}$.
- **Winfree-to-Kuramoto embedding & quantitative Tikhonov theory** (`Tikhonov.lean`, `TikhonovHigherDeriv.lean`): the $4N$-oscillator Kuramoto embedding with coupling strength $\tilde{\kappa} = 2\kappa$ (Lemma 3.3), quantitative $O(m)$ phase and velocity error bounds on finite time horizons (Proposition 3.5(1)–(2), Eqs. (21)–(22)), quantitative higher-order derivative bounds in $C^\infty(0, \infty)$ (`tikhonov_higher_deriv_bound`, Proposition 3.5(3), Eq. (23)), and classical Tikhonov zero-inertia convergence on $[0, T]$ (Proposition 3.1).
- **Partial oscillator death & pathwise synchronization** (`Pathwise.lean`): a priori cluster trapping (Lemma 4.1), order-parameter bootstrapping for partial oscillator death (Proposition 4.3), and Theorem 1.1 guaranteeing oscillator death and $\inf_{t \ge 0} R(t) \ge R_0 / 4$ under the explicit $R_0^{3/2}$ smallness thresholds $a = 1/50$, $b = 1/80$, $c = 1/20$.
- **First-order Winfree synchronization** (`QualitativeFirstOrder.lean`): unimodality of $s \mapsto \sin s (1 + \cos s)$ and the first-order Winfree synchronization theorem of Ha, Park, and Ryoo (Theorem 5.1).
- **Qualitative zero-inertia synchronization** (`Qualitative.lean`): Theorem 1.3 (proved in Section 5), establishing oscillator death and $\lim_{t \to \infty} R(t) > 2 - \varepsilon$ for initial phases in $(-\pi, \pi)^N$ in the small-frequency, low-inertia, small-initial-velocity regime.
- **Invariant phase cylinder, volume-form obstruction & open conjectures** (`VolumeAndConjectures.lean`): invariance of $\mathcal{M} = \mathbb{T}^N \times \overline{B_\lambda}$, divergence calculations for first-order and inertial flows, the $R$-only volume-form obstruction (Lemma 6.1), and formal statements of Question 6.2 and Conjectures 7.1 and 7.2.
- **Formalization note & adjusted formulation** (`Errata.lean`, `## Formalization Notes`): compiling counterexample and adjusted formulation for the spurious $\frac{1}{2}$ factor in Proposition 3.5 (`arXiv:2605.01695v1`).

## Section-to-Module Map

| Source Section (`main_v2.tex`, `arXiv:2605.01695v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2 (Eqs. (2)–(6)) | `Papers/arxiv_2605_01695/Defs.lean` | `partialOrderParam`, `orderParam`, `winfreeField`, `IsFirstOrderWinfreeSol`, `IsInertialWinfreeSol`, `firstOrderWinfreeSol`, `inertialWinfreeSol`, `HasOscillatorDeath` |
| Section 2.2 (Eqs. (16)–(17), Lemmas 2.5–2.7) | `Papers/arxiv_2605_01695/Duhamel.lean` | `inertial_vel_eq_duhamel`, `inertial_pos_eq_duhamel`, `speed_limit_vel`, `speed_limit_orderParam_sin`, `order_lowering_partial`, `order_lowering_full`, `initial_layer_orderParam_gt` |
| Section 2.1 (Eqs. (13)–(14)) | `Papers/arxiv_2605_01695/LojasiewiczPotential.lean` | `winfreePotential`, `hasDerivAt_winfreePotential_comp`, `winfreeGradNormSq`, `lojasiewicz_gradient_inequality_winfreePotential` |
| Section 2.1 (real-analytic Łojasiewicz exponent) | `Papers/arxiv_2605_01695/LojasiewiczExponent.lean` | `lojasiewicz_gradient_exponent_winfreePotential` |
| Section 2.1 (Proposition 2.1) | `Papers/arxiv_2605_01695/Lojasiewicz.lean` | `inertial_winfree_lojasiewicz_convergence` |
| Section 3 (Proposition 3.1, Lemma 3.3, Proposition 3.5(1)–(2)) | `Papers/arxiv_2605_01695/Tikhonov.lean` | `embedWinfreeToKuramoto`, `winfree_embeds_into_kuramoto_inertial`, `winfree_embeds_into_kuramoto_firstOrder`, `tikhonov_phase_bound`, `tikhonov_vel_bound`, `classical_tikhonov_convergence` |
| Section 3 (Proposition 3.5(3), Eq. (23)) | `Papers/arxiv_2605_01695/TikhonovHigherDerivBase.lean`, `TikhonovHigherDerivGlobal.lean`, `TikhonovHigherDerivPoly.lean`, `TikhonovHigherDeriv.lean` | `tikhonov_higher_deriv_bound` |
| Section 4 & Theorem 1.1 (Lemma 4.1, Proposition 4.3, Theorem 1.1) | `Papers/arxiv_2605_01695/Pathwise.lean` | `PartialTrappingBound`, `partial_trapping`, `partial_oscillator_death`, `pathwise_synchronization` |
| Section 5 (Theorem 5.1) | `Papers/arxiv_2605_01695/QualitativeFirstOrder.lean` | `winfreeUnimodal`, `existsUnique_alphaInf`, `ha_park_ryoo_first_order_sync` |
| Section 5 & Theorem 1.3 | `Papers/arxiv_2605_01695/Qualitative.lean` | `qualitative_zero_inertia_sync`, `qualitative_zero_inertia_sync_of_mem_Ioo` |
| Section 6–7 (Lemma 6.1, Question 6.2, Conjectures 7.1–7.2) | `Papers/arxiv_2605_01695/VolumeAndConjectures.lean` | `velocityCylinderRadius`, `closedVelBall`, `volume_form_R_only_obstruction`, `RefinedLyapunovConjecture`, `UniformPathwiseSyncConjecture`, `LargeInertiaGlobalSyncConjecture` |
| Formalization note counterexample (Proposition 3.5) | `Papers/arxiv_2605_01695/Errata.lean` | `errataTikhonovSol`, `tikhonov_half_factor_counterexample` |
| Section 7 open conjectures refutation (Conjectures 7.1–7.2) | `Papers/arxiv_2605_01695/ConjecturesRefutation.lean` | `dilutionSol`, `not_hasOscillatorDeath_dilutionSol`, `not_uniformPathwiseSyncConjecture`, `not_largeInertiaGlobalSyncConjecture` |
| Section 6 open question refutation (Question 6.2) | `Papers/arxiv_2605_01695/LyapunovRefutation.lean` | `periodic_lyapunov_int`, `exists_lyapunov_lower_bound`, `not_refinedLyapunovConjecture`, `not_open_conjectures` |

## Formalization Notes

The following minor typographical constant discrepancy occurs in the compiled source `main_v2.tex` (`arXiv:2605.01695v1`). It leaves all main results of the paper intact and is formalized with a compiling counterexample in `Papers/arxiv_2605_01695/Errata.lean` alongside the sharp amended statements in `Tikhonov.lean`.

### 1. Leading Factor $\frac{1}{2}$ in Quantitative Tikhonov Bounds (Proposition 3.5)

- **Source location**: `main_v2.tex` (`arXiv:2605.01695v1`), Section 3, Proposition 3.5 (Eqs. (21)–(22), lines 644–649).
- **Note**: Proposition 3.5 states the phase and velocity error bounds between the inertial solution $\Theta(m, t)$ and the first-order solution $\Theta(0, t)$ with a leading factor $\frac{1}{2}$ on the initial-mismatch terms:
  $$\|\Theta(m, t) - \Theta(0, t)\|_\infty < \frac{1}{2} m \bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{4\kappa t},$$
  $$\|\dot{\Theta}(m, t) - \dot{\Theta}(0, t)\|_\infty < \frac{1}{2}\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{-t/m} + 2m\kappa(\|\mathcal{V}\|_\infty + 2\kappa) + 2m\kappa\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{4\kappa t}.$$
  Because Lemma 3.3 embeds the $N$-oscillator Winfree model into the $4N$-oscillator Kuramoto model with coupling strength $\tilde{\kappa} = 2\kappa$ (by adjoining a phase-reflected copy $-\Theta$ and $2N$ stationary oscillators at $0$), the phase diameter satisfies $\mathcal{D}(\widetilde{\Omega}^0 - \widetilde{\mathcal{V}}) = 2\|\Omega^0 - \mathcal{V}\|_\infty$ while the sup-norms satisfy $\|\Theta\|_\infty = \|\Phi\|_\infty$ and $\|\Omega^0 - \mathcal{V}\|_\infty = \|\widetilde{\Omega}^0 - \widetilde{\mathcal{V}}\|_\infty$ (whereas Eq. (24) inaccurately applied the diameter identity $\|\Theta\|_\infty = \frac{1}{2}\mathcal{D}(\Phi)$ to $\|\Phi\|_\infty$, introducing a spurious $\frac{1}{2}$ factor on $\|\Omega^0 - \mathcal{V}\|_\infty$). At $t = 0$, $\|\dot{\Theta}(m, 0) - \dot{\Theta}(0, 0)\|_\infty = \|\Omega^0 - \mathcal{V} + \kappa R(\Theta^0)\sin\Theta^0\|_\infty$, which can equal $\|\Omega^0 - \mathcal{V}\|_\infty$ when $\sin\Theta^0 = 0$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2605_01695.tikhonov_half_factor_counterexample` constructs the exact $N = 1$ inertial solution `errataTikhonovSol` with $\theta^0 = 0$, $\nu = 0$, $\omega^0 = 1$, $\kappa = 10^{-3}$, and $m = 1$, where $\Theta(0, t) \equiv 0$, $\|\dot{\Theta}(m, 0) - \dot{\Theta}(0, 0)\|_\infty = 1$ (exceeding the stated RHS $< 0.51$ at $t = 0$), and $\|\Theta(m, 2) - \Theta(0, 2)\|_\infty > 0.86$ (exceeding the stated RHS $< 0.51$ at $t = 2$).
- **Amended statement (`Tikhonov.lean`)**: `Papers.arxiv_2605_01695.tikhonov_phase_bound` and `Papers.arxiv_2605_01695.tikhonov_vel_bound` prove the sharp bounds without the spurious $\frac{1}{2}$ factor on the initial-mismatch terms:
  $$\|\Theta(m, t) - \Theta(0, t)\|_\infty < m\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{4\kappa t},$$
  $$\|\dot{\Theta}(m, t) - \dot{\Theta}(0, t)\|_\infty < \bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{-t/m} + 2m\kappa\bigl(\|\mathcal{V}\|_\infty + 2\kappa\bigr) + 2m\kappa\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{4\kappa t}.$$

## Source & Attribution

- **Title**: *Relaxation dynamics of the Inertial Winfree model*
- **Authors**: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
- **Source**: `arXiv:2605.01695v1` (<https://arxiv.org/abs/2605.01695>)
- **Copyright**: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty disclaimer**: The original work and this adaptation are provided "as-is" without warranties of any kind (CC BY 4.0 Section 5).
- **Modification notice**: AI-generated Lean 4 formalization translating and adapting the definitions, theorem statements, and proofs from `main_v2.tex` into Lean 4.
- **Non-endorsement**: Neither the original authors nor Creative Commons endorse this formalization.
