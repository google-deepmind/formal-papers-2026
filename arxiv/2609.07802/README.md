# Formalization of `arXiv:2609.07802v1`

L. D. Abreu and P. Patil, *Non-asymptotic bounds for the average singular value of a complex
Gaussian matrix*, arXiv:2609.07802v1 (2026).

## Source & Attribution

- **Source:** <https://arxiv.org/abs/2609.07802v1>
- **License of the source:** arXiv non-exclusive distribution license (`arXiv-1.0`). Contributed
  by an author of the paper under the Google CLA. The Lean 4 formalization is licensed under
  Apache-2.0.

## Section map

| Paper | Lean declaration | File |
| :--- | :--- | :--- |
| (1.1) `α_ℂ(d)`, `Δ_d`, (1.5) `ℓ_x`, `H_d`, (1.10) `Λ_d`, (1.11) `Ω_d`, (1.13) `Y_d` | `alphaC`, `Delta`, `ell`, Mathlib `harmonic`, `Lambda`, `Omega`, `Y` | `Defs.lean` |
| (1.2)–(1.3) Ky Fan / variational form | `isGreatest_re_trace`, `re_trace_polar`, `alphaC_eq_variational` | `KyFan.lean` |
| `α_ℂ(1) = √π/2` | `alphaC_one` | `Lemma5.lean` |
| (1.4) Marchenko–Pastur limit | `tendsto_alphaC`, `marchenkoPastur_sqrt_moment` | `AllOrders.lean`, `Asymptotics.lean` |
| **Theorem 1** (1.7) | `theorem1` (parts `theorem1_lower_pos`, `theorem1_lower`, `theorem1_upper` in `Identify.lean`) | `MainTheorem.lean` |
| (1.8), monotonicity | `enclosure_width`, `strictAntiOn_alphaC` | `MainTheorem.lean` |
| (1.9) | `alphaC_bounds` | `MainTheorem.lean` |
| `Λ_d > 0`, `Ω_d > 0` | `Lambda_pos`, `Omega_pos` | `MainTheorem.lean` |
| **Corollary 2** (1.12) | `corollary2` | `MainTheorem.lean` |
| **Proposition 3** (1.14) | `prop3` (parts `Y_zero`, `Y_one`, `Y_recurrence`) | `Recurrence.lean` |
| **Theorem 4** (1.15)–(1.16) | `theorem4_exists`, `theorem4_unique_alpha`, `theorem4_unique_delta` | `Asymptotics.lean` |
| (1.17), (1.18) | `alpha_leading`, `delta_leading` | `Asymptotics.lean` |
| Second-order asymptotics (weak form of (1.17)) | `alpha_second_order` | `Asymptotics.lean` (proof in `SecondOrder.lean`) |
| (1.20), (1.21) | `sq_decrement_bound`, `sq_bounds` | `MainTheorem.lean` |
| (2.1) at `a = b = −½, c = 1` | `hasSum_F_one` | `Recurrence.lean` |
| (2.2), (2.3) | `lintegral_sum_eigenvalues_eq`, `Y_eq_sqrt_pi_mul_sum_u` | `LUE.lean` |
| (2.8)–(2.11), (3.1) | `laguerre_connection`, `integral_genLaguerreHalf_mul`, `u_eq_sum`, `hasSum_u`, `hasSum_Y` | `Recurrence.lean` |
| **Lemma 5** | `lemma5` | `Lemma5.lean` |
| **Lemma 6**, (4.6) | `lemma6`, `curvature_series_comparison` | `MainTheorem.lean` |

## Formalization Notes

- **Normalization.** `G_d` is distributed as PaperLib's
  `ProbabilityTheory.stdComplexGaussianMatrix d d` (entries with `|z|² ~ Exp(1)`, i.e. density
  `π⁻¹ e^{-|z|²}`), as in the paper. The sum of singular values in (1.1) is PaperLib's nuclear
  norm `Matrix.matrixNuclearNorm` (built on Mathlib's `LinearMap.singularValues`), and (1.2) is
  PaperLib's Ky Fan principle `Matrix.isGreatest_re_trace_isUnitaryCols`.
- **LUE density (2.2).** Proved from PaperLib's complex Wishart eigenvalue law, Laguerre
  orthogonality and Andréief's identity, so no external result is assumed.
- **Proofs that differ from the paper.**
  1. **Proposition 3.** The paper derives (1.14) from the continuous dual Hahn recurrence
     (2.4)–(2.7) via Carlson continuation. Here (1.14) is proved directly from (2.3) and
     (2.10): `Y_{n+1} = (√π/2) Σ_{m≤n} a_m² e_{n−m}`, and that convolution satisfies the
     recurrence by a telescoping certificate (`Convolution.lean`). The objects of (2.4)–(2.7)
     are therefore not formalized.
  2. **Theorem 4.** The paper uses singularity analysis (Flajolet–Odlyzko transfer and
     DLMF 15.8.10) of (3.1). Here the proof stays with the recurrence (1.14):
     - `FormalSolution.lean` solves (1.14) formally by
       `Φ_K(x) = Σ_{j≤K} x^{3/2−2j}(P_j log x + Q_j)` with residual `O(d^{−2K−1})`. It uses
       Taylor expansion of `x^p(A log x + B)` (`LogPowTaylor.lean`, `BoxSum.lean`).
     - The two free constants `Q_0 = 8/(3π)` and `Q_1 = (γ + 6 log 2 − 17/6)/(16π)` come from
       the second-order asymptotics `alpha_second_order`, a weak form of (1.17) proved in
       `SecondOrder.lean` from the exact decomposition of the
       convolution (2.10) (`ConvDecomp.lean`) and Wallis-type bounds (`HalfCoeffAsymp.lean`).
     - A Casoratian stability lemma (`Stability.lean`) turns `√d (Y_d − Φ_K(d)) → 0` into
       `Y_d − Φ_K(d) = O(d^{3/2−2K})`. This gives (1.15) for every `M` (`AllOrders.lean`).
     - (1.16) then follows by Taylor expansion at `d + 1` (`DeltaFormal.lean`).
     The generating functions (2.11), (3.1) are still proved (`hasSum_u`, `hasSum_Y`) but are
     not used.
  3. **Gauss's sum** `F(1) = 4/π` is proved from a closed form for the partial sums and
     Wallis' product (`GaussSum.lean`), not from Gauss's theorem for `₂F₁` in general.
  4. **Landau's constant** `Σ_j (c_j² − 1/(π(j+1))) = 4 log 2/π`, needed for `Q_1`, is proved
     through the elliptic-integral generating function of `c_j²` and Abel's theorem
     (`Landau.lean`).
  5. **(1.4).** The limit `α_ℂ(d) → 8/(3π)` is derived from `alpha_second_order`. The Marchenko–Pastur
     integral is computed separately (`marchenkoPastur_sqrt_moment`).
  6. The phrase "recursively computable" in Theorem 4 is informal. Existence and uniqueness of
     the coefficient sequences are formalized.
- **Lemma 6 at `d = 1`.** The proof of Theorem 1 uses Lemma 6 for `q_{d−1}` with `d = 2`,
  i.e. `q_1`, while Lemma 6 is stated for `d ≥ 2`. The proof of (4.6) covers every
  `0 < t < 1`, so the case is covered; `curvature_series_comparison` records the general form.
- **Figure 1** is numerical and not formalized.
