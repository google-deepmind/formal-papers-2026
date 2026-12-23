# Newton's Method and Policy Iterations for Viscous Hamilton--Jacobi Equations

Lean 4 formalization of *"Newton's Method and Policy Iterations for Viscous Hamilton--Jacobi Equations"* by Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, and Yuming P. Zhang ([`arXiv:2611.15678v2`](https://arxiv.org/abs/2611.15678)).

## Source & Attribution

- **Title**: *Newton's Method and Policy Iterations for Viscous Hamilton--Jacobi Equations*
- **Author(s)**: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
- **Copyright**: Copyright © 2026 Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2611.15678> (`arXiv:2611.15678v2`, revised 19 December 2026, `GGKTZ_revised.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source Result (`arXiv:2611.15678v2`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Remark 2 (`p`-cutoff Hamiltonian modification) | `Papers.arxiv_2611_15678.exists_modifiedHam_of_assumpA2` | `NewtonSetup` |
| Remark 3 (Newton step well-posedness & uniqueness) | `Papers.arxiv_2611_15678.newtonStep_unique` | `NewtonSetup` |
| Theorem 3.1 (Global `L^∞` convergence) | `Papers.arxiv_2611_15678.theorem_3_1_global_Linfty_convergence` | `GlobalConvergence` |
| Theorem 3.1 (via Assumption `A2` cutoff) | `Papers.arxiv_2611_15678.theorem_3_1_of_modifiedHam` | `GlobalConvergence` |
| Theorem 3.2 (Local quadratic convergence in `X_T`) | `Papers.arxiv_2611_15678.theorem_3_2_local_quadratic_convergence` | `LocalQuadratic` |
| Theorem 3.2 (in `paperXTNorm`) | `Papers.arxiv_2611_15678.theorem_3_2_local_quadratic_convergence_paperNorm` | `LocalQuadratic` |
| Lemma 4.1 (Per-step coefficient identity) | `Papers.arxiv_2611_15678.lemma_4_1_step_coeff_eq` | `PolicyIteration` |
| Lemma 4.1 (Policy iteration = Newton's method) | `Papers.arxiv_2611_15678.lemma_4_1_policy_eq_newton` | `PolicyIteration` |
| Corollary 4.2 (Policy iteration convergence) | `Papers.arxiv_2611_15678.corollary_4_2_policy_convergence` | `PolicyIteration` |
| Theorem 5.1 (Fully nonlinear local quadratic) | `Papers.arxiv_2611_15678.theorem_5_1_fully_nonlinear_local_quadratic` | `FullyNonlinear` |
| Theorem 5.1 (in `paperXTNorm`) | `Papers.arxiv_2611_15678.theorem_5_1_fully_nonlinear_local_quadratic_paperNorm` | `FullyNonlinear` |
| Theorem 6.1 (Small-viscosity Nash--Moser criterion, isotropic `C_b^{m+6}`) | `Papers.arxiv_2611_15678.theorem_6_1_nash_moser_criterion` | `NashMoserConvergence` |
| Lemma 6.2 (Spatial smoothing estimate, same/higher) | `Papers.arxiv_2611_15678.lemma_6_2_smoothing_same`, `lemma_6_2_smoothing` | `SpatialSmoothing` |
| Lemma 6.3 (Vanishing-moment approximation) | `Papers.arxiv_2611_15678.lemma_6_3_smoothing_approx` | `SpatialSmoothing` |
| Lemma 6.4 (`ε`-uniform linear `C_b^s` bound, jointly continuous derivatives) | `Papers.arxiv_2611_15678.lemma_6_4_linear_uniform` | `SmallViscosityLinear` |
| Lemma 6.5 (Heat Duhamel gradient Hölder bound) | `Papers.arxiv_2611_15678.lemma_6_5_heat_gradient_holder` | `HeatMildHolder` |
| Corollary 6.6 (Linear & step `C^{l+1, σ}` bounds) | `Papers.arxiv_2611_15678.corollary_6_6_linear_holder`, `corollary_6_6_step_holder` | `SmallViscosityLinear` |
| Lemma 6.7 (Residual identity) | `Papers.arxiv_2611_15678.lemma_6_7_residual_identity`, `lemma_6_7_residual_identity_Icc` | `NashMoserStep` |
| Proposition 6.8 (One-step estimate with continuous extension `residualExtension`) | `Papers.arxiv_2611_15678.proposition_6_8_onestep_estimate` | `NashMoserStep` |
| Lemma 7.1 (Linear PINN energy bound) | `Papers.arxiv_2611_15678.lemma_7_1_pinn_linear_energy` | `PINNCertificate` |
| Lemma 7.2 (Nonlinear PINN stability) | `Papers.arxiv_2611_15678.lemma_7_2_pinn_nonlinear_stability` | `PINNCertificate` |
| Lemma 7.3 (Inexact Newton PINN residual identity) | `Papers.arxiv_2611_15678.lemma_7_3_pinn_residual_identity` | `PINNCertificate` |
| Theorem 7.4 (A posteriori PINN Newton step bound) | `Papers.arxiv_2611_15678.theorem_7_4_pinn_aposteriori` | `PINNCertificate` |
| Remark after Theorem 7.4 (`L⁴` / calibration ratio) | `Papers.arxiv_2611_15678.slabL2Norm_gradSq_eq_L4_sq`, `pinn_calibration_ratio_le` | `PINNCertificate` |
| Non-vacuity witness (Sections 2--4) | `Papers.arxiv_2611_15678.witness_sections_2_to_4` | `PolicyIteration` |
| Non-vacuity witness (Section 5) | `Papers.arxiv_2611_15678.witness_section_5` | `FullyNonlinear` |
| Non-vacuity witness (Section 6, `IsotropicCb`) | `Papers.arxiv_2611_15678.witness_section_6` | `NashMoserConvergence` |
| Non-vacuity witness (Section 7) | `Papers.arxiv_2611_15678.witness_section_7` | `PINNCertificate` |

## Module Overview

- `Notation.lean`: Euclidean space `Euc n`, parabolic slab `Slab n T`, `XT n hT α`, parabolic Hölder norm `paperXTNorm` and norm equivalence (`paperXTNorm_equiv_norm`), and linear parabolic operator bridge.
- `NewtonSetup.lean`: Assumptions `A1`/`A2`, Remark 2 smooth `p`-cutoff modification (`exists_modifiedHam_of_assumpA2`), Newton iteration (`newtonStep`, `newtonSeq`), and Remark 3 well-posedness (`newtonStep_unique`).
- `GlobalConvergence.lean`: Theorem 3.1 global exponential `L^∞` convergence of Newton's method.
- `LocalQuadratic.lean`: Taylor remainder bounds and Theorem 3.2 local quadratic convergence in `X_T` and `paperXTNorm`.
- `PolicyIteration.lean`: Control representation `ControlRep`, per-step coefficient identity (`lemma_4_1_step_coeff_eq`), policy iteration coincidence (Lemma 4.1), convergence (Corollary 4.2), and non-degenerate witness `witness_sections_2_to_4`.
- `SymmetricMatrix.lean`: Real symmetric matrix carrier `SymMat n`, spatial Hessian `hessSymMat`, and normed slab Hölder composition.
- `FullyNonlinearSetup.lean`: Fully nonlinear PDE setup (`AssumpFN`, `IsClassicalFNSol`, linearized coefficients, `fnNewtonSeq`).
- `FullyNonlinear.lean`: Theorem 5.1 local quadratic convergence for fully nonlinear parabolic equations and witness `witness_section_5`.
- `SpatialHolder.lean`: Multi-index spatial derivatives `spatialPartial`, `HasBoundedSpatialDerivs`, `spatialNorm`, `spatialHolderNorm`, and `HasFiniteSpatialHolder`.
- `SpatialInterpolation.lean`: Non-uniform grid log-convexity and spatial Hölder interpolation inequalities.
- `BilinearLeibniz.lean`: Multi-index Leibniz rule for continuous bilinear maps and spatial Hölder closure.
- `SpatialTame.lean`: Characterization of spatial Hölder regularity and Moser-type tame product/commutator bounds.
- `MoserComposition.lean`: Mixed partials `jointPartial` and tame Moser composition estimate `spatialHolderNorm_comp_le`.
- `SmoothingKernel.lean`: Nonnegative mollifiers, arbitrary-order vanishing-moment kernels `SmoothingKernel n r`, and `smoothOp`.
- `SpatialSmoothing.lean`: Lemmas 6.2 and 6.3 (`lemma_6_2_smoothing_same`, `lemma_6_2_smoothing`, `lemma_6_3_smoothing_approx`).
- `ViscousMaxPrinciple.lean`: Classical parabolic predicates `IsClassicalParabolicSol` and `SolvesViscousLin`, barrier maximum principles, and uniqueness.
- `HeatMildHolder.lean`: Rescaled heat Duhamel mild solution `heatMildSol` and Lemma 6.5 (`lemma_6_5_heat_gradient_holder`).
- `HeatMildSol.lean`: Higher-order spatial differentiation and Duhamel representation of linear viscous solutions.
- `BieleckiExistence.lean`: Jointly continuous spatial regularity `HasContBoundedSpatialDerivs`, uniform limit preservation, and Bielecki existence.
- `SmallViscosityLinear.lean`: Non-circular `ε`-uniform `C_b^s` linear estimate returning jointly continuous spatial derivatives (Lemma 6.4) and `C^{l+1, σ}` gradient Hölder bounds with explicit `HasContBoundedSpatialDerivs` hypotheses (Corollary 6.6).
- `NashMoserIntegrals.lean`: Sharp `|·|_0`-endpoint tame inner products and parametric interval-integral regularity helpers.
- `NashMoserStep.lean`: Local Hamiltonian smoothness `HamLocalSmooth`, Lemma 6.7 (`lemma_6_7_residual_identity`, `lemma_6_7_residual_identity_Icc`), continuous residual extension `residualExtension`, and Proposition 6.8 (`proposition_6_8_onestep_estimate`).
- `NashMoserParams.lean`: Closed-form Section 6 exponents (`nmExpA`, `nmSigma`, `nmExpP`, `nmExpChi`, `nmEta`, `nmOmega`) matching the 5-term Step 2/3 proof of `arXiv:2611.15678v2`.
- `NashMoserBootstrap.lean`: Isotropic space--time class `IsotropicCb`, `InitGuessSmooth`, iterate construction (`NMState`, `nmStateSeq`), uniqueness (`nm_iterates_unique`), and Step 2 drift/correction bounds.
- `NashMoserInduction.lean`: One-step high-norm residual recurrence (`nm_res_holder_step_rec`) and global `(ε, θ₀)`-uniform 5-term Step 1--3 induction closure (`nm_bootstrap_induction`).
- `NashMoserConvergence.lean`: Step 4 classical limit passage (`nm_limit_sol`), Theorem 6.1 (`theorem_6_1_nash_moser_criterion` with `IsotropicCb`, plus `theorem_6_1_nash_moser_criterion_of_initGuess`), and non-vacuity witness `witness_section_6`.
- `TorusEnergy.lean`: Torus measure on `[0, 2π]^n`, `2π`-periodic smooth functions, parabolic energy norms, and periodic integration by parts.
- `PINNCertificate.lean`: Section 7 PINN residuals, Gronwall-based Lemma 7.1, Lemma 7.2, Lemma 7.3, Theorem 7.4, calibration remarks, and witness `witness_section_7`.

## Formalization Notes

- **Fidelity to `arXiv:2611.15678v2`:** Matches the updated 19 December 2026 long version (`GGKTZ_revised.tex`):
  - **Lemma 4.1:** includes the standalone per-step coefficient identity `lemma_4_1_step_coeff_eq` assuming only pointwise differentiability of `H(x, ·)` at `Du^k(x, t)`.
  - **Lemma 6.4:** explicitly proves bounded jointly continuous spatial derivatives through order `s` on `ℝⁿ × [0, T]` (`HasContBoundedSpatialDerivs n T s h`) using the independent `linear_holder_bound_of_cb` (from Lemma 6.5) and spatial-interpolation Cauchy limit without circularity.
  - **Corollary 6.6:** explicitly assumes `HasContBoundedSpatialDerivs` for `R_k`, `D_p H(x, D ũ^k)`, and `h^k` through orders `m`, `l`, and `l + 1`.
  - **Proposition 6.8:** takes an explicit continuous extension `R` of `f_ε[u]` to `ℝⁿ × [0, T]` with `HasContBoundedSpatialDerivs n T N` for `u` and `R`, and bounds the explicit continuous extension `residualExtension`.
  - **Theorem 6.1:** takes the exact isotropic space--time hypothesis `IsotropicCb n T (m + 6) u0` (`|β| + j ≤ m + 6`) and preserves the 5-term Step 2/3 bootstrap proof of `GGKTZ_revised.tex` (`nmEta`, `nmOmega`).
  - **Section 7:** preserves the torus definition `𝕋^n = (ℝ / 2πℤ)^n`, the `C^{2,1}(𝕋^n × [0, T])` regularity convention, the Gronwall proof of Lemma 7.1, and the initial-data hypotheses of Lemma 7.3.
- **Global & local Newton norms:** Sections 3 and 5 include both `TauCeti`'s bundled `XT n hT α` norm statements (`theorem_3_2_local_quadratic_convergence`, `theorem_5_1_fully_nonlinear_local_quadratic`) and explicit paper-norm variants (`_paperNorm`) using `paperXTNorm` via `paperXTNorm_equiv_norm`.
- **Unconditional non-vacuity:** Explicit, non-degenerate concrete witnesses are formalized for Sections 2--4 (`witness_sections_2_to_4`), Section 5 (`witness_section_5`), Section 6 (`witness_section_6`, using `IsotropicCb 1 1 7`), and Section 7 (`witness_section_7`), verifying that all hypotheses are jointly satisfiable without degeneracy (`u ≠ u⁰`).
- **Scope:** Section 8 (numerical experiments, tables, and figures) is out of scope.
- **Completeness:** Every declaration compiles `sorry`-free with `0` warnings under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
