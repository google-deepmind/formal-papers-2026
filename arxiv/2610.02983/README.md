# From Continuous to Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the transfer from a continuous parabolic Carleman estimate to time- and space-discrete estimates, together with finite-element and Cartesian realizations and their control consequences.

Public source reviewed: [arXiv:2610.02983v2](https://arxiv.org/abs/2610.02983v2). The Lean implementation is adapted from [Yu Wang’s repository at `617dbd4cc8a1`](https://github.com/MrGodfrey/LeanTransferDiscreteCarleman/tree/617dbd4cc8a13b9a5026644b51088d721b9bddf6).

## Source & Attribution

- **Title**: *From Continuous to Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes*
- **Author(s)**: Qi Lü and Yu Wang
- **Copyright**: Copyright © 2026 Qi Lü and Yu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02983v2 (`arXiv:2610.02983v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

The original Lean code and its port are copyright 2026 Yu Wang and distributed under the Apache License, Version 2.0. The source paper retains its own license.

## Section map

Each row gives the printed result, a package declaration, and the corresponding public PDF page. Declaration names below are relative to `Papers.arxiv_2610_02983`. Several results have distinct finite-element and Cartesian implementations. The original repository gives the [complete cross-reference to 120 declarations](https://github.com/MrGodfrey/LeanTransferDiscreteCarleman/blob/617dbd4cc8a13b9a5026644b51088d721b9bddf6/governance/PAPER_COVERAGE.md).

| Printed result | Subject | Lean declarations |
| --- | --- | --- |
| [Theorem 2.1](https://arxiv.org/pdf/2610.02983v2#page=10) | Uniform transfer with load and state estimates | `OriginalForm.transfer_uniform` |
| [Corollary 2.2](https://arxiv.org/pdf/2610.02983v2#page=11) | Uniform mesh-scale criterion | `OriginalForm.scale_uniform` |
| [Corollary 2.3](https://arxiv.org/pdf/2610.02983v2#page=11) | Heat-equation scaling | `OriginalForm.heat_scale_uniform` |
| [Lemma 3.1](https://arxiv.org/pdf/2610.02983v2#page=11) | Weighted parabolic regularity and shifted-form boundedness and coercivity | `Section3.complete_uniform`, `Section3.shift_solved_uniform` |
| [Lemma 3.2](https://arxiv.org/pdf/2610.02983v2#page=13) | Time-cell weight bounds | `CellEstimates.global_cell_bounds` |
| [Lemma 3.3](https://arxiv.org/pdf/2610.02983v2#page=14) | Weighted backward-Euler maximal regularity | `Section3.euler_solved_uniform` |
| [Lemma 3.4](https://arxiv.org/pdf/2610.02983v2#page=15) | Frozen continuous maximal regularity | `Section3.frozen_solved_uniform` |
| [Theorem 3.5](https://arxiv.org/pdf/2610.02983v2#page=16) | Weighted temporal discretization error estimate | `Section3.temporal_arbitrary_uniform` |
| [Lemma 4.1](https://arxiv.org/pdf/2610.02983v2#page=17) | Spatial estimate | `OriginalForm.spatial_uniform` |
| [Theorem 4.2](https://arxiv.org/pdf/2610.02983v2#page=19) | Combined error estimate | `OriginalForm.combined_uniform` |
| [Proposition 6.1](https://arxiv.org/pdf/2610.02983v2#page=21) | Conforming piecewise affine finite elements | `finite_halfspace_p1_realization` |
| [Proposition 6.2](https://arxiv.org/pdf/2610.02983v2#page=23) | Cartesian finite differences on a box | `cartesian_numericalData_of_box` |
| [Lemma 7.1](https://arxiv.org/pdf/2610.02983v2#page=24) | Forward and adjoint evolutions | `Physical.physical_duality_lemma` |
| [Theorem 7.2](https://arxiv.org/pdf/2610.02983v2#page=25) | Observability | `Physical.box_cartesian_physical_observability` |
| [Theorem 7.3](https://arxiv.org/pdf/2610.02983v2#page=27) | Control cost and terminal error | `Physical.box_cartesian_physical_control` |
| [Lemma 7.4](https://arxiv.org/pdf/2610.02983v2#page=29) | Low-frequency reverse estimate | `Physical.filter_reverse` |
| [Theorem 7.5](https://arxiv.org/pdf/2610.02983v2#page=29) | Filtered observability | `Physical.box_cartesian_filtered_observability` |
| [Corollary 7.6](https://arxiv.org/pdf/2610.02983v2#page=29) | Filtered terminal control | `Physical.box_cartesian_filtered_control` |
| [Proposition 7.7](https://arxiv.org/pdf/2610.02983v2#page=30) | Nested finite-element coarse spaces | `Physical.p1_coarse_filter_rayleigh` |
| [Proposition 7.8](https://arxiv.org/pdf/2610.02983v2#page=30) | Coarse Cartesian grids | `Physical.fd_dividing_filter_rayleigh` |
| [Corollary 7.9](https://arxiv.org/pdf/2610.02983v2#page=31) | Null-control limits under independent refinements | `Physical.box_cartesian_controls_null_limits` |
| [Proposition A.1](https://arxiv.org/pdf/2610.02983v2#page=36) | Spatial operators | `higherCoefficient_spatial_operators` |
| [Corollary A.2](https://arxiv.org/pdf/2610.02983v2#page=37) | Finite-element and Cartesian analytic data | `box_full_spatial_analytic_realization` |
| [Proposition A.3](https://arxiv.org/pdf/2610.02983v2#page=37) | Continuous heat input | `box_heat_continuous_data` |
| [Lemma B.1](https://arxiv.org/pdf/2610.02983v2#page=38) | Boundary and corner affine approximation in H² | `physicalBox_h2_boundary_affine` |
| [Lemma B.2](https://arxiv.org/pdf/2610.02983v2#page=39) | Weighted Kuhn approximation | `allowed_weight_cartesianKuhn_approximation` |

## Formalization Notes

The public v2 TeX body matches v1 after removing comments and normalizing whitespace. The statement numbers and PDF pages in the table were checked against v2. Appendices C and D supply proofs for the control-limit and filtered-control results in Section 7.

The transfer estimates quantify their constants before the discretizations, loads, and states. The state-residual bound uses a bounded right inverse of the load map. In the finite-difference realization each axis has its own constant step size. The control results distinguish a small full terminal state from a vanishing filtered projection.

For the stretched coordinate grids of Remark 6.1, each nodal reconstruction belongs to the global Dirichlet Sobolev space. The theorem `StretchedCartesian.ChartFamily.physical_stiffness_defect` bounds the difference between the conservative difference operator and the continuous gradient pairing by the squared mesh width times the two oppositely weighted Sobolev norms. The nodal load has a stable right inverse, and each physical nodal hat has a relative mass defect bounded by the squared mesh width. The centered first moment of the same hat has norm bounded by the squared mesh width times its dual mass. The weighted physical mass controls the reconstructed norm in both directions. The regional observation estimate holds for both weight signs, and the reconstructed nodal test has a weighted weak-gradient error of order h times the maximum weight scale. The time-dependent test has the required endpoint and derivative bounds. In the square-root mass coordinates the conservative operator is self-adjoint. The clipped boundary patches support affine approximations of the original Sobolev function and have multiplicity at most 3ᵈd!. A cellwise squared-mesh-width estimate gives the global weighted second-order value and first-order gradient errors. The numerical heat thresholds include the quadratic stiffness defect. The theorem `StretchedCartesian.ChartFamily.physical_weighted_approximation` applies the patch bounds to the actual mass-normalized nodal moment and reconstruction. On these same spaces, the mass comparison, right inverse, and regional observation estimates are uniform over the grid family. The theorem `StretchedCartesian.ChartFamily.physical_box_heat_estimates` proves the load and direct state-residual estimates for both difference orientations on the fixed physical box. For smooth stretchings with positive lower derivative and comparable axis counts, the constants precede both discretizations, and the cutoff uses the exponents −4/5 for mesh width and −2/5 for time step. For the coordinate map x ↦ x + x², consecutive physical cell widths differ by 2/n². The theorem `StretchedCartesian.ChartFamily.quadratic_box_heat_estimates` realizes both estimates on arbitrarily fine nonuniform grids in every positive dimension.

In Remarks 7.1 and 7.3, `Physical.physicalMeshScale_parabolic_bounds` gives upper and lower bounds proportional to the mesh width raised to the power −4/5 under a parabolic time-step upper bound. The spectral subspace in Remark 7.4 satisfies the Rayleigh estimate of `Physical.spectralFilter_rayleigh_le`. For Remark 7.6, the box and finite-halfspace piecewise affine theorems and the Cartesian difference theorem identify all weak accumulation points of the actual filtered controls as continuous regional null controls. In Remark 7.2, the square root of the vanishing penalty is the terminal-state factor for the constructed controls. For Remark 7.5, `Physical.partial_spectral_bound_at_effective_cutoff` takes the given partial spectral inequality on the same operator and observation to the cutoff defined by the maximum of the spatial mesh width and the time step raised to the inverse spectral exponent. The usable frequency range grows without bound along independent refinements. The subsequent control implications invoke the external results cited in the paper.

For the bounded nonnegative potential in Remark A.1, `finite_halfspace_positive_potential_domain_and_graph` identifies the perturbed Dirichlet operator domain and bounds the full second-order Sobolev norm. For the same perturbation, `finite_halfspace_positive_potential_interval_heat_CE` proves the continuous Carleman estimate for both signs and the twice differentiable time weights. The threshold is chosen before the weights and trajectories. For consistent-mass conforming P1 elements on a bounded convex polytope in dimensions up to three, `Physical.finite_halfspace_p1_positive_potential_carleman` proves the periodic load and direct residual bounds in both orientations as well as the physical load bound. The theorem `Physical.finite_halfspace_p1_positive_potential_physical_control` gives observability and an actual regional control with mesh-independent cost and an exponentially small terminal state. Section 8 illustrates Theorem 7.3 numerically. The theorem inventory covers the estimates and controls in Sections 2–7 and Appendices A–B. The measured plots and runtimes in Section 8 are empirical results.

[Scope and theorem names in the original repository](https://github.com/MrGodfrey/LeanTransferDiscreteCarleman/blob/617dbd4cc8a13b9a5026644b51088d721b9bddf6/governance/analysis/V1-remarks.md)
