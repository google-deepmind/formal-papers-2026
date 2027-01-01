# Quantifying and minimizing collision intensity in stationary crowd flow

Lean 4 formalization of *"Quantifying and minimizing collision intensity in stationary crowd flow"*
by Yuri Ashrafyan and Diogo A. Gomes
([`arXiv:2611.07837v2`](https://arxiv.org/abs/2611.07837v2)), covering Sections 2–6 strictly
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`,
zero warnings, zero custom `axiom`s, and zero `megatheorem`s.

## Source & Attribution

- **Title**: *Quantifying and minimizing collision intensity in stationary crowd flow*
- **Author(s)**: Yuri Ashrafyan, Diogo A. Gomes
- **Copyright**: Copyright © 2026 Yuri Ashrafyan, Diogo A. Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.07837 (`arXiv:2611.07837v2`, revised 21 December 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0 (see `LICENSE`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Main Results

| Source Result (`arXiv:2611.07837v2`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Lemma 3.1 (`lem:Fr_asymptotics`) | `Papers.arxiv_2611_07837.lemma_3_1_influx_asymptotics` | `CollisionFunctional.lean` |
| Lemma 3.1 limit consequence | `Papers.arxiv_2611_07837.lemma_3_1_influx_limit` | `CollisionFunctional.lean` |
| Proposition 3.2 (`prop:collision_integral`) | `Papers.arxiv_2611_07837.proposition_3_2_collision_integral` | `CollisionFunctional.lean` |
| Section 4.2 `C²` influx limit remark | `Papers.arxiv_2611_07837.section_4_2_c2_influx_limit` | `StreamFunctionSetup.lean` |
| Lemma 4.1 (`lem:dense_distributional_kernel`) | `Papers.arxiv_2611_07837.lemma_4_1_distributional_kernel` | `KernelGeometry.lean` |
| Proposition 4.2 (`prop:dense_kernel_geometry`) | `Papers.arxiv_2611_07837.proposition_4_2_kernel_geometry` | `KernelBoundary.lean` |
| Example 4.3 (`ex:dense_disk_kernel`) | `Papers.arxiv_2611_07837.example_4_3_disk_coercivity_failure` | `CoercivityCompactness.lean` |
| Claim 1 (`cl:fixed_trace_compactness`) | `Papers.arxiv_2611_07837.claim_1_fixed_trace_compactness` | `CoercivityCompactness.lean` |
| Proposition 4.4 (`prop:dense_coercivity`) | `Papers.arxiv_2611_07837.proposition_4_4_coercivity` | `CoercivityCompactness.lean` |
| Remark 4.5 (`rem:dense_normalization_interpretation`) | `Papers.arxiv_2611_07837.remark_4_5_disk_normalization` | `CoercivityCompactness.lean` |
| Lemma 5.1 (`lem:relaxed_dense_closedness`) | `Papers.arxiv_2611_07837.lemma_5_1_relaxed_dense_closedness` | `RelaxedExistence.lean` |
| Proposition 5.2 (`prop:relaxed_dense_compactness`) | `Papers.arxiv_2611_07837.proposition_5_2_compactness` | `RelaxedExistence.lean` |
| Corollary 5.3 (`cor:relaxed_sublevels`) | `Papers.arxiv_2611_07837.corollary_5_3_sublevels` | `RelaxedExistence.lean` |
| Theorem 5.4 (`thm:relaxed_dense_existence`) | `Papers.arxiv_2611_07837.theorem_5_4_existence` | `RelaxedExistence.lean` |
| Theorem 5.5 (`thm:TD_strict_recovery`) | `Papers.arxiv_2611_07837.theorem_5_5_strict_recovery` | `StrictRecoveryRelaxation.lean` |
| Theorem 5.6 (`thm:relaxed_dense_relaxation_identity`) | `Papers.arxiv_2611_07837.theorem_5_6_relaxation_identity` | `StrictRecoveryRelaxation.lean` |
| Proposition 5.7 (duality and optimality) | `Papers.arxiv_2611_07837.proposition_5_7_duality` | `DualityOptimality.lean` |
| Proposition 5.8 (smooth sufficient condition) | `Papers.arxiv_2611_07837.proposition_5_8_smooth_optimality` | `DualityOptimality.lean` |
| Proposition 6.1 (`prop:radial_sector_minimum`) | `Papers.arxiv_2611_07837.proposition_6_1_radial_sector` | `ExampleRadial.lean` |
| Corollary 6.2 (zero-energy minimizers) | `Papers.arxiv_2611_07837.corollary_6_2_zero_collision_minimizers` | `ExampleSquareDisk.lean` |
| Proposition 6.3 (non-uniqueness on the square) | `Papers.arxiv_2611_07837.proposition_6_3_nonuniqueness` | `ExampleSquareDisk.lean` |
| Section 6.4 (disk saddle competitor) | `Papers.arxiv_2611_07837.section_6_4_disk_saddle_competitor` | `ExampleSquareDisk.lean` |
| Non-vacuity witness (Lemma 3.1) | `Papers.arxiv_2611_07837.witness_section_3_lemma_3_1` | `NonVacuity.lean` |
| Non-vacuity witness (Proposition 3.2) | `Papers.arxiv_2611_07837.witness_section_3_proposition_3_2` | `NonVacuity.lean` |
| Non-vacuity witness (Section 4.2 `C²` remark) | `Papers.arxiv_2611_07837.witness_section_4_2_c2` | `NonVacuity.lean` |
| Non-vacuity witness (Lemma 4.1, Proposition 4.2) | `Papers.arxiv_2611_07837.witness_section_4_kernel` | `NonVacuity.lean` |
| Non-vacuity witness (Sections 4.4 & 5) | `Papers.arxiv_2611_07837.witness_section_5_variational` | `NonVacuity.lean` |
| Non-vacuity witness (Proposition 6.1) | `Papers.arxiv_2611_07837.witness_section_6_radial` | `NonVacuity.lean` |
| Non-vacuity witness (Corollary 6.2, Prop. 6.3, §6.4) | `Papers.arxiv_2611_07837.witness_section_6_square_and_disk` | `NonVacuity.lean` |

## Formalization Notes

- **Verification status:** All 25 modules compile `sorry`-free with `0` warnings strictly under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom`
  declarations and zero `megatheorem`s.
- **No source discrepancies found:** Every result in Sections 2–6 of `arXiv:2611.07837v2` (revised
  21 December 2026) was formalized faithfully as stated, with zero mathematical errors or missing
  hypotheses discovered.
- **Supporting infrastructure:** Self-contained planar bounded-deformation (`BD`) compactness
  (`BDCompactness*.lean`), vector-measure weak-* compactness (`VectorMeasureWeakStar.lean`),
  boundary-preserving strict `TD²`-recovery (`StrictRecovery*.lean`), planar Lipschitz domain
  bridging (`PlanarLipschitzBridge.lean`), and Gauss–Green integration by parts
  (`BDGaussGreen*.lean`) are proved from first principles on top of Mathlib, TauCeti, and
  PaperLib.
