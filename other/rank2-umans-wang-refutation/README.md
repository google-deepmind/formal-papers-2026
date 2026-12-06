# Unconditional Super-Chebyshev Refutations of Unrestricted Rank-2 Umans-Wang, Critical `(1/3, 1/3)` Heavy-Line Rigidity, and Higher-Rank `(1/3, 1/3)` Refutations

This package contains a complete, end-to-end 13-module Lean 4 (`v4.36.0`) formalization (`13,286` lines across 13 modules, every file `<= 1,483` lines and max column `<= 100`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero `PaperLib` megatheorems. Every module contributes strictly beyond Chebyshev's `2 * beta < 1 - alpha` barrier (`google-deepmind/formal-papers-2025/arxiv/2511.10851`) and beyond He and Sahai's 1D arithmetic-progression refutation (`arXiv:2608.06681`), completely sealing the phase diagram across `0 < alpha < 1 / 2`:

1. **Subcritical unrestricted rank 2 (`0 < alpha < 1 / 3`):** First unconditional super-Chebyshev refutation of **unrestricted** `BoundedRankStrongDivisorConjecture 2 alpha beta`, jumping discontinuously to `beta = 13 / 36 > 1 / 3` right up to `alpha = (1 / 3)^-`.
2. **Critical `(1 / 3, 1 / 3)` Mobius-plane destruction and `100% - o(1)` heavy-line rigidity:** Destroys the inversive / Mobius-plane barrier right AT `(1 / 3, 1 / 3)` via bounded doubling of lattice slices, `PaperLib` Balog-Szemeredi-Gowers, Schoen-Sisask / Bloom-Sisask quasi-polynomial Bohr almost periodicity (`dim Q = O((log K)^4)`), `2`-proper `CenteredProgression` covering, Minkowski successive minima, and `PaperLib` Szemeredi-Trotter (`not_nonHeavy_rank2_one_third_one_third`), while proving the exact smooth-absorption phase transition (`smooth_absorption_two_rough_factors`) and Balanced Hyperbolic-Parabolic Barrier (`balanced_parabolic_barrier_cover`).
3. **Supercritical rigidity (`1 / 3 < alpha < 1 / 2`) and arbitrary-rank `(1 / 3, 1 / 3)` refutations:** Refutes non-heavy rank-2 GAPs up to `2 * beta < 2 / 3` across all `1 / 3 < alpha < 1 / 2` (`not_nonHeavy_rank2_above_third`) and refutes `(1 / 3, 1 / 3)` unconditionally up to `beta < 3 / 8` for arbitrary-rank unbalanced and reduced-step GAPs (`not_unbalanced_gap_one_third_one_third`, `not_reducedStep_gap_one_third_one_third`).

## Source & Attribution

- **Title**: *Unconditional Super-Chebyshev Refutations of Unrestricted Rank-2 Umans-Wang, Critical (1/3, 1/3) Heavy-Line Rigidity, and Higher-Rank (1/3, 1/3) Refutations*
- **Author**: Jonas Hertner
- **Copyright**: Copyright (c) 2026 Jonas Hertner.
- **License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0). Original mathematical proofs and Lean 4 formalization contributed directly by the sole author.

## Complete Phase Diagram Across `0 < alpha < 1 / 2`

1. **Subcritical Unrestricted Rank 2 (`0 < alpha < 1 / 3`, `TriplePrimeRank2Potential.lean`, `SuperChebyshevRank2Classification.lean`, `SuperChebyshevRank2Refutation.lean`):**
   Using unbalanced 3-prime products `p_1 * p_2 * p_3 <= n`, a finite Line Pair-Capacity Lemma (`line_pair_capacity_bound`), a finite `n^(-eta)`-Potential-Drop Iteration (`potential_drop_iteration`), composite-modulus lattice packing (`noncollinear_card_mul_coprime_le`) plus shrunken-box primitive-direction counting (`shrunken_box_primDir_card_le`), and both-sided Kovari-Sos-Turan (`forward_kst_bound`, `reverse_kst_s1_bound`, `reverse_kst_s2_bound`, `reverse_kst_general_bound`), we break strictly past Chebyshev for **unrestricted** `BoundedRankStrongDivisorConjecture 2 alpha beta` with zero side-ratio or step-ratio assumptions:
   - `not_boundedRankStrongDivisorConjecture_two_superChebyshev`: refutes all `0 < alpha < 1 / 3` and `2 * beta < 1 - 5 * alpha / 6` (gaining `+alpha / 6` over Chebyshev everywhere on `(0, 1 / 3)`).
   - `not_boundedRankStrongDivisorConjecture_two_reverseKST`: refutes all `3 / 10 < alpha < 1 / 3` and `2 * beta < 3 / 2 - 7 * alpha / 3` (gaining up to `+0.10` near `alpha = 3 / 10` and reaching `2 * beta >= 13 / 18`, i.e. `beta >= 13 / 36 > 1 / 3`, as `alpha -> (1 / 3)^-`).
   - `not_boundedRankStrongDivisorConjecture_two_smallAlpha`: refutes all `0 < alpha <= 3 / 19` and `2 * beta < 1 - 2 * alpha / 3` (doubling the Chebyshev gain to `+alpha / 3`).
   - `not_boundedRankStrongDivisorConjecture_two_thirteen_thirty_six` and `not_boundedRankStrongDivisorConjecture_two_one_third_subcritical`: unconditionally refute unrestricted rank-2 Umans-Wang at `beta = 13 / 36` and `beta = 1 / 3` for EVERY `0 < alpha < 1 / 3`.

2. **Critical Point `(1 / 3, 1 / 3)` Mobius-Plane Destruction & `100% - o(1)` Heavy-Line Rigidity (`CriticalAdditiveEnergyBSG.lean`, `QuasiPolyGAPExtraction.lean`, `CriticalLatticeSuccessiveMinima.lean`, `CriticalHeavyLineRigidity.lean`):**
   Purely incidence-geometric attacks at `(1 / 3, 1 / 3)` are blocked by the inversive (Mobius) plane `M(q)` (`q ~ n^(1/6)`), which satisfies every determinant-rigidity, `K_{2,3}`-free, point-line exclusion, and Szemeredi-Trotter axiom. Exploiting **bounded doubling of actual lattice slices** (`|S_p - S_p| <= 4 * R`):
   - `heavy_points_incidence_energy_lower_bound` and `exists_small_doubling_heavy_subset` combine additive energy, `PaperLib` Szemeredi-Trotter collinear quadruple pruning, and `PaperLib` Balog-Szemeredi-Gowers to extract a small-doubling heavy subset `U' subset U` with `K_1 = O((log n)^O(1))`.
   - `exists_bohrSet_subset_two_sub_two_zmod` and `exists_kProper_centeredProgression_covering_torsionFree` bridge `PaperLib`'s Bloom-Sisask / Schoen-Sisask quasi-polynomial Bohr almost periodicity (`AlmostPeriodicity.lean`) to `FreimanRuzsa.lean`, producing a quasi-polynomial covering of `U'` by translates of a `2`-proper `CenteredProgression` of rank `d = O((log K_1)^4) = O((log log n)^4)`.
   - `prime_lattice_branch_dichotomy`, `noncollinear_gap_primes_upper_bound`, and `not_nonHeavy_rank2_one_third_one_third` close the `n^(11/24 + o(1)) < n^(1/2 - o(1))` gap via two-branch Minkowski successive minima and Szemeredi-Trotter, refuting `NonHeavyRank2StrongDivisorConjecture eta (1 / 3) (1 / 3)` unconditionally for EVERY `eta > 0` and forcing `100% - o(1)` pairwise-intersecting heavy-line concentration right at `(1 / 3, 1 / 3)`.

3. **Exact `alpha = 1 / 3` Phase Transition, Balanced Parabolic Barrier, and Supercritical Rigidity (`HeavyLineRigidityAndBalancedBarrier.lean`, `SupercriticalNonHeavyRefutation.lean`):**
   - `smooth_absorption_two_rough_factors` and `smooth_absorption_rough_classification`: every `M`-rough `m in [1, n]` with `n <= M^3` has `m.primeFactorsList.length <= 2`, explaining why `k >= 3`-factor composite methods vanish right at `alpha = 1 / 3`.
   - `parabolic_barrier_identity` and `balanced_parabolic_barrier_cover`: explicit balanced `(2 * M - 1) x M` rank-2 cover (total area `O(M^2)`) containing every hyperbolic product `(t + i * s) * (t + j * s)` for `i, j < M` with `i * j < M` (including prime squares `(t + i * s)^2`).
   - `point_line_exclusion_le_one`, `heavy_lines_intersect_in_box_sharp` (`<= R + 1`), and `heavy_lines_inter_nonempty`: any two distinct heavy lines must intersect inside the original box `B`.
   - `not_nonHeavy_rank2_of_lt_half` and `not_nonHeavy_rank2_above_third` (with non-vacuity lemma `nonHeavyRank2StrongDivisorConjecture_of_no_heavy_lines`): refutes non-heavy rank-2 GAPs across all `0 < eta`, `0 < alpha < 1 / 2`, and `2 * beta < 2 / 3` (beating Chebyshev by up to `+1 / 6` across `1 / 3 < alpha < 1 / 2`).

4. **Arbitrary-Rank Refutations of `(1 / 3, 1 / 3)` Beyond He-Sahai (`HigherRankAndAsymmetricRefutation.lean`):**
   - `not_unbalanced_gap_strongDivisorConjecture` and `not_unbalanced_gap_one_third_one_third` (non-vacuity `gapFiberCount_eq_one_of_rank1`): refutes arbitrary-rank unbalanced GAPs (`0 < c < 1 / 3`) up to `beta < 3 / 8`, including `(1 / 3, 1 / 3)`.
   - `eventually_reducedStepSpan_ge`, `not_reducedStep_gap_strongDivisorConjecture`, and `not_reducedStep_gap_one_third_one_third` (non-vacuity `gapReducedStepSpan_unit_step`): matches He-Sahai's sharp constant `sqrt(8 / 27) * n^(3 / 4) / sqrt(log n)` for arbitrary rank and refutes `(1 / 3, 1 / 3)` for all `0 < c < sqrt(8 / 27)`.

## Module Architecture and Declaration Map (`Papers.rank2_umans_wang_refutation`)

| Module | Lines | Key Public Declarations |
| :--- | ---: | :--- |
| `Rank2UmansWangRefutation.lean` | 71 | `HasDivisorProperty`, `IsStrongDivisorPair`, `BoundedRankStrongDivisorConjecture` (verbatim `arXiv:2511.10851`) |
| `PrimeBandRosser.lean` | 230 | `scaledPrimeBand`, `eventually_card_scaledPrimeBand_ge`, `eventually_card_scaledPrimeBand_divisors_le`, `eventually_rpow_lt_const_mul_rpow` |
| `Rank2LatticeGeometry.lean` | 523 | `det2`, `IsNonCollinear`, `IsPrimDir`, `onLine`, `exists_collinear_line`, `line_box_geometry`, `noncollinear_card_mul_prime_le` |
| `HigherRankAndAsymmetricRefutation.lean` | 1,483 | `partialLinearSpace_maxDeg_lower_bound`, `gapFiberCount_eq_one_of_rank1`, `gapReducedStepSpan_unit_step`, `not_unbalanced_gap_strongDivisorConjecture`, `not_unbalanced_gap_one_third_one_third`, `eventually_reducedStepSpan_ge`, `not_reducedStep_gap_one_third_one_third` |
| `TriplePrimeRank2Potential.lean` | 1,448 | `noncollinear_card_mul_coprime_le`, `shrunken_box_primDir_card_le`, `ordered_noncollinear_triples_ge_cube`, `forward_kst_bound`, `reverse_kst_s1_bound`, `reverse_kst_s2_bound`, `reverse_kst_general_bound`, `line_pair_capacity_bound`, `potential_drop_iteration` |
| `SuperChebyshevRank2Classification.lean` | 1,333 | `primDirsInBox`, `card_image_le_of_kernel_vec`, `four_way_pair_classification`, `dyadic_direction_bucket`, `shrunken_box_sum_deg_le`, `shrunken_box_codeg_le`, `extract_heavy_pairs_from_potential_drop`, `extract_shrunken_box_from_M1a` |
| `SuperChebyshevRank2Refutation.lean` | 1,329 | `not_boundedRankStrongDivisorConjecture_two_superChebyshev`, `not_boundedRankStrongDivisorConjecture_two_reverseKST`, `not_boundedRankStrongDivisorConjecture_two_smallAlpha`, `not_boundedRankStrongDivisorConjecture_two_thirteen_thirty_six`, `not_boundedRankStrongDivisorConjecture_two_one_third_subcritical` |
| `HeavyLineRigidityAndBalancedBarrier.lean` | 693 | `smooth_absorption_two_rough_factors`, `smooth_absorption_rough_classification`, `parabolic_barrier_identity`, `balanced_parabolic_barrier_cover`, `point_line_exclusion_le_one`, `heavy_lines_intersect_in_box_sharp`, `heavy_lines_inter_nonempty`, `sum_cube_pointCount_le_szemerediTrotter` |
| `SupercriticalNonHeavyRefutation.lean` | 1,387 | `nonHeavy_choose_three_sum_le`, `nonHeavy_k23_szemerediTrotter_bound`, `NonHeavyRank2StrongDivisorConjecture`, `nonHeavyRank2StrongDivisorConjecture_of_no_heavy_lines`, `not_nonHeavy_rank2_of_lt_half`, `not_nonHeavy_rank2_above_third` |
| `CriticalAdditiveEnergyBSG.lean` | 1,161 | `intPt`, `intPt_injective`, `heavy_points_incidence_energy_lower_bound`, `exists_small_doubling_heavy_subset`, `card_primes_with_collinear_subset_le_szemerediTrotter` |
| `QuasiPolyGAPExtraction.lean` | 946 | `exists_bohrSet_subset_two_sub_two_zmod`, `exists_kProper_centeredProgression_covering_torsionFree` |
| `CriticalLatticeSuccessiveMinima.lean` | 1,394 | `det2Z`, `intBox`, `card_intBox_le_prod_of_linearIndependent`, `prime_lattice_branch_dichotomy`, `noncollinear_gap_primes_upper_bound` |
| `CriticalHeavyLineRigidity.lean` | 1,288 | `not_nonHeavy_rank2_one_third_one_third` |

## Formalization Notes

- **Direct `PaperLib` reuse & `2511.10851` compatibility:** Reuses `PaperLib.Combinatorics.Additive.{GeneralizedArithmeticProgression,BalogSzemerediGowers,AlmostPeriodicity,FreimanRuzsa}`, `PaperLib.NumberTheory.ExplicitPrimeBounds.Rosser1941`, and `PaperLib.Geometry.Incidence.PointLine.SzemerediTrotter` verbatim, matching `Papers.arxiv_2511_10851.IsStrongDivisorPair` character-for-character with zero megatheorems.
- **Exact open frontier:** Unrestricted rank-2 Umans-Wang is unconditionally refuted strictly past Chebyshev across ALL `0 < alpha < 1 / 3` (including `beta = 13 / 36 > 1 / 3`), non-heavy rank-2 GAPs are unconditionally refuted across ALL `0 < alpha < 1 / 2` up to `2 * beta < 2 / 3` AND right AT `(1 / 3, 1 / 3)`, and arbitrary-rank unbalanced and reduced-step GAPs are refuted at `(1 / 3, 1 / 3)`. The sole remaining open rank-2 case at `(1 / 3, 1 / 3)` is `100% - o(1)` heavy-line / parabolic configurations (`balanced_parabolic_barrier_cover`), which reduces to the open 1D prime-only arithmetic-progression covering problem at Chebyshev density.
