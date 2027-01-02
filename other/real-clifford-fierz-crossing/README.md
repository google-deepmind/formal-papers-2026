# Split Real Clifford-Fierz Crossing Identities, Krawtchouk Dualities, and Z_q Clock-Shift Obstructions

Standalone Lean 4 (`v4.36.0`) formalization using Mathlib through PaperLib.
The proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Split Real Clifford-Fierz Crossing Identities, Krawtchouk Dualities, and Z_q Clock-Shift Obstructions*
- **Author(s)**: Haris Mekic
- **Copyright**: Copyright (c) 2026 Haris Mekic
- **License**: Apache-2.0 (`LICENSE`, https://www.apache.org/licenses/LICENSE-2.0)
- **Source Category**: `other` (`author_endorsement: participated`, 2026)

## Overview

The package constructs integer matrices satisfying the split-signature Clifford generator
relations, proves a coefficient reconstruction formula and a Krawtchouk involution, and
checks concrete Fierz tensor crossings. A separate argument derives the commutator of
complex clock-and-shift tensors and counts the ordered pairs that do not commute.

## Module Structure

All modules live under `Papers/real_clifford_fierz_crossing/`.

1. **`CliffordGenerators.lean`** constructs the `2m + 1` generators in dimension `2^m`.
   Distinct generators anticommute (`cliffordGen_anticomm`) and each satisfies
   `γₐᵀ γₐ = I` (`cliffordGen_orthog`) for `m ≥ 1`. The Pauli tensor inverses
   (`pauliTensor_inverse`) and completeness identity (`pauli_fierz_completeness_all_m`)
   hold for all `m`. The bijections from blades of grade `≤ m` to Pauli indices are
   checked for `m = 1, 2, 3` (`clifford_blades_biject_pauli_m123`).
2. **`CliffordFierzIdentity.lean`** proves the scalar identity `∑_{s=K}^m α(m,s,K) = 1`
   for every `K ≤ m` (`sum_alpha_eq_one`). The triangular Krawtchouk identity is verified
   for `m = 1, 2, 3, 4` (`fierz_krawtchouk_triangular_m1_to_m4`, `fierz_triangular_entry`).
   The four-index tensor crossing is checked for `m = 1, 2` (`cl3_m1_exact_4tensor_crossing`,
   `cl5_m2_exact_4tensor_equals_sp4`, `cl5_m2_crossing_entry`). At `m = 2`,
   `cl5_sp4_max_rc_36_beats_singlet_sq_and_quat` checks the binomial products
   `16, 36, 16` and the numerical comparisons `36 < 49` and `36 < 64`.
3. **`CliffordEntropyRate.lean`** defines the combinatorial rank bounds `cliffordRowRank`
   and `cliffordColRank` as partial binomial sums. For `s ≤ m` their product `P` satisfies
   `9 · 27^m · P ≤ 16 · 256^m` (`clifford_universal_entropy_product_bound`).
   For `m ≥ 1` the module also proves `P < 12^m` and
   `C(2m+1, ⌊m/2⌋)² · 27^m < 256^m` (`clifford_central_binom_strict_entropy_bound`).
   These are finite-`m` integer Chernoff and binomial bounds. `clifford_rank_product_scaled_lt`
   transfers numerical rate-base inequalities to the product with the prefactor retained.
   The `N = 2` column cut has an explicit `3 × 3` minor of determinant `-1` over any
   commutative ring (`n2Minor_det`). If that ring is nontrivial, this rules out a factorization
   through two coordinates for the minor and the full cut (`n2_minor_no_rank2_factorization`,
   `n2_subColCut_no_rank2_factorization`). If either `2 × 2` factor has determinant zero,
   every `3 × 3` minor of their Kronecker product vanishes (`n2_rank1_col_excludes_row_rank_3`).
4. **`CliffordDiscoveryExtensions.lean`** proves signed coefficient duality
   (`cliffordBeta_eq_neg_one_pow_mul_cliffordAlpha`), the beta sum (`sum_beta_eq_neg_one_pow`),
   and the signed grade count `C(m, ⌊k/2⌋)` (`cliffordGradeSqSum_eq_choose`).
   The full and low-grade signature sums are `2^(m+1)` and `2^m`, respectively.
   `four_mul_maxSymRankProd_lt` compares the maximal products of binomial bounds for
   `m ≥ 2`. Krawtchouk reflection, reciprocity and weighted orthogonality give
   `∑_{K=0}^n K_n(L,K) K_n(K,J) = 2^n δ_{L,J}` for `J ≤ n` (`krawtchoukInt_involution`).
5. **`CliffordClockShift.lean`** constructs `W(a,b)eⱼ = χ(bj)e_{j+a}` over `ℂ` for `q ≥ 1`, where
   `χ(1)` is a primitive `q`-th root (`clock_primitive_root`). The tensor
   `R(a,b) = W(a,b) ⊗ W(a,b)⁻¹` has commutator `χ(2(a′b − ab′)) I`
   (`rowCutW_commutator`). For `q ≥ 2` all such matrices commute exactly when `q = 2`
   (`row_cut_commutator_abelian_iff_q_eq_2`).
6. **`CliffordZqWeylHeisenberg.lean`** proves that the residue indicator detects matrix
   noncommutation (`zqNoncommInd_eq_one_iff_not_commute`) and sums it over ordered labels
   (`zqNoncommPairs_eq_matrix_count`). The even-modulus lift has factor `16`
   (`zqNoncommPairs_even_lift`). For every odd prime `p`, the count is
   `p(p−1)(p²−1)` (`zqNoncommPairs_odd_prime_eq`). Substitution of `p²` into that formula
   strictly overcounts (`zqNoncommPairs_prime_sq_lt_naive`).

## Formalization Notes

The scalar reconstruction theorem does not assert a tensor crossing for arbitrary `m`.
The binomial sums are not identified with general matrix ranks. The rate-base comparisons
are integer inequalities, not proofs of real entropy limits or of rates for other constructions.
The beta sum has a sign: at `m = 1, L = 0` it is `-1`, not `1` (`sum_beta_ne_one_at_m1_L0`).

## Verification

Build and check all gates from the package directory `other/real-clifford-fierz-crossing`:

```bash
lake build
lake exe PaperLib/runLinter --no-build Papers.real_clifford_fierz_crossing
lake exe PaperLib/module-system Papers.real_clifford_fierz_crossing
lake exe PaperLib/axioms --root Papers
```

## License

Apache 2.0 (see `LICENSE`).
