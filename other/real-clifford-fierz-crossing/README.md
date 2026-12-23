# Split Real Clifford-Fierz Crossing Identities, Krawtchouk Dualities, and Z_q Clock-Shift Obstructions

Standalone Lean 4 (`v4.36.0`) formalization built purely over Lean `Init` (zero Mathlib imports, zero `sorry`, zero custom axioms, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)).

## Source & Attribution

- **Title**: *Split Real Clifford-Fierz Crossing Identities, Krawtchouk Dualities, and Z_q Clock-Shift Obstructions*
- **Author(s)**: Haris Mekic
- **Copyright**: Copyright (c) 2026 Haris Mekic
- **License**: Apache-2.0 (`LICENSE`, https://www.apache.org/licenses/LICENSE-2.0)
- **Source Category**: `other` (`author_endorsement: participated`, 2026)

## Overview

This formalization verifies the exact algebraic, combinatorial, and modular structure of split real Clifford algebras `Cl_{m+1,m}(R)` (`dim = 2^(2m+1)`) and their Fierz triangular crossing matrices, together with universal Krawtchouk orthogonal involution laws, Frobenius-Schur blade-square signature sums, asymmetric `(2, 2m - 1)` factorization dominance, and `Z_q` Weyl-Heisenberg row-cut commutator obstructions.

## Module Structure

All five modules live under `Papers/real_clifford_fierz_crossing/` (`5,249` lines total, `166` public theorems, `85` public definitions):

1. `CliffordGenerators.lean` (`1,243` lines, `54` public theorems):
   Exact Pauli-Kronecker tensor construction of the `2m + 1` real generators of `Cl_{m+1,m}(R)` on `M_{2^m}(R)`, signed multiplication and graded anticommutation, full basis-blade specification (`bladeSpec`), and trace orthogonality.
2. `CliffordFierzIdentity.lean` (`777` lines, `38` public theorems):
   Exact triangular Fierz crossing identities (`sum_alpha_eq_one`), Krawtchouk character evaluations, signed piece coefficients `cliffordAlpha` and `cliffordBeta`, and exact matrix rank decomposition across grades `0 <= s <= m`.
3. `CliffordEntropyRate.lean` (`939` lines, `28` public theorems):
   Exact row/column partial binomial ranks (`cliffordRowRank`, `cliffordColRank`), piece rank-product bounds, exact `N = 2` minor obstruction, and asymptotic entropy-rate bounds for symmetric real Clifford crossing splittings.
4. `CliffordDiscoveryExtensions.lean` (`1,334` lines, `41` public theorems):
   Four universal closed-form families proved for all natural-number parameters:
   - Exact signed alpha-beta duality (`cliffordBeta_eq_signPow_mul_cliffordAlpha`) and universal beta reconstruction `sum_{s=0}^{m-L} beta(m, s, L) = (-1)^{C(m - L + 1, 2)}` (`sum_beta_eq_signPow`, plus counterexample `sum_beta_ne_one_at_m1_L0` refuting the naive `+1` sum).
   - Split real Clifford `Cl_{m+1,m}(R)` blade-square signature law `cliffordGradeSqSum m k = choose m (k / 2)` (`cliffordGradeSqSum_eq_choose`), full-algebra signature sum `2^(m + 1)` (`clifford_full_algebra_signature_sum`), and half-grade Frobenius-Schur symmetric excess `2^m` (`clifford_half_grade_frobenius_schur_excess`).
   - Exact 1-step and 2-step Pascal partial-sum identities and universal finite-`m` strict dominance of the asymmetric `(2, 2m - 1)` factorization over the symmetric splitting for every `m >= 2`: `4 * maxSymRankProd (m - 1) < maxSymRankProd m` (`four_mul_maxSymRankProd_lt`).
   - Universal integer Krawtchouk reflection (`krawtchoukInt_refl`), weighted reciprocity (`krawtchoukInt_reciprocity`), weighted orthogonality (`krawtchoukWeightedSum_eq`), and exact orthogonal involution `sum_{K=0}^n K_n(L, K) * K_n(K, J) = 2^n * delta_{L, J}` (`krawtchoukInt_involution`).
5. `CliffordZqWeylHeisenberg.lean` (`956` lines, `5` public theorems):
   Universal `Z_q` Weyl-Heisenberg row-cut commutator counting for all moduli `q >= 2`:
   - Complete abelianization obstruction `zqNoncommPairs q = 0 <-> q = 2` (`zqNoncommPairs_eq_zero_iff`).
   - Universal even-modulus `16`-lift identity `zqNoncommPairs (2 * m) = 16 * zmNonzeroDetPairs m` (`zqNoncommPairs_even_lift`).
   - Exact `GL_2(F_p)` counting law `zqNoncommPairs p = p * (p - 1) * (p * p - 1)` for every odd prime `p` (`zqNoncommPairs_odd_prime_eq`), proved from a self-contained `Init`-only Euclidean Bezout construction (`nat_bezout`).
   - Universal composite prime-square obstruction `zqNoncommPairs (p * p) < p^2 * (p^2 - 1) * (p^4 - 1)` for every odd prime `p` (`zqNoncommPairs_prime_sq_lt_naive`), establishing that the prime formula strictly overcounts at every odd square `p^2`.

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
