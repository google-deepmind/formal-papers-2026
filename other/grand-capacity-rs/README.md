# From Two Words to Many: Concrete Reed-Solomon Proximity Gaps Beyond the Johnson Bound

This package formalizes Sections 2 through 5 and all 56 benchmark cells of Table 2 from:

- **Paper:** *From Two Words to Many: Concrete Reed-Solomon Proximity Gaps Beyond the Johnson Bound* (`hexagon:2612.01155v2`, published December 15, 2026)
- **URL:** [https://hexagonmath.org/2612.01155v2](https://hexagonmath.org/2612.01155v2)
- **Author:** Jonas Hertner
- **Upstream commit (MIT License):** [`a0acb2f3e46aa06e79347c25d5b35244cf8072e9`](https://github.com/jonashertner/grand-capacity-rs/blob/a0acb2f3e46aa06e79347c25d5b35244cf8072e9/lean4/GrandCapacityRS.lean)

The package spans `16` Lean `v4.36.0` modules (`15,648` LOC, `1,343` audited declarations, max file `1,322` lines, max column `100`) under Lean's module system with selective per-declaration `@[expose]`. Every declaration builds cleanly under `warningAsError = true` and the standard `formal-papers-2026` linters, with zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `set_option`, zero `nolint`, and zero `PaperLib` megatheorems.

## Main Results

Every main theorem depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Theorem 2.1 (Lossless Pair-to-`m`-Row Reduction):**
   `Papers.grand_capacity_rs.mcaLift_pair_to_multiRow` (`LosslessMcaLift.lean`).
   Lifts uniform restriction-monotone scalar list (`L`) and affine-pair (`P`) bounds across `S ⊆ D` (`|S| >= T`) to `m`-interleaved list size `<= L` and `P / q` linear and affine correlated-agreement bounds whenever `P < q`, `L * P <= q`, and `L * (L + 1) / 2 < q`.

2. **Lemma 3.1 (Order-1 Jet Interpolation & Bilateral Cap `A_*`):**
   `Papers.grand_capacity_rs.exists_gu1_param_poly_star` (`NestedCapRank.lean`).
   Proves the exact local vanishing rank upper bound `C(mu, B_1)` (`gu1LocalRank`), global surplus `N > n * C`, and uniform bilateral triangular `z`-degree cap `A_* = gu1ParamAStar` over all `|S| <= n`.

3. **Lemmas 3.3 and 3.4 (Cauchy-Kowalewski Lift & Basepoint Avoidance):**
   `Papers.grand_capacity_rs.ckEvalPoly1_eval_eq` (`CauchyKowalewskiLiftR1.lean`),
   `Papers.grand_capacity_rs.ckEvalPoly0_eval_eq`, and
   `Papers.grand_capacity_rs.exists_good_basepoint_r1` (`CauchyKowalewski.lean`).
   Constructs the finite-point `U^(2j - 4)` Taylor lift under `CharGt F K`, proves the truncated-simplex degree bounds `(D_S, T_P, B_P)` and order-0 analogue, and proves single-basepoint separant avoidance over an infinite extension.

4. **Lemmas 4.1 and 4.3 (Sylvester Shave & Valuation-Ring Resultant):**
   `Papers.grand_capacity_rs.sylvester_shaveR1_sub` (`SylvesterShaveCore.lean`) and
   `Papers.grand_capacity_rs.lemma6_eps_multibranch` (`SylvesterShaveR1.lean`).
   Proves the weighted Sylvester degree shave `L_0 * B_P + B_1 * T_P - B_1 * B_P` and the valuation-ring epsilon-perturbed multi-branch resultant splitting finite and infinite roots without algebraic geometry.

5. **Theorem 4.5 and Remark 4.6 (Scalar List Bound & Error-Set Slicing):**
   `Papers.grand_capacity_rs.rsList_finset_card_le_verR` and
   `Papers.grand_capacity_rs.rsList_finset_card_le_verR_errset` (`ScalarListR1.lean`).
   Proves the order-1 scalar list decoding bound `verRL` and the Error-Set Slicing sharpening `verRLErrset`.

6. **Lemma 4.4 and Theorem 4.7 (Derivative-Drop Conservation & Pair Bound `P_*`):**
   `Papers.grand_capacity_rs.derivative_drop_tree_conservation` (`ZeroOodPolyHelpers.lean`) and
   `Papers.grand_capacity_rs.badAffineShifts_card_le_verR_star` (`ZeroOodPairCA.lean`).
   Proves derivative-drop conservation under `(2 * B_1 - 1) * L_0 < K < char(F_q)`, the order-0 base case, and the unified regular pair count `P_* = verRPStar` over all `T <= |S| <= n`.

7. **Theorem 4.8 (Master Multi-Row Proximity Theorem):**
   `Papers.grand_capacity_rs.grandCapacity_full_mRow_mca_verR` and
   `Papers.grand_capacity_rs.grandCapacityRS_versionR_master` (`LosslessMcaLift.lean`).
   Composes Theorems 2.1, 4.5, and 4.7 under the single field-size condition `L * P_* <= q` beyond the Johnson bound.

8. **Table 2 (56 Cryptographic Field Benchmarks):**
   `Papers.grand_capacity_rs.certify_verR_row` and 14 `KoalaBear^6` theorems (`ProductionBenchmarksCore.lean`), plus 42 theorems covering `Goldilocks^3`, `secp256k1`, and `P-384` (`ProductionBenchmarks.lean`).
   Includes `benchmark_koala6_n18_rate2_delta2940`, `benchmark_koala6_n18_rate2_e77459`, `benchmark_goldilocks3_n18_rate2_delta2940`, `benchmark_prime256_n18_rate2_delta2940`, and `benchmark_prime384_n18_rate2_delta2940`.

## Scope Boundaries

- **Global-promise combination experiment:** The formalized theorems quantify over `m`-tuples `u` with `¬ HasCA D K T u` (no common `T`-agreement set anywhere on `D`) and bound the passing probability of uniform scalar linear or affine combinations. Exact-support mutual correlated agreement and position-dependent affine combiners are distinct guarantees outside this package.
- **Lean vs. companion script:** All universal theorems in Sections 2 through 5 and all `56` exact integer soundness inequalities (`|BadLin| * 2^b <= q^m` and `|BadAff| * 2^b <= q^k`) in Table 2 are kernel-checked here. Section 6 (`Propositions 6.1` to `6.3`), small illustrative examples, and the hundredth-of-a-bit decimal power conversions in Table 2 remain outside Lean and are checked by `verify_all.py` in the pinned upstream repository.
- **Naming adaptation from upstream:** To satisfy Mathlib's `defsWithUnderscore` linter with zero `nolint` attributes, `20` helper definitions containing underscores were normalized to camelCase (for example `verR_L -> verRL`, `verR_L_errset -> verRLErrset`, `verR_P_star -> verRPStar`, `r0_bound -> r0Bound`, `Poly3_r0 -> Poly3R0`). All main theorem names match Table 4 of `hexagon:2612.01155v2` verbatim.

## Module Architecture

`Papers/grand_capacity_rs/` contains `16` modules (`15,648` LOC total):

| File | LOC | Role |
|---|---:|---|
| `NestedCapDefs.lean` | 1,023 | Core RS definitions (`CharGt`, `agreeSet`, `rsList`, `HasPairCA`, `HasCA`, `badAffineShifts`), polynomial tower `Poly1..Poly4`, degree gradings, and evaluation maps |
| `NestedCapLocal.lean` | 1,009 | Exact `GU_1` monomial counts (`gu1Dim`, `gu1L0`, `gu1LocalRank`), shifted triangular basis reduction, and local vanishing rank upper bound |
| `NestedCapRank.lean` | 1,101 | Lemma 3.1: scalar and parametric `GU_1` interpolation under `N > n * C` and bilateral triangular `z`-cap `A_*` (`exists_gu1_param_poly_star`) |
| `CauchyKowalewskiBase.lean` | 597 | Truncated-simplex degree parameters `(D_S, T_P, B_P, D_Pz)`, coordinate shift homomorphisms, `LinDegBound`, and `X^k` congruences |
| `CauchyKowalewskiLiftR1.lean` | 1,206 | Lemma 3.3 (`r = 1`): finite-point `U^(2j - 4)` Cauchy-Kowalewski lift (`ckEvalPoly1_eval_eq`) and truncated-simplex degree bounds |
| `CauchyKowalewski.lean` | 823 | Lemmas 3.3 (`r = 0`) and 3.4: order-0 Cauchy-Kowalewski lift (`ckEvalPoly0_eval_eq`) and single-basepoint avoidance (`exists_good_basepoint_r1`) |
| `SylvesterShaveCore.lean` | 973 | Lemma 4.1: abstract weighted Sylvester determinant degree bound, concrete shave `sylvester_shaveR1_sub`, `epsResultant`, and resultant non-vanishing |
| `SylvesterShaveR1.lean` | 900 | Lemma 4.3: valuation-ring epsilon-perturbed multi-branch resultant splitting finite and infinite roots (`lemma6_eps_multibranch`) |
| `ScalarListR1.lean` | 1,322 | Theorem 4.5 and Remark 4.6: order-1 scalar list bound `verRL` (`rsList_finset_card_le_verR`) and Error-Set Slicing sharpening `verRLErrset` (`rsList_finset_card_le_verR_errset`) |
| `ZeroOodPolyHelpers.lean` | 813 | Unified pair-CA counts (`r0Bound`, `verRPStar`) and Lemma 4.4 derivative-drop conservation (`derivative_drop_tree_conservation`) |
| `ZeroOodOrder0.lean` | 743 | Case-A Lagrange bound, extension invariance of `¬ HasPairCA`, and elementary order-0 pair-CA base case |
| `ZeroOodPairCA.lean` | 1,142 | Theorem 4.7: unified regular order-1 affine-line pair bound `verRPStar` (`badAffineShifts_card_le_verR_star`) over all `T <= |S| <= n` |
| `LosslessMcaSubspace.lean` | 690 | Finite-field projective line and hyperplane counting (`projCount`, `projLines`, `projHyperplanes`) and subspace correlated agreement (`HasSubspaceCA`) |
| `LosslessMcaLift.lean` | 1,240 | Theorems 2.1 and 4.8: characteristic-free `P / q` lossless multi-row lift (`mcaLift_pair_to_multiRow`) and master theorem (`grandCapacity_full_mRow_mca_verR`, `grandCapacityRS_versionR_master`) |
| `ProductionBenchmarksCore.lean` | 973 | `B_1 = 3` structural unrolling, certification engine `certify_verR_row`, 14 row certificates, and all 14 `KoalaBear^6` benchmark theorems |
| `ProductionBenchmarks.lean` | 1,093 | Remaining 42 kernel-checked Table 2 benchmark theorems across `Goldilocks^3` (14), `secp256k1` (14), and `P-384` (14) |

## Verification

Requires Lean `v4.36.0` (pinned in `lean-toolchain`):

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

Verify exact theorem types and axioms directly in the Lean 4.36.0 kernel:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean --stdin <<'EOF'
import Papers.grand_capacity_rs.ProductionBenchmarks

#check @Papers.grand_capacity_rs.exists_gu1_param_poly_star
#check @Papers.grand_capacity_rs.ckEvalPoly1_eval_eq
#check @Papers.grand_capacity_rs.ckEvalPoly0_eval_eq
#check @Papers.grand_capacity_rs.exists_good_basepoint_r1
#check @Papers.grand_capacity_rs.sylvester_shaveR1_sub
#check @Papers.grand_capacity_rs.lemma6_eps_multibranch
#check @Papers.grand_capacity_rs.rsList_finset_card_le_verR
#check @Papers.grand_capacity_rs.rsList_finset_card_le_verR_errset
#check @Papers.grand_capacity_rs.derivative_drop_tree_conservation
#check @Papers.grand_capacity_rs.badAffineShifts_card_le_verR_star
#check @Papers.grand_capacity_rs.mcaLift_pair_to_multiRow
#check @Papers.grand_capacity_rs.grandCapacity_full_mRow_mca_verR
#check @Papers.grand_capacity_rs.grandCapacityRS_versionR_master
#check @Papers.grand_capacity_rs.certify_verR_row
#check @Papers.grand_capacity_rs.benchmark_koala6_n18_rate2_delta2940
#check @Papers.grand_capacity_rs.benchmark_koala6_n18_rate2_e77459
#check @Papers.grand_capacity_rs.benchmark_goldilocks3_n18_rate2_delta2940
#check @Papers.grand_capacity_rs.benchmark_prime256_n18_rate2_delta2940
#check @Papers.grand_capacity_rs.benchmark_prime384_n18_rate2_delta2940

#print axioms Papers.grand_capacity_rs.exists_gu1_param_poly_star
#print axioms Papers.grand_capacity_rs.ckEvalPoly1_eval_eq
#print axioms Papers.grand_capacity_rs.ckEvalPoly0_eval_eq
#print axioms Papers.grand_capacity_rs.exists_good_basepoint_r1
#print axioms Papers.grand_capacity_rs.sylvester_shaveR1_sub
#print axioms Papers.grand_capacity_rs.lemma6_eps_multibranch
#print axioms Papers.grand_capacity_rs.rsList_finset_card_le_verR
#print axioms Papers.grand_capacity_rs.rsList_finset_card_le_verR_errset
#print axioms Papers.grand_capacity_rs.derivative_drop_tree_conservation
#print axioms Papers.grand_capacity_rs.badAffineShifts_card_le_verR_star
#print axioms Papers.grand_capacity_rs.mcaLift_pair_to_multiRow
#print axioms Papers.grand_capacity_rs.grandCapacity_full_mRow_mca_verR
#print axioms Papers.grand_capacity_rs.grandCapacityRS_versionR_master
#print axioms Papers.grand_capacity_rs.certify_verR_row
#print axioms Papers.grand_capacity_rs.benchmark_koala6_n18_rate2_delta2940
#print axioms Papers.grand_capacity_rs.benchmark_koala6_n18_rate2_e77459
#print axioms Papers.grand_capacity_rs.benchmark_goldilocks3_n18_rate2_delta2940
#print axioms Papers.grand_capacity_rs.benchmark_prime256_n18_rate2_delta2940
#print axioms Papers.grand_capacity_rs.benchmark_prime384_n18_rate2_delta2940
EOF
```

Expected `#print axioms` output for every main theorem:
`[propext, Classical.choice, Quot.sound]`.

## Citation

```bibtex
@misc{hertner2026twowordstomany,
  author       = {Jonas Hertner},
  title        = {From Two Words to Many: Concrete {Reed-Solomon} Proximity Gaps Beyond the {Johnson} Bound},
  year         = {2026},
  month        = dec,
  howpublished = {Hexagon preprint \texttt{hexagon:2612.01155v2}},
  url          = {https://hexagonmath.org/2612.01155v2}
}
```
