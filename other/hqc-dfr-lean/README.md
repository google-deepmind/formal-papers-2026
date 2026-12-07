# Pure-Kernel Machine-Checked Decryption Failure Rate Bounds for NIST Round-4 HQC (`HQC-128`, `HQC-192`, `HQC-256`)

This package contains a complete, 22-module Lean 4 (`v4.36.0`) formalization (`19,093` lines across 22 modules, every file `<= 1,445` lines and max column `<= 100`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with `warningAsError = true`, zero `sorry`, zero `admit`, zero `native_decide`, zero `set_option`, zero floating-point arithmetic, and zero `PaperLib` megatheorems.

## Honest Scope Boundary (Three Explicitly Separated Layers)

This formalization strictly separates what is proved **unconditionally on the raw cyclic ring**, what is proved **unconditionally on the exact `S_n`-correlated walk model**, and the **single explicit hypothesis (`SatisfiesCSR`)** required to bridge them. It makes **no claim** of an unconditional raw-cyclic-ring DFR proof without `SatisfiesCSR`.

### Layer 1: 100% Unconditional Theorems on the Exact Raw Cyclic Ring `F_2[X]/(X^n - 1)`

Every theorem in Layer 1 holds for the exact unmodified NIST Round-4 HQC error distribution `e' = x * r_2 + y * r_1 + e` in `F_2[X]/(X^n - 1)` with zero model simplifications:

- **Parameter & Primality Validity (`Params.lean`):** `hqc128_valid`, `hqc192_valid`, `hqc256_valid` (including Lucas primality certificates for `n in {17669, 35851, 57637}`, primitive root `2`, `delta = (n_1 - k) / 2`, `delta + 1 <= k`, and odd `m in {3, 5}`).
- **Theorem 3.1 (`CodeGeometry.lean`, `all_ones_elim_odd_m`):** Odd-`m` Parseval all-ones codeword elimination: for `RM(1, 7)^m` with odd `m`, `wt(z) >= 64 m` implies strictly `wt(z|_c) > 32 m` for some weight-`64 m` codeword `c`.
- **Theorem 3.2 (`CodeGeometry.lean`, `dfr_le_worst_case`, `dfr_le_mds_unif_tie`):** Unconditional worst-case and MDS uniform-message tie-breaking reduction for arbitrarily correlated errors and any deterministic ML tie-breaker whenever `delta + 1 <= k`, yielding an exact factor of `1 / 2` per tied block across every `(delta + 1)`-subset.
- **Theorem 3.3 (`RingBasic.lean`, `RingMoments.lean`):** Exact rational marginal `Pr[e'_i = 1]` (`exact_marginal_hqc`), `AGL(1, F_n)` 2-transitivity (`agl_overlap_invariance`), exact cycle-run counting bijection (`cycle_run_card`), exact rational pairwise covariance (`exact_pairwise_cov`), and strict negative pairwise covariance `Cov(e'_i, e'_j) < 0` for all `i != j` on all three NIST parameter sets (`cov_neg_hqc128`, `cov_neg_hqc192`, `cov_neg_hqc256`).
- **Theorem 3.4 (`RingBasic.lean`, `rn_without_to_iid`):** Exact Radon-Nikodym comparison from without-replacement `(r_1, r_2)` to i.i.d. uniform cyclic shifts, with certified overhead bounds `rn_hqc128_lt` (`< 137 / 100`, `+0.454` bits), `rn_hqc192_lt` (`< 144 / 100`, `+0.519` bits), and `rn_hqc256_lt` (`< 147 / 100`, `+0.552` bits).

### Layer 2: 100% Unconditional Pure-Kernel Certified Bounds on the Exact `S_n`-Correlated Model

Every theorem in Layer 2 holds unconditionally for the exact `S_n`-symmetric correlated-weight walk `Z_{S_n} = U_1 xor ... xor U_{2 omega_r} xor E` (`U_i ~ Unif(S_w)`, `E ~ Unif(S_{omega_e})` independent) with **zero coordinate-independence heuristic, zero Gaussian approximation, and zero floating point**:

- **Theorems 4.2 & 4.3 (`SnWalk.lean`, `HoeffdingEhrenfest.lean`):** Finite-Jensen without-replacement domination (`hypExp_convex_le_binomExp`) and the Hoeffding-Ehrenfest supermartingale step bound (`he_step_mgf_le`, `certifyHeTailChunks_sound`) certified via outward-rounded dyadic interval arithmetic (`Interval.lean`, `DyadLog.lean`).
- **Theorems 4.4 & 4.5 (`BlockSlicing.lean`, `RobbinsTilt.lean`, `DyadCert.lean`, `BucketCert.lean`):** Saddlepoint-tilted `p_max` factorization (`psiBlockExp_le_saddlepoint_pmax`), Robbins' Stirling ratio bound (`robbins_binom_ratio_le`), low-depth chunked weighted-Horner block polynomial evaluation (`homogEvalChunks`), and dyadic Abel summation (`abelEvalDyad_sound`).

| Parameter Set | `S_n` Worst-Case Tie | `S_n` MDS Uniform-Msg | `+RN` Worst-Case Tie | `+RN` MDS Uniform-Msg | Target |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **HQC-128** (`n = 17669`) | `< 2^(-134)` (`hqc128_dfr_worst_lt_tight`) | `< 2^(-140)` (`hqc128_dfr_mds_lt_tight`) | `< 2^(-133)` (`hqc128_sn_dfr_worst_rn_lt_tight`) | `< 2^(-140)` (`hqc128_sn_dfr_mds_rn_lt_tight`) | `< 2^(-128)` |
| **HQC-192** (`n = 35851`) | `< 2^(-194)` (`hqc192_dfr_worst_lt_tight`) | `< 2^(-200)` (`hqc192_dfr_mds_lt_tight`) | `< 2^(-193)` (`hqc192_sn_dfr_worst_rn_lt_tight`) | `< 2^(-199)` (`hqc192_sn_dfr_mds_rn_lt_tight`) | `< 2^(-192)` |
| **HQC-256** (`n = 57637`) | `< 2^(-261)` (`hqc256_dfr_worst_lt_tight`) | `< 2^(-271)` (`hqc256_dfr_mds_lt_tight`) | `< 2^(-260)` (`hqc256_sn_dfr_worst_rn_lt_tight`) | `< 2^(-270)` (`hqc256_sn_dfr_mds_rn_lt_tight`) | `< 2^(-256)` |

### Layer 3: Isolated `CSR` Bridge & Machine-Checked Adversarial Counterexamples

In `AdversarialAndBridge.lean`, the single remaining mathematical assumption separating Layer 2 from an unconditional raw-cyclic-ring DFR theorem is isolated explicitly as `SatisfiesCSR` (Cyclic-to-Symmetric Replacement: passing from i.i.d. uniform cyclic shifts of secret keys `(x, y)` to independent `S_n`-uniform weight-`w` vectors changes the failure expectation by at most a factor `C_CSR`, witnessed non-degenerately by `satisfiesCSR_witness` with `C_CSR = 1` at `(n = 2, w = 1, wr = 1, we = 1)`).

- **Conditional Raw-Cyclic-Ring Bridge Theorems** (bound to NIST Round-4 HQC's explicit computable stride-128 block layout `rmBlockEquiv` / `hqcBlkCoord_stride128`):
  * **HQC-128:** `hqc128_cyclic_dfr_worst_of_csr` (`C_CSR <= 48`), `hqc128_cyclic_dfr_mds_of_csr` (`C_CSR <= 4300 > 2^12`) -> exact raw cyclic ring DFR `< 2^(-128)`.
  * **HQC-192:** `hqc192_cyclic_dfr_worst_of_csr` (`C_CSR <= 3`), `hqc192_cyclic_dfr_mds_of_csr` (`C_CSR <= 220 > 2^7.7`) -> exact raw cyclic ring DFR `< 2^(-192)`.
  * **HQC-256:** `hqc256_cyclic_dfr_worst_of_csr` (`C_CSR <= 26`), `hqc256_cyclic_dfr_mds_of_csr` (`C_CSR <= 25000 > 2^14.6`) -> exact raw cyclic ring DFR `< 2^(-256)`.
- **Machine-Checked Obstruction Counterexamples:**
  * `counterexample_c3_strong_rayleigh_n2`: At `n = 2`, `Cov((U + E)_0, (U + E)_1) = +1 / 4 > 0`, refuting universal Strong Rayleigh / Negative Association under mod-2 XOR.
  * `counterexample_c2_pos_cov_n11_eq` & `counterexample_c2_pos_cov_n11`: At `n = 11, w = 2, wr = 3, we = 2`, exact raw cyclic ring `Cov(e'_i, e'_j) = 2020919 / 49825153125 > 0` for all `i != j`, refuting universal negative pairwise correlation.
  * `counterexample_c4_global_good_key_hqc128_tight` & `counterexample_c4_global_good_key_hqc128`: At HQC-128 (`n = 17669, w = 66`), `Pr[lambda_128(x) >= 20] > 2^(-112) > 2^(-128)`, refuting global good-key conditioning exclusions of high-overlap keys below `2^(-128)`.

## Source & Attribution

- **Formalization & Proof Framework**: Jonas Hertner, *Pure-Kernel Machine-Checked Decryption Failure Rate Bounds for NIST Round-4 HQC* (https://github.com/jonashertner/hqc-dfr-lean), Apache-2.0.
- **Background Cryptographic References**:
  * Official NIST Round-4 HQC specification and NIST IR 8545 (2025).
  * Annechini, Barenghi, and Pelosi, *IACR ePrint 2026/795*.
  * Damien Stehle, *IACR ePrint 2026/3104*.
- **Copyright**: Copyright (c) 2026 Jonas Hertner.
- **License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0).

## Module Architecture and Declaration Map (`Papers.hqc_dfr_lean`)

| Module | Lines | Key Public Declarations |
| :--- | ---: | :--- |
| `Interval.lean` | 622 | Outward-rounded dyadic interval arithmetic (`DInt`), `dAdd`, `dSub`, `dMul`, `dDiv` |
| `DyadLog.lean` | 842 | Pure-kernel dyadic `exp` and `log` with cached `dLn2` and `O(log log m)` bitshift `fastLog2` |
| `Params.lean` | 573 | `hqc128_valid`, `hqc192_valid`, `hqc256_valid`, Lucas primality, binary-tree `fastChoose` and `fastChooseChunks` |
| `CodeGeometry.lean` | 1,148 | `rmBlockEquiv`, `all_ones_elim_odd_m`, `dfr_le_worst_case`, `dfr_le_mds_unif_tie` (Layer 1 Theorems 3.1 & 3.2) |
| `SnWalk.lean` | 473 | `weightSphere`, `unifSphereExp`, `snWalkExp`, `snWalkWeightProb`, `snWalkTailProb`, `S_n`-invariance |
| `HoeffdingEhrenfest.lean` | 1,211 | `hypExp_convex_le_binomExp`, `he_step_mgf_le`, `certifyHeTailChunks_sound` (Layer 2 Theorems 4.2 & 4.3) |
| `BlockSlicing.lean` | 812 | `hqcBlkSlice`, `hqcBlkCoord_stride128`, `psiBlockExp`, `psiBlockExp_le_saddlepoint_pmax` |
| `RobbinsTilt.lean` | 722 | `robbins_binom_ratio_le`, `psiBound`, `psiBlockExp_le_psiBound` (Layer 2 Theorems 4.4 & 4.5) |
| `DyadCert.lean` | 868 | Bitshift `DyadQ` arithmetic, binary-tree `hypTailBin`, `buildFBlkCoeffChunks`, `homogEvalChunks` |
| `BucketCert.lean` | 899 | `certifyPsiBatchFast_sound`, `abelEvalDyad_sound`, `sn_dfr_worst_le_of_buckets`, `sn_dfr_mds_le_of_buckets` |
| `Cert128He.lean` | 1,445 | Pure-kernel 23-bucket Hoeffding-Ehrenfest tail certificates for `HQC-128` |
| `CertData128.lean` | 405 | `hqc128_dfr_lt_two_pow_neg128`, `hqc128_dfr_worst_lt_tight`, `hqc128_dfr_mds_lt_tight` |
| `Cert192HeA.lean` | 1,162 | Pure-kernel Hoeffding-Ehrenfest tail certificates for `HQC-192` (buckets 0 to 12) |
| `Cert192HeB.lean` | 1,072 | Pure-kernel Hoeffding-Ehrenfest tail certificates for `HQC-192` (buckets 13 to 24) |
| `CertData192.lean` | 472 | `hqc192_dfr_lt_two_pow_neg192`, `hqc192_dfr_worst_lt_tight`, `hqc192_dfr_mds_lt_tight` |
| `Cert256HeA.lean` | 1,396 | Pure-kernel Hoeffding-Ehrenfest tail certificates for `HQC-256` (buckets 0 to 12) |
| `Cert256HeB.lean` | 1,392 | Pure-kernel Hoeffding-Ehrenfest tail certificates for `HQC-256` (buckets 13 to 25) |
| `CertData256.lean` | 504 | `hqc256_dfr_lt_two_pow_neg256`, `hqc256_dfr_worst_lt_tight`, `hqc256_dfr_mds_lt_tight` |
| `RingBasic.lean` | 1,089 | Raw cyclic ring `PolyRing`, binary-tree `fastKrawtchoukBin`, `exact_marginal_hqc`, `rn_without_to_iid`, `rn_hqc*_lt` |
| `RingMoments.lean` | 1,227 | `agl_overlap_invariance`, `cycle_run_card`, `exact_pairwise_cov`, `cov_neg_hqc128`, `cov_neg_hqc192`, `cov_neg_hqc256` |
| `AdversarialAndBridge.lean` | 596 | `+RN` combined bounds, `SatisfiesCSR`, `satisfiesCSR_witness`, `hqc*_cyclic_dfr_*_of_csr`, counterexamples C2, C3, C4 |
| `Main.lean` | 163 | Top-level entry point re-exporting all Layer 1, Layer 2, and Layer 3 headline theorems |

## Formalization Notes

- **Zero `set_option` pure-kernel arithmetic:** Every kernel `decide` certificate in all 22 modules executes within Lean's default recursion depth (`512`), default exponentiation threshold (`256`), and default heartbeat budget (`200000`) via binary-tree divide-and-conquer binomials and Krawtchouk sums (`fastRangeProdAux`, `fastKrawtchoukBin`, `hypTailBin`), `O(log log m)` bitshift `fastLog2`, independent 32-element Pascal row chunks (`fastChooseChunks`), chunked Horner evaluation (`homogEvalChunks`), and zero-based chunked Hoeffding-Ehrenfest loops (`heLoopChunks0`).
- **Standard axioms only:** Every theorem in all 22 modules depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (verified by `Axioms.lean` and `KernelCheck.lean --forbid-new-axioms`).

## Building & Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```
