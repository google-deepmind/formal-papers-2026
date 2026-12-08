# Pure-Kernel Machine-Checked Unconditional Worst-Case Zero-Weak-Key DFR Proofs for `pi-HQC-128`, `pi-HQC-192`, and `pi-HQC-256`

This package contains a complete, self-contained **11-module Lean 4 (`v4.36.0`)** formalization (**4,100 lines**, every file `<= 926` lines and max column `<= 100`) proved strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) with `warningAsError = true`, zero `sorry`, zero `admit`, zero `native_decide`, zero `set_option` overrides, zero floating-point arithmetic, and zero `PaperLib` megatheorems.

- **Upstream Standalone Repository (`v1.0.0`):** <https://github.com/jonashertner/pi-hqc>
- **Project Hub:** <https://brave.new>
- **Companion Formalization (`other/hqc-dfr-lean`, Paper F):** Zenodo DOI `10.5281/zenodo.24956847`

## Overview & Relationship to `other/hqc-dfr-lean`

Whereas our companion formalization `other/hqc-dfr-lean` proved average-case DFR bounds on the `S_n`-correlated model for unmodified NIST Round-4 HQC and isolated the remaining raw-cyclic Cyclic-to-Symmetric Replacement hypothesis (`SatisfiesCSR`), `pi-HQC` applies a public per-ciphertext uniform permutation `pi ~ Unif(S_n)` to the masked ciphertext component. This formalization proves **unconditional, distribution-free, worst-case zero-weak-key DFR bounds** with **zero cryptographic or probabilistic model assumptions** on `(x, y, r_1, r_2, e)`: every headline certificate holds universally for **every** weight-bounded secret key, noise triple, transmitted outer codeword, intra-block coordinate layout, and deterministic ML tie-breaker.

## Certified NIST Category 1 / 3 / 5 Parameter Sets

All three bundled certificates (`piHqc128_certified`, `piHqc192_certified`, `piHqc256_certified`) simultaneously certify five conjuncts inside Lean's pure kernel:
1. `Nat.Prime n` (recursive Pratt/Lucas certificate tree),
2. `orderOf (2 : ZMod n) = n - 1` (primitive root `2`),
3. `Irreducible (Polynomial.cyclotomic n (ZMod 2))` (`Phi_n(X)` irreducible over `F_2`),
4. Worst-case tie failure `outerDecodeFail < 1 / 2^lambda` universally over all intra-block layouts `eB` and all weight-bounded `(x, y, r_1, r_2, e)`,
5. Actual ML decoding failure `outerMLDecodeFail < 1 / 2^lambda` universally over all `eB`, `(x, y, r_1, r_2, e)`, transmitted outer codewords `cw`, and deterministic ML tie-breakers `tieRank`.

| Parameter Set | Ring Modulus `n` | Weights `(w, w_r, w_e)` | `W_det` | Code `RS[n_1, k] o RM(1,7)^5` | Certified DFR Bound | Bundled Theorem |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`pi-HQC-128`** | `26947` | `(67, 67, 134)` | `9112` | `RS[28, 16] o RM(1, 7)^5` | `< 2^-129` (`< 2^-128`) | `Papers.pi_hqc_lean.piHqc128_certified` |
| **`pi-HQC-192`** | `59083` | `(101, 101, 202)` | `20604` | `RS[48, 24] o RM(1, 7)^5` | `< 2^-192` | `Papers.pi_hqc_lean.piHqc192_certified` |
| **`pi-HQC-256`** | `98869` | `(132, 132, 264)` | `35112` | `RS[70, 32] o RM(1, 7)^5` | `< 2^-256` | `Papers.pi_hqc_lean.piHqc256_certified` |

## Module Map (11 Modules, 4,100 Lines)

| Module (`Papers/pi_hqc_lean/`) | Lines | Role & Headline Theorems |
| :--- | :---: | :--- |
| `TriangleWeight.lean` | 212 | Pillar 1: raw-cyclic ring error cancellation (`piHqc_decaps_error_cancel`) and deterministic triangle weight bound (`piHqc_error_weight_le`) |
| `UniformPermLaw.lean` | 461 | Pillar 2: exact `S_n` orbit-stabilizer fiber bijection (`permFiberEquiv`, `permProb_pushforward_eq_weightSliceProb`) |
| `LymChebyshevNA.lean` | 660 | Pillar 3: Local-LYM weight-slice monotonicity (`monotone_weight_slice_prob_mono_W`) and 1D Chebyshev multi-block NUOD (`nuod_two_disjoint_monotone`, `nuod_finset_disjoint_monotone`) |
| `LinearCodeMonotone.lean` | 926 | Pillar 4: binary linear code ML monotonicity (`linearCodeMLFail_isMonotone`), odd-`m` Parseval all-ones elimination (`all_ones_elim_odd_m`), exact 1-block hypergeometric union bound (`weightSliceProb_rmBlockFail_le`) |
| `MasterTheorem.lean` | 397 | End-to-end generic and `RM(1, 7)^m` unconditional master theorems (`piHqc_unconditional_generic_dfr`, `piHqc_unconditional_worstCase_dfr`, `piHqc_unconditional_mlDecoder_dfr`) |
| `PrattPrimality.lean` | 473 | Structural `powModAux`, Pratt/Lucas primality + primitive-root-2 certificates (`prime_and_orderOf_two_*`), and `GF(2)` cyclotomic irreducibility (`cyclotomic_irreducible_zmod2_of_orderOf_two`, `cyclotomic_*_irreducible_zmod2`) |
| `HypergeomCert.lean` | 485 | Balanced binary-splitting falling factorials (`rangeProdAux`), exact ratio recurrence, geometric tail bound (`hypergeomTailProb_le_geometric`), and pure-kernel dyadic certifier |
| `Cert128.lean` | 175 | Level 1 bundled certificate (`piHqc128_certified`, `< 2^-129` and `< 2^-128`) |
| `Cert192.lean` | 143 | Level 3 bundled certificate (`piHqc192_certified`, `< 2^-192`) |
| `Cert256.lean` | 150 | Level 5 bundled certificate (`piHqc256_certified`, `< 2^-256`) |
| `PiHqc.lean` | 18 | Top-level barrel re-exporting all 10 proof modules |

## Honest Scope Boundaries

- Outer shortened `RS[n_1, k_rs]` algebraic decoding (Berlekamp-Massey/Chien/Forney) over `GF(256)` is not formalized here; our Lean theorems certify the exact probability over `pi ~ Unif(S_n)` that at least `delta + 1` inner `RM(1, 7)^5` blocks fail ML decoding.
- IND-CPA and `u`-bound `SFO^notperp_m` QROM reductions are human game-hopping proofs in the companion paper (<https://github.com/jonashertner/pi-hqc>), not mechanized in Lean.

## Building & Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```
