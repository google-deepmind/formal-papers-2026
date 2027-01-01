# Goldilocks Prime Field, Poseidon2 (`t = 4, 8, 12`), and FRI Folding Soundness (`zk-goldilocks-poseidon2-fri`)

Lean 4 (`v4.36.0`) formalization of the 64-bit Goldilocks prime field $\mathbb{F}_{P_{\mathrm{GL}}}$ ($P_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$) and quadratic extension $\mathbb{F}_{p^2}$, Poseidon2 cryptographic permutations for widths $t \in \{4, 8, 12\}$ ($d = 7, R_F = 8, R_P = 22$) with kernel-checked Rabin irreducibility certificates, 256-bit compression and width-12 sponge hashing, and ZK-STARK FRI 2-to-1 polynomial folding and Merkle authentication soundness, proved purely over Lean `Init` strictly within `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorry`, zero Mathlib dependencies).

## Source & Attribution

- **Title**: *Goldilocks Prime Field, Poseidon2 Width-4 Permutation, and FRI Folding Soundness*
- **Author**: Haris Mekic
- **Copyright**: Copyright (c) 2026 Haris Mekic
- **License**: Apache-2.0 (`LICENSE`, https://www.apache.org/licenses/LICENSE-2.0)
- **Source Category**: `other` (`author_endorsement: participated`, 2026)

## Modules & Formalized Results

All public definitions and theorems live in `namespace Papers.zk_goldilocks_poseidon2_fri`:

| Module | Topic | Key Declarations |
| :--- | :--- | :--- |
| [`GoldilocksField.lean`](Papers/zk_goldilocks_poseidon2_fri/GoldilocksField.lean) | 64-bit Goldilocks field $\mathbb{F}_{P_{\mathrm{GL}}}$ & $\mathbb{F}_{p^2}$ | `pGl`, `GlElem`, `Fp2`, `reduce128`, `reduce128OfNat_exact`, `twoAdicRoot_pow_eq_one`, `pGl_isPrime`, `gl_fermat_little`, `fp2_card_sq` |
| [`Poseidon2SBox.lean`](Papers/zk_goldilocks_poseidon2_fri/Poseidon2SBox.lean) | Width-4/8/12 states, 256-bit `Digest4` & $x^7$ S-box bijection | `State4`, `State8`, `State12`, `Digest4`, `sbox7Gl`, `sbox7InvGl`, `sbox7Gl_inv`, `sbox7InvGl_sbox7Gl` |
| [`RabinIrreducibility.lean`](Papers/zk_goldilocks_poseidon2_fri/RabinIrreducibility.lean) | Choice-free polynomial arithmetic & Rabin irreducibility | `validRabinCert`, `validRabinCert_implies_irreducible` |
| [`RabinCertData.lean`](Papers/zk_goldilocks_poseidon2_fri/RabinCertData.lean) | Kernel-checked Rabin certificates for $M_I^k$ ($k \in \{1,2,3\}, t \in \{4,8,12\}$) | `mi4Pow1_charPoly_irreducible`..`mi12Pow3_charPoly_irreducible` |
| [`Poseidon2Permutation.lean`](Papers/zk_goldilocks_poseidon2_fri/Poseidon2Permutation.lean) | SHAKE-256 XOF RCs, `t=4,8,12` permutations, 256-bit compression & sponge | `rc_non_affine`, `applyME8`, `applyME12`, `applyMIListInv_applyMIList`, `poseidon2Permute8_inv`, `poseidon2Compress2to1`, `friHashLeaf`, `friHashNode`, `friHashLeaf_state_ne_friHashNode_state` |
| [`FriFoldingSoundness.lean`](Papers/zk_goldilocks_poseidon2_fri/FriFoldingSoundness.lean) | `Fp2` FRI folding, path-bit binding, checked `xInv`, & constructive collision extraction | `friCosetPoint`, `friMerklePathConsistent`, `friVerifyFoldStep`, `friVerifyFoldStepWithHint`, `friVerifyFoldStepWithHint_rejects_bad_xInv`, `MerkleCollisionWitness`, `extractNodeCollisionFromTwoConsistentPaths`, `extractFoldEquivocationCollision` |

## Formalization Notes

1. **Constructive Zero-Mathlib Tier-1 Axiom Profile (`{propext, Quot.sound}`, `0` `Classical.choice`)**: All 6 modules in this package (`GoldilocksField`, `Poseidon2SBox`, `RabinIrreducibility`, `RabinCertData`, `Poseidon2Permutation`, `FriFoldingSoundness`, comprising 705 source-level `theorem` declarations [455 public, 250 private] and 1,163 elaborated kernel `theoremInfo` declarations including auxiliary equation/proof lemmas) are proved purely over Lean `Init` strictly within `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorry`, `0` custom axioms). Any optional Mathlib Tier-2 interoperability bridge lives outside this Tier-1 core and is the only layer where `Classical.choice` may appear.
2. **Poseidon2 (`t = 4, 8, 12`), XOF Constants, Rabin Certificates & 256-Bit Compression**: Replaces affine round constants and `[1, 2, 4, 8]` diagonals with pinned SHAKE-256 XOF constants (`rc_non_affine`), generic `O(t)` Sherman-Morrison inversion, 9 kernel-checked Rabin irreducibility certificates (`k in {1, 2, 3}`), width-8 4-limb (256-bit) feed-forward `poseidon2Compress2to1` (`Tr_4(P_8(x) + x)`), and domain-separated `FRI2_LEA`/`FRI2_NOD` width-12 sponge Merkle hashing.
3. **FRI Domain/Path-Bit Binding, Checked `xInv`, & Constructive Collision Extraction**: `FriFoldingSoundness.lean` enforces `isRight == (curIdx % 2 == 1)`, `(height, nodeIdx)`, `friCosetPoint`, `x != 0`, and `GlElem.mul x xInv == GlElem.one` inside `friVerifyFoldStep` / `friVerifyFoldStepWithHint`, and replaces vacuous global injectivity (`hinj`) with constructive `Type`-level `MerkleCollisionWitness` and computable extractors.

## Relation to Prior Lean 4 Work

The `Verified-zkEVM` ecosystem (`ArkLib`, `clean`, `CompPoly`, `rust-lean`) already mechanizes FRI soundness, Poseidon specifications, finite fields, and Goldilocks/FRI Rust extraction in Lean 4. This package is a self-contained, zero-Mathlib `formal-papers-2026` `other/` Tier-1 contribution proving concrete algebraic, invertibility, and 2-to-1 folding invariants purely over Lean `Init` strictly inside `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorry`).
