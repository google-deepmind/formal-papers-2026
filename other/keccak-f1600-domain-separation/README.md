# Keccak-f[1600] Algebraic Invertibility and Domain-Padding Separation (`keccak-f1600-domain-separation`)

Standalone Lean 4 (`v4.36.0`) formalization of the Keccak-f[1600] sponge permutation (NIST FIPS-202 and Ethereum Keccak-256), proving exact round-step bijectivity (including `chiRow^4 = id`), linear `theta` parity invariants, `rho`/`pi` invertibility, and unconditional `pad10*1` injectivity and separation between Ethereum Keccak-256 (`0x01`) and NIST SHA3-256 (`0x06`) across all message lengths.

## Source & Attribution

- **Title**: *Keccak-f[1600] Algebraic Invertibility and Ethereum vs. NIST SHA3-256 Domain-Padding Separation*
- **Author(s)**: Haris Mekic
- **Copyright**: Copyright (c) 2026 Haris Mekic
- **License**: Apache-2.0 (`LICENSE`, https://www.apache.org/licenses/LICENSE-2.0)
- **Standards Modeled**: NIST FIPS-202 (SHA-3 Standard) and Ethereum Yellow Paper (`KEC`)

## Modules & Formalized Results

All public definitions and theorems live in `namespace Papers.keccak_f1600_domain_separation` inside [`Papers/keccak_f1600_domain_separation/KeccakF1600.lean`](Papers/keccak_f1600_domain_separation/KeccakF1600.lean):

| Section | Topic | Key Declarations |
| :--- | :--- | :--- |
| 1 | 64-bit cyclic rotation algebra | `rotl64`, `rotr64`, `rotl64_rotr64`, `rotr64_rotl64`, `rotl64_add`, `rotl64_xor`, `rotl64_injective` |
| 2 | Materialized 5x5 state (`1600` bits) | `Row5`, `State5x5`, `zeroState`, `stateXor`, `State5x5.ext`, `State5x5.get_ofFn` |
| 3 | `theta` linear column-parity diffusion | `colParity`, `thetaD`, `totalParity`, `thetaStep`, `thetaStep_xor`, `thetaStep_colParity`, `thetaStep_totalParity`, `thetaStep_cpKernel_fixed` |
| 4 | `rho` lane rotation bijection | `rhoOffset`, `rhoOffset_lt_64`, `rhoStep`, `rhoInv`, `rhoStep_rhoInv`, `rhoInv_rhoStep`, `rhoStep_injective` |
| 5 | `pi` 5x5 lane permutation bijection | `piSrc`, `piDst`, `piStep`, `piInv`, `piStep_piInv`, `piInv_piStep`, `piStep_injective`, `piStep_origin_fixed` |
| 6 | `chi` 5-bit nonlinear bijection | `Bits5`, `chiBits`, `chiRow`, `chiRowInv`, `chiRow_order_4`, `chiRowInv_chiRow`, `chiRow_chiRowInv`, `chiRow_injective`, `chiRow_surjective`, `chiStep`, `chiStepInv`, `chiStepInv_chiStep`, `chiStep_chiStepInv`, `chiStep_injective` |
| 7 | `iota` involution & 24-round RC schedule | `iotaStep`, `iotaStep_involution`, `iotaStep_other_lanes`, `keccakRC`, `keccakRC_ne_zero`, `keccakRound`, `keccakRound_zero_breaks_symmetry`, `keccakF1600` |
| 8 | Domain-padding separation & injectivity | `keccak256Rate`, `ethKeccakDS`, `nistSha3DS`, `pad101`, `ethPad`, `sha3Pad`, `pad101_length_exact`, `pad101_length_mod_136`, `ethPad_ne_sha3Pad`, `pad101_injective`, `ethPad_injective`, `sha3Pad_injective` |
| 9 | Executable sponge & ABI selector | `bytes8ToLaneLE`, `laneToBytes8LE`, `absorbOneBlock`, `squeeze32`, `keccakSponge256`, `keccak256`, `sha3256`, `ethSelector4`, `keccak256_length`, `sha3256_length`, `ethSelector4_length` |

## Formalization Notes

1. **Zero-Mathlib standalone core**: The formalization depends only on Lean 4 `Init` (`UInt64`, `UInt8`, `BitVec`, `Fin`, `List`) with zero `sorry`, zero custom axioms, and zero `native_decide`/`bv_decide`.
2. **Exact `pad10*1` boundary (`len % 136 = 135`)**: When a single byte remains in the final 136-byte rate block, `pad101` ORs the domain separator with `0x80`, giving `0x81 ≠ 0x86` for Ethereum (`0x01`) vs. NIST SHA3-256 (`0x06`). Both the single-byte boundary and multi-byte padding cases are unified in `ethPad_ne_sha3Pad` and `pad101_injective`.
