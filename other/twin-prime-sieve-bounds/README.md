# A Calculator for Twin-Prime Bounds

> This formalization corresponds to the specific version recorded in [`formalization.yaml`](formalization.yaml). Any remarks here refer to this formalized version.

## Source & Attribution

- **Title:** *A Calculator for Twin-Prime Bounds*
- **Author:** Brian Mingus
- **Canonical DOI / Zenodo:** <https://doi.org/10.83249/0a6k-8r10> · <https://zenodo.org/records/25637759>
- **Paper:** [Zenodo PDF](https://zenodo.org/records/25637759/files/A-Calculator-for-Twin-Prime-Bounds.pdf) · [Author’s copy with cover page](https://brianmingus.com/papers/prime-windows.pdf)
- **alphaXiv:** <https://www.alphaxiv.org/abs/2612.twin-prime-sieve-bounds>
- **Hexagon:** <https://hexagonmath.org/2612.06377v3>
- **Prove2Me:** <https://prove2.me/missions/A_Calculator_for_Twin-Prime_Bounds>
- **Upstream Lean source:** <https://github.com/mingusb/twin-primes-palomar> · <https://github.com/mingusb/twin-primes>
- **Source License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
- **Source copyright** © 2026 Brian Mingus.
- **Disclaimer of warranties** The source paper is provided as is, without warranties, to the extent permitted by law. See [CC BY 4.0, Section 5](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5).
- **Modifications** This package adapts selected results and their companion Lean proofs for the `Papers.twin_prime_sieve_bounds` namespace. It splits the moment proofs across two modules and adds examples showing that the hypotheses hold together.
- **Package License:** [Apache License, Version 2.0](LICENSE)

## Main Results

All declarations live under `Papers.twin_prime_sieve_bounds`. Page numbers refer to the Zenodo PDF and [Hexagon v3](https://hexagonmath.org/pdf/2612.06377v3).

| Module | Topic | Key Lean declarations |
| --- | --- | --- |
| [Solution.lean](Papers/twin_prime_sieve_bounds/Solution.lean) | Exact sieve-summary minimization over an ordered field. [Theorem 1 and Corollary 2, pp. 2–4](https://zenodo.org/records/25637759/files/A-Calculator-for-Twin-Prime-Bounds.pdf#page=2) | `Calculator.Chain.iff_tests`, `Calculator.Chain.exact_minimum`, `Calculator.Chain.attained`, `Calculator.Chain.monotone`, `Calculator.Chain.no_separator` |
| [MeasuredSolution.lean](Papers/twin_prime_sieve_bounds/MeasuredSolution.lean) | Finite two-cutoff sieve evaluation on `(4096, 8192]`. [§2.2, pp. 3–4](https://zenodo.org/records/25637759/files/A-Calculator-for-Twin-Prime-Bounds.pdf#page=3) | `Calculator.Measured.measurements`, `Calculator.Measured.recovered`, `Calculator.Measured.direct`, `Calculator.Measured.sharp` |
| [PackingSolution.lean](Papers/twin_prime_sieve_bounds/PackingSolution.lean) | Wei-style logarithmic factor packing. [§7.9, Lemma 52, cases 3–4 and attachment, p. 78](https://zenodo.org/records/25637759/files/A-Calculator-for-Twin-Prime-Bounds.pdf#page=78) | `Calculator.Switching.fixed_branch`, `Calculator.Switching.delayed_branch`, `Calculator.Switching.attach` |
| [MomentBounds.lean](Papers/twin_prime_sieve_bounds/MomentBounds.lean) | Moment-extrapolation estimator and dyadic bias bounds. [§4.1, Theorem 5, pp. 8–9](https://zenodo.org/records/25637759/files/A-Calculator-for-Twin-Prime-Bounds.pdf#page=8) | `GapTwo.Lift.unbounded`, `GapTwo.Lift.recover`, `GapTwo.Lift.valid` |
| [MomentRecovery.lean](Papers/twin_prime_sieve_bounds/MomentRecovery.lean) | Histogram collision thresholds and optimal recovery plan. [§4.2, equation (17), Theorem 6 and Proposition 7, pp. 9–11](https://zenodo.org/records/25637759/files/A-Calculator-for-Twin-Prime-Bounds.pdf#page=9) | `GapTwo.Lift.plan`, `GapTwo.Lift.seven_minimal`, `GapTwo.Lift.auto_goal` |

## Witnesses for the hypotheses

- In `Solution.lean`, `chain_witness` uses two cutoffs over the rationals. With the optional score cap tightened from 4 to 1, the first row forces a minimum of 1. The table with `P = (5, 4)`, `D = (2, 1)` and `N = 2` attains it in the relaxed count model. In `no_separator_witness`, the same positive pool bounds and triple caps allow zero when the score and far-fraction restrictions are removed.
- In `PackingSolution.lean`, `fixed_branch_witness` and `delayed_branch_witness` pack nonempty lists of positive exponents. `attach_witness` then adds a factor of size `z / 2` to the delayed packing.
- In `MomentBounds.lean`, `recover_witness` uses readings that exceed the exact mass by `1 / 20` at every node. In `MomentRecovery.lean`, `noisy_settings` checks the full error budget for every `X ≥ 16` with `P = X` and `R = 1 / 2`. The resulting `auto_goal_witness` proves that the corrected estimate exceeds `1 / 2` on arbitrarily large windows if and only if there are infinitely many twin primes. The example supplies the measurements and the error bounds. It leaves the threshold condition open.

## Formalization Notes

- `Solution.lean`, `MeasuredSolution.lean`, `PackingSolution.lean`, and the split `MomentBounds.lean` / `MomentRecovery.lean` pair correspond directly to the standalone development in `mingusb/twin-primes-palomar` without custom option overrides (`maxHeartbeats`, `maxRecDepth`), `sorry`, or non-standard axioms.
- Splitting `MomentSolution` into `MomentBounds.lean` (cancellation, error sensitivity, and dyadic bias bounds) and `MomentRecovery.lean` (three-point blending, Vandermonde indistinguishability, and recovery planning) keeps every Lean file under the repository line-count limit while preserving every original theorem statement cleanly inside `Papers.twin_prime_sieve_bounds`.
- `MeasuredSolution.lean` checks the finite twin count on `(4096, 8192]` via Lean's kernel reducer (`decide +kernel`) rather than native compilation.
