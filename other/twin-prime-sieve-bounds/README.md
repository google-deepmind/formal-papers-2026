# A Calculator for Twin-Prime Bounds

> This formalization corresponds to the specific version recorded in [`formalization.yaml`](formalization.yaml). Any remarks here refer to this formalized version.

## Source & Attribution

- **Title:** *A Calculator for Twin-Prime Bounds*
- **Author:** Brian Mingus
- **Canonical DOI / Zenodo:** <https://doi.org/10.83249/0a6k-8r10> · <https://zenodo.org/records/25637759>
- **PDF:** <https://brianmingus.com/papers/prime-windows.pdf>
- **alphaXiv:** <https://www.alphaxiv.org/abs/2612.twin-prime-sieve-bounds>
- **Hexagon:** <https://hexagonmath.org/2612.06377v3>
- **Prove2Me:** <https://prove2.me/missions/A_Calculator_for_Twin-Prime_Bounds>
- **Upstream Lean source:** <https://github.com/mingusb/twin-primes-palomar> · <https://github.com/mingusb/twin-primes>
- **Source License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
- **Package License:** [Apache License, Version 2.0](LICENSE)

## Main Results

All declarations live under `Papers.twin_prime_sieve_bounds`:

| Module | Topic | Key Lean declarations |
| --- | --- | --- |
| [Solution.lean](Papers/twin_prime_sieve_bounds/Solution.lean) | Exact sieve-summary minimization over an ordered field | `Calculator.Chain.iff_tests`, `Calculator.Chain.exact_minimum`, `Calculator.Chain.attained`, `Calculator.Chain.monotone`, `Calculator.Chain.no_separator` |
| [MeasuredSolution.lean](Papers/twin_prime_sieve_bounds/MeasuredSolution.lean) | Finite two-cutoff sieve evaluation on `(4096, 8192]` | `Calculator.Measured.measurements`, `Calculator.Measured.recovered`, `Calculator.Measured.direct`, `Calculator.Measured.sharp` |
| [PackingSolution.lean](Papers/twin_prime_sieve_bounds/PackingSolution.lean) | Wei-style logarithmic factor packing | `Calculator.Switching.fixed_branch`, `Calculator.Switching.delayed_branch`, `Calculator.Switching.attach` |
| [MomentBounds.lean](Papers/twin_prime_sieve_bounds/MomentBounds.lean) | Moment-extrapolation estimator and dyadic bias bounds | `GapTwo.Lift.unbounded`, `GapTwo.Lift.recover`, `GapTwo.Lift.valid` |
| [MomentRecovery.lean](Papers/twin_prime_sieve_bounds/MomentRecovery.lean) | Histogram collision thresholds and optimal recovery plan | `GapTwo.Lift.plan`, `GapTwo.Lift.seven_minimal`, `GapTwo.Lift.auto_goal` |

## Formalization Notes

- `Solution.lean`, `MeasuredSolution.lean`, `PackingSolution.lean`, and the split `MomentBounds.lean` / `MomentRecovery.lean` pair correspond directly to the standalone development in `mingusb/twin-primes-palomar` without custom option overrides (`maxHeartbeats`, `maxRecDepth`), `sorry`, or non-standard axioms.
- Splitting `MomentSolution` into `MomentBounds.lean` (cancellation, error sensitivity, and dyadic bias bounds) and `MomentRecovery.lean` (three-point blending, Vandermonde indistinguishability, and recovery planning) keeps every Lean file under the repository line-count limit while preserving every original theorem statement cleanly inside `Papers.twin_prime_sieve_bounds`.
- `MeasuredSolution.lean` checks the finite twin count on `(4096, 8192]` via Lean's kernel reducer (`decide +kernel`) rather than native compilation.
