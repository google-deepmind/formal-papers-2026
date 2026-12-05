# A Lean-verified norm limit for a random principal Fourier submatrix

## Source & Attribution

Muhammad Nadir Shah Khan, 2 December 2026. The public manuscript has nine pages. Copyright © 2026 Muhammad Nadir Shah Khan. The author has authorized redistribution of the manuscript under CC BY 4.0. [Manuscript](https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The author’s proof was adapted to the Formal Papers module layout. OpenAI Codex assisted in its preparation. The proof code is licensed under Apache 2.0. The material is provided without warranties. Inclusion of a reference to PaperLib implies no endorsement by Google DeepMind.

## Main results

Let each element of the cyclic group of order `n` be retained independently with probability 1/10. Use that same set of elements to select both rows and columns of the unitary Fourier matrix. Take the Euclidean operator norm, with value zero for the empty set.

| Source claim | Lean declaration under `Papers.fourier_ten_percent.FourierTenPercentTheorem` |
| --- | --- |
| Theorem 1, convergence in probability to 3/5 over all positive dimensions | `converges_in_probability` |
| Theorem 1, upper-tail probability eventually at most n to the power −A for each fixed excess ε > 0 and A ≥ 0 | `upper_tail_rate` |

## Formalization notes

Section 2 uses the matching model and a trace test to prove the lower bound. The upper bound in sections 3–5 uses a conditional inverse, estimates for a randomly selected set of entries, and propagation of the positive inertia. The original proof package, built with Lean 4.19.0, reports only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for both declarations. On Lean 4.36.0, six modules passed individual checks in the compatibility build. The full package build then stopped at `RandomFrameOpenPath`, `RandomHermitianBorder`, `FourierCriticalDensity`, `FourierPencilComparison`, and `FourierFreeModel`. Diagnostics include a type mismatch in `FourierCriticalDensity` and unsolved goals in `FourierFreeModel`. The two headline declarations still require a successful build and axiom audit on this toolchain. The package passes the static formatting, source-option and metadata checks.
