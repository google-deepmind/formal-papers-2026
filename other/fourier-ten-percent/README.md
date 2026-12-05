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

Section 2 uses the matching model and a trace test to prove the lower bound. The upper bound in sections 3–5 uses a conditional inverse, estimates for a randomly selected set of entries, and propagation of the positive inertia. The original proof package, built with Lean 4.19.0, reports only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for both declarations.

A clean Lean 4.36.0 package build compiled all 109 local modules. PaperLib audited 2,573 local declarations. Each headline theorem uses exactly `propext`, `Classical.choice`, and `Quot.sound`. The proof uses zero PaperLib megatheorem assumptions. The formalization covers density 1/10 and the cyclic Fourier matrix with the same selector on both axes.

The sampling model is defined in the proof. A single Boolean function chooses the same coordinates for both matrix indices. In every positive dimension, choosing no coordinates gives norm zero and choosing all coordinates gives norm one. Both choices have positive probability. The limit concerns the norm of a typical sample as the dimension grows.

## Reproducing the checks

From this package directory, use the Lean version in `lean-toolchain` and the dependency revisions in `lake-manifest.json`.

```sh
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build Papers.fourier_ten_percent
lake exe module-system Papers.fourier_ten_percent
lake exe axioms --root Papers
```
