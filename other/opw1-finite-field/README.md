# Linear-Flip Finite-Field Resolution of Conjecture OPW(1) over `ZMod 2`

This package contains a complete, end-to-end Lean 4 (`v4.36.0`) proof, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero analytic black boxes, of the finite-field linear-flip alternating-matrix theorem (`OPW(1)`) over `ZMod 2`.

## Source & Attribution

- **Title**: *Linear-Flip Finite-Field Resolution of Conjecture OPW(1) over ZMod 2*
- **Author**: Jonas Hertner
- **Copyright**: Copyright (c) 2026 Jonas Hertner.
- **License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0). Original mathematical proof and Lean 4 formalization contributed directly by the sole author.

## Novel and Useful Contribution

1. **Uniform constant survival at linear flip length `m = 7 * g` across all adversarial starting matrices:** For every `g >= 1` and any deterministic shift map `xi`, at least a `1 - (4 / 5) ^ (g + 1)` fraction of tuples `(v, b)` in `(F_2^{2g})^{7g} x (H_0)^{7g}` (where `H_0 = ker(x -> 1 . x)`) simultaneously achieves full-rank survival density at least `1 / 93391` over `tau in F_2^{7g}` for EVERY alternating matrix `C_0 in Alt_{2g}(F_2)` (`2^{g(2g-1)}` adversarial initial states at once). The same bound holds for uniform pairs `(v, u) in ((F_2^{2g})^{7g})^2`.
2. **Eliminates quadratic flip overhead in alternating-matrix perturbation and linear-flip 4-descent:** Naive greedy rank-repair or union bounds over `Alt_{2g}(F_2)` require `Omega(g^2)` flips. Combining the exact alternating rank-jump / rank-drop / `1`-ejection trichotomy, a finite-field Grassmannian exponential-moment union bound over all even-dimensional subspaces `W <= F_2^{2g}`, and a weighted hypercube telescoping flow (`weighted_telescoping_flow_bound`) closes the linear `m = 7 * g` regime completely over `ZMod 2`.
3. **Minimal, zero-redundancy public API:** All 9 internal step lemmas and 10 internal counting definitions are private; only the 6 core mathematical definitions and 5 essential theorems are exported.

## Declaration Map (`Papers.opw1_finite_field`)

| Role | Lean Declaration (`Papers/opw1_finite_field/OPW1FiniteField.lean`) |
| :--- | :--- |
| Alternating matrices & flips | `IsAlt`, `altOuterMat`, `onesVec`, `onesDotLin`, `zeroSumHyperplane`, `flipSum` |
| Even rank of alternating matrices over `ZMod 2` | `isAlt_even_rank` |
| Weighted hypercube telescoping flow inequality | `weighted_telescoping_flow_bound` |
| Headline Theorem 1 (shifted-hyperplane `OPW(1)`) | `opw1_shifted_hyperplane_theorem` |
| Headline Theorem 2 (uniform-pair `OPW(1)`) | `opw1_uniform_pairs_theorem` |
| Headline Theorem 3 (existential linear-flip `OPW(1)`) | `opw1_linear_flip_exists` |

## Formalization Notes

- Every headline theorem is unconditional for all `g >= 1` (zero custom hypotheses that could be vacuous; `g = 1` and `C_0 = 0` are immediate witnesses).
- This package intentionally isolates the 100% self-contained finite-field theorem (`OPW(1)`) and omits analytic prime-factorization equidistribution inputs that rely on external sieve literature.
