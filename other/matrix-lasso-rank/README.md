# A Sharp Rank Bound for the Matrix LASSO

> This formalization covers the seven-page manuscript dated 29 December 2026, pinned in [formalization.yaml](formalization.yaml). Section and theorem numbers refer to that version.

A rank-one matrix is observed without noise. Can adding a nuclear norm penalty to a weighted least-squares loss produce a rank-two estimate? For a positive definite quadratic loss the answer depends on the ratio of the largest weight to the smallest. A rank-two example exists precisely when that ratio exceeds $3+2\sqrt{2}$. The equality case matters.

## Source & Attribution

[Hexagon 2612.12070v1](https://hexagonmath.org/2612.12070v1) was published on 30 December 2026. Its [archived TeX](https://hexagonmath.org/src/2612.12070v1) matches the pinned companion byte for byte.

Samuil Petkov, [*A Sharp Rank Bound for the Matrix LASSO*](https://github.com/SamPetkov/matrix-lasso-rank/blob/b1409641268527b05988c5a1c278e4d99e47a3d0/paper/main.pdf), 29 December 2026. The [author's license notice](https://github.com/SamPetkov/matrix-lasso-rank/blob/b1409641268527b05988c5a1c278e4d99e47a3d0/README.md#licenses) grants [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript, with the [standard disclaimer of warranties](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5).

This package adapts the author's [eight Lean modules](https://github.com/SamPetkov/matrix-lasso-rank/tree/b1409641268527b05988c5a1c278e4d99e47a3d0/lean) directly. The original code and documentation are available under [Apache 2.0](https://github.com/SamPetkov/matrix-lasso-rank/blob/b1409641268527b05988c5a1c278e4d99e47a3d0/LICENSE). This package and its documentation use [Apache 2.0](LICENSE).

OpenAI models contributed to the mathematical arguments, examples, manuscript and original Lean proofs. OpenAI Codex prepared this adaptation, including the module declarations, imports, namespace and documentation. The long noise estimate now uses a separate lemma for its orthogonal decomposition and energy bounds. The repository's axiom audit replaces the separate diagnostic file in the companion.

## Reading the proofs

All names below are relative to `Papers.other_matrix_lasso_rank`.

[`RipMeasurements.lean`](Papers/other_matrix_lasso_rank/RipMeasurements.lean) contains Theorem 1.1. Search for `measured_rank_bound_iff`. The target has rank $r$ and the rank to exclude is $k$, with $1\le r\lt k$ and $k$ at most the smaller matrix dimension. Write $\varepsilon$ for the operator norm bound on the adjoint noise divided by the penalty, with $0\le\varepsilon\lt1$. Let $\delta\in[0,1)$ bound the relative distortion of **squared** norms on matrices of rank at most $r+k$. The theorem gives a unique minimizer of rank strictly below $k$ for every admissible instance exactly when

$$
\delta^2 \bigl[r(1+\varepsilon)^2 + (k-r)(1-\varepsilon)^2\bigr]
\le (k-r)(1-\varepsilon)^2.
$$

The converse supplies examples with the full ambient number of measurements. The threshold is uniform over the measurement count. The optimal threshold for each fixed smaller count and the smallest sufficient isometry order are separate questions.

## Proof map

1. [Certificates](Papers/other_matrix_lasso_rank/RipContact.lean) and [continuation](Papers/other_matrix_lasso_rank/RipContinuation.lean). A single certificate works for all minimizers. Its continuity lets us locate the first time it preserves lengths on a subspace of dimension $k$.
2. [Rank exclusion](Papers/other_matrix_lasso_rank/RipPathBound.lean) and [noise](Papers/other_matrix_lasso_rank/RipNoise.lean). The estimate at first contact includes the equality case. The noisy theorem is `RipNoise.noisy_rank_bound`.
3. [Reflections](Papers/other_matrix_lasso_rank/RipWitness.lean) and [sharp examples](Papers/other_matrix_lasso_rank/RipSharpness.lean). A reflection prescribes the action of the quadratic loss on the difference between the target and the estimate. `RipSharpness.noisy_rank_bound_iff` gives the sharp statement for a general quadratic loss.
4. [Finite measurements](Papers/other_matrix_lasso_rank/RipMeasurements.lean). `RipMeasurements.measured_rank_bound` and `RipMeasurements.measured_rank_sharp` give the two directions of Theorem 1.1. The source uses `η` for the paper’s $\varepsilon$.
5. [Condition numbers](Papers/other_matrix_lasso_rank/RipFiniteCondition.lean). Corollary 5.1 corresponds to `RipFiniteCondition.rank_bound_of_band` and `RipFiniteCondition.condition_jump_iff`. Setting the noise to zero in `RipFiniteCondition.noiseless_condition_jump_iff` and taking $r=1$, $k=2$ gives the opening example by elementary algebra.

## Formalization Notes

1. **Section 1.1, measurements and norms.** The paper uses real rectangular matrices in coordinates. Lean uses linear maps between finite-dimensional real inner product spaces. The Frobenius pairing is computed using a finite Parseval frame, a family of vectors whose outer products sum to the identity. Taking the standard orthonormal basis recovers the matrix formulas. The nuclear norm is defined as the supremum of the pairing over operator norm contractions. The equality of this dual description with the sum of singular values is a standard mathematical identification external to the proof.
2. **Theorem 1.1, distortion and noise.** Lean calls the noise allowance `η` and writes the threshold after squaring and clearing its positive denominator. The norm bound on the normalized adjoint noise is a pointwise inequality on each vector. The assumptions retain the closed endpoint of the isometry bound and the strict upper limit on the noise.
3. **Sections 2 and 3, rank exclusion.** The paper expresses contact through singular values and estimates the displacement using a singular value inequality. Lean measures saturation by the kernel of the defect of a contraction, and uses the dual description of the nuclear norm and subspace decompositions. The formal theorem proves the rank and uniqueness conclusion independently of those intermediate inequalities.
4. **Section 4 and Corollary 5.1, sharpness.** The paper realizes the positive definite operator using a square root and describes endpoint attainment with eigenvalues. Lean constructs the finite measurements by factoring the quadratic form, and encodes spectral bounds and their attainment as quadratic inequalities and equalities on nonzero vectors. For a finite-dimensional self-adjoint operator, attainment of the extreme Rayleigh quotients gives the extreme eigenvalues. Both expressions keep the same strict threshold for a rank jump.

## Reproducing the checks

This package uses Lean 4.37.0. The [manifest](lake-manifest.json) pins PaperLib and its dependencies. Run these commands from this directory.

```sh
lake exe cache get
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```
