# Five Squarings for an Extremal Odd Polynomial

> The section numbers below refer to the ten-page manuscript dated 30 December 2026, pinned in [formalization.yaml](formalization.yaml).

Among odd polynomials of degree at most 33 that map $[0,1]$ into itself, exactly one maximizes the derivative at zero. Write this polynomial as $x h(x^2)$. Degree alone requires four squarings to evaluate the degree-sixteen factor $h$. In a two-buffer model the exact cost is five. The proof gives a quantitative obstruction to approximating the optimum with four writes.

## Source & Attribution

[Hexagon 2612.12074v1](https://hexagonmath.org/2612.12074v1) was published on 30 December 2026. Its [archived TeX](https://hexagonmath.org/src/2612.12074v1) matches the pinned companion byte for byte.

Samuil Petkov, [*Five Squarings for an Extremal Odd Polynomial*](https://github.com/SamPetkov/five-squarings/blob/b007e0d46c197516ddde971f2c13095fcb154434/paper/main.pdf), 30 December 2026. The [author's license notice](https://github.com/SamPetkov/five-squarings/blob/b007e0d46c197516ddde971f2c13095fcb154434/README.md#licenses) grants [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript, with the [standard disclaimer of warranties](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5).

This package adapts the author's [thirty Lean modules](https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434/lean) directly under the [original Apache 2.0 license](https://github.com/SamPetkov/five-squarings/blob/b007e0d46c197516ddde971f2c13095fcb154434/LICENSE). This package and its documentation use [Apache 2.0](LICENSE).

OpenAI Codex and Gemini 4 Neon contributed to the arguments, formalization and writing. OpenAI Codex prepared this adaptation. It uses public imports, a common namespace and shorter modules. Some helpers are visible across module boundaries. A few large integer literals use hexadecimal for compactness. The repository's axiom audit replaces inline diagnostic commands.

## Reading the proofs

All names below are relative to `Papers.other_five_squarings`.

The [evaluation rule](Papers/other_five_squarings/Paper46Composition.lean) starts with $t$ and a polynomial of degree at most one. A write retains one old value and computes $aS^2+T$, where $S$ and $T$ are arbitrary affine functions of both old values. The model counts the writes for $h(t)$, excluding the substitution $t=x^2$ and the final multiplication by $x$.

1. **Theorem 1.1.** [`Paper46CertifiedConclusion.quantitative_gaps`](Papers/other_five_squarings/Paper46CertifiedConclusion.lean) proves uniqueness and both strict separations. Every admissible limit of four-write maps loses more than $9/200$ in slope at zero. The uniform error on the unit interval exceeds $100001/8000000$ even without admissibility. The infimum over four-write outputs exceeds $1/80$.
2. **Sections 2 and 3.** [The coefficient obstruction](Papers/other_five_squarings/Paper46Closure.lean) survives taking limits. [Signed interpolation](Papers/other_five_squarings/Paper46Rows.lean) compares slopes using the seventeen contact points. [The contact equations](Papers/other_five_squarings/Paper46Defect.lean) determine an optimizer, and [the eight double roots](Papers/other_five_squarings/Paper46Factor.lean) give the scaled square factorization.
3. **Lemma 4.1 and Theorem 1.2.** [`Paper46Five.four_of_monic_octic` and `Paper46Five.exact_cost`](Papers/other_five_squarings/Paper46Five.lean) give the construction and the matching lower bound. Four writes suffice for any monic octic. A final scaled square reaches the optimizer. Extra writes can copy their input, so it is reachable after exactly $n$ writes if and only if $n\ge5$.
4. **Sections 5–7.** [The interpolation simplices](Papers/other_five_squarings/Paper46Simplex.lean) restrict potential competitors. [The quadratic test](Papers/other_five_squarings/Paper46CertifiedCone.lean) and [the vertex bounds](Papers/other_five_squarings/Paper46CertifiedBoxes.lean) exclude them.
5. **Proposition 8.1.** [`Paper46Tower.compress` and `Paper46Tower.closure_subset_four`](Papers/other_five_squarings/Paper46Tower.lean) treat the stricter rule that the squared buffer must survive. For a final output of degree at most sixteen, arbitrarily many restricted writes give no advantage over four unrestricted writes. Intermediate degrees are unrestricted.

## Formalization Notes

The closure is taken in the seventeen real coefficients of the factor. The uniform error compares the corresponding odd maps. The slope bound requires admissibility, whereas the uniform bound only requires the degree limit and membership in the coefficient closure.

Section 7 supplies a short rational calculation. The formal proof certifies the same quantitative conclusions with its own dyadic witness in a cube of radius $2^{-100}$. It does not import the numerical output of an external checker. Uniqueness identifies the optimizer in both descriptions. The proof makes no convergence claim about a matrix iteration.

## Reproducing the checks

This package targets Lean 4.37.0 and PaperLib v4.37.0. The [manifest](lake-manifest.json) pins the dependency revisions. Run from this directory.

```sh
lake exe cache get
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```
