# The Heine–Shephard problem

> This package formalizes the main results of [arXiv:2612.47584v1](https://arxiv.org/abs/2612.47584v1).
> See [formalization.yaml](formalization.yaml) for the version and [Coverage.md](Coverage.md) for the correspondence.
> The Lean files retain the attribution and internal numbering of the earlier Zenodo edition.

Which homogeneous polynomials are volumes of nonnegative linear combinations
of compact convex sets? Write $\mathcal V_{n,d}$ for the locus of their coefficient
vectors, where n counts the sets and d is the dimension. For positive n and d, the locus is
semialgebraic exactly when n ≤ 2 or d ≤ 2. In general it admits effective
quadratic tests of increasing accuracy. For each fixed n ≥ 17 and d ≥ 3,
even membership of rational vectors is undecidable.

## Build and use

Run these commands in `arxiv/2612.47584` with elan installed.

```sh
lake exe cache get
lake build
```

[Main.lean](Papers/HeineShephard/Main.lean) imports the whole development.
For example, the following file checks a selection of results.

```lean
import Papers.HeineShephard.Main

open Papers.HeineShephard

#check semialgebraic_iff_two
#check approximations
#check auxiliary_systems
#check coefficient_systems
#check rational_nonmembership
```

## Main results in arXiv v1

| Paper | Statement | Lean |
| --- | --- | --- |
| [1.2](https://arxiv.org/pdf/2612.47584v1#page=2) | Semialgebraicity exactly for n ≤ 2 or d ≤ 2 | [`semialgebraic_iff_two`](Papers/HeineShephard/Main.lean#L79) |
| [1.3 and 3.1](https://arxiv.org/pdf/2612.47584v1#page=3) | Ordered Gram factorization and at most (r+2 choose 2) oriented directions | [`planar_realization`](Papers/HeineShephard/Main.lean#L85) · [`ordered_gram_and_rank`](Papers/HeineShephard/Foundations/Classification.lean#L62) |
| [1.4(i)](https://arxiv.org/pdf/2612.47584v1#page=3) | Effective homogeneous rational quadratic tests and exact intersection | [`coefficient_systems`](Papers/HeineShephard/Main.lean#L145) · [`matrixLevel_intersection`](Papers/HeineShephard/Five/MatrixLevels.lean#L85) · [`normalize_iff`](Papers/HeineShephard/Two/Simplex.lean#L69) |
| [1.4(ii)](https://arxiv.org/pdf/2612.47584v1#page=3) | Coefficient ℓ¹ error at most (16d³ + 1)/s on the simplex | [`approximations`](Papers/HeineShephard/Main.lean#L105) · [`matrixSystems_effective`](Papers/HeineShephard/Five/GridSystem.lean#L67) |
| [1.5](https://arxiv.org/pdf/2612.47584v1#page=4) | Binary, planar and general cases, assembled from the preceding results and §2 | [`binary_criterion`](Papers/HeineShephard/Foundations/Elementary.lean#L119) · [`planar_realization`](Papers/HeineShephard/Main.lean#L85) · [`coefficient_systems`](Papers/HeineShephard/Main.lean#L145) |
| [4.1](https://arxiv.org/pdf/2612.47584v1#page=13) | Sharp logarithmic gain at every R > 1 | [`logarithmic_gap`](Papers/HeineShephard/Main.lean#L93) |
| [6.1](https://arxiv.org/pdf/2612.47584v1#page=22) | Rational nonmembership is recursively enumerable and many-one complete, already for n ≥ 17 and d ≥ 3 | [`rational_nonmembership`](Papers/HeineShephard/Main.lean#L181) |

## Formalization Notes

* **Editions.** The README and [source map](Coverage.md) use arXiv numbering.
  The development retains its existing `Papers.HeineShephard` namespace.
  In Lean comments, Theorems 1, 2 and 3 refer to the earlier edition.
  They correspond respectively to the classification in 1.2, the approximation
  results underlying 1.4 and the strengthened undecidability result in 6.1.
* **Scope.** Theorem 1.5 collects the binary, planar and general statements.
  The Lean results are given separately. In §6 the four-pair reduction gives
  the bound n ≥ 17 recorded in the arXiv acknowledgements. This proves 6.1
  for n ≥ 25 by restriction. The package does not claim a line-by-line
  formalization of the different reduction in Lemmas 6.2–6.5.

* **Volumes.** [`Realizes`](Papers/HeineShephard/VolumePolynomial/BodyNormalization.lean#L128) quantifies over all nonnegative
  weights, including zero. The bodies are nonempty and may have empty
  interior. The zero polynomial is realized by points. Coordinates are
  ordinary monomial coefficients, so a mixed area occurs with factor two
  off the diagonal. [`coefficient_multinomial`](Papers/HeineShephard/Two/MixedCoefficients.lean#L147) gives the
  factor in every degree.
* **Geometry.** The nonzero planar criterion uses strictly positive weights
  and allows either ordered block to be empty. Zero columns are convenient
  for elimination. [`polygon_zero`](Papers/HeineShephard/PlanarRealization/Rank.lean#L61) treats the zero matrix separately.
  The proof of the inscribed quadrilateral uses a complex eigenline.
  For the earlier edition’s comparison on p. 2, [`counterexample`](Papers/HeineShephard/Lorentzian/Reverse.lean#L112) gives
  an independent Lorentzian cubic violating the reverse inequality.
  In §4 the loss λ is written ε and some estimates use 1/R. The lift
  counts the variables other than the distinguished x.
* **Effectivity.** [`system`](Papers/HeineShephard/Five/Assemble.lean#L78) produces rational rows from n, d and s.
  The polynomial estimate concerns the size of the output. Extraction uses
  the points from an exact real solution. For fixed n and d,
  [`matrixSystems_effective`](Papers/HeineShephard/Five/GridSystem.lean#L67) proves computability in s of the
  coefficient tests. The proof of recursive enumerability also gives a
  separate enumeration by [rational ball certificates](Papers/HeineShephard/Effective/CoRE.lean).
* **Decision problems.** Definability uses the ordered real field with a
  predicate for the full locus and no real parameters. The proof of Theorem 6.1 uses
  signed rational arrays and computable many-one reductions. On the outputs
  of this reduction, realizability corresponds to **nonhalting**. For a given
  vertex bound one can decide whether a polytopal realization within that
  bound exists, allowing real vertices. Searching over all bounds semidecides
  polytopal realizability. Proposition 6.3 of the earlier edition explains why this search can miss
  a realizable input.

## Source & Attribution

Caius Folkerts, [*The Heine-Shephard problem*](https://arxiv.org/abs/2612.47584v1),
arXiv:2612.47584v1, 30 December 2026. The author contributes this formalization
under the Google CLA. The paper carries the [arXiv nonexclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).

The original Lean headers credit the earlier source used to develop the proofs.

Caius Folkerts, [*The Heine–Shephard problem*](https://doi.org/10.5281/zenodo.25635213),
Zenodo v2, 25 December 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
without warranties. This adaptation ports the author’s
[companion Lean project](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/heine_shephard)
to Lean 4.37.0, reorganizes it under `Papers.HeineShephard` and extends
the geometric constructions, effective tests and reductions for the earlier edition.

The proof of the four-pair prerequisite for the stronger bound in §6 adapts §§2–4 of
Vesa Halava and Ville Salo, [*The Post Correspondence Problem with Four Pairs*](https://arxiv.org/abs/2612.09469v2),
arXiv:2612.09469v2, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
without warranties. The [Lean reduction](Papers/HeineShephard/Decidability/Guarded/Universal.lean)
includes the input coding and the opening constraint. It was proved independently
of [PCP4](https://github.com/vosalo/PCP4).

The code and documentation are released under [Apache 2.0](LICENSE).
See [NOTICE](NOTICE) and [THIRD_PARTY.md](THIRD_PARTY.md) for the original
source records, library credits and modifications.
