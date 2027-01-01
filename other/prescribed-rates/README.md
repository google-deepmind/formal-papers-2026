# Formalization of `prescribed-rates`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

**Three distances at prescribed rates**, version 1, December 2026.
[Paper](https://github.com/flyryan/three-body-lean/blob/1c65639f008828c8a077965c2f5f243549a3af19/papers/PrescribedRates/v1/PrescribedRates-v1.pdf) · [Versioned release and checksums](https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1).

Ryan Duff directed the research and requested validation. OpenAI Codex agents
developed the arguments, wrote and checked the Lean proofs, drafted the paper
and prepared this submission. The mathematical interpretation remains open to
independent review. No human peer review, priority or endorsement is claimed.

Requested credit is “Ryan Duff (research direction), *Three distances at prescribed
rates*, v1 (2026).” The paper and its LaTeX source are offered under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) where rights apply,
without warranties ([section 5](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5)).
The Lean code and documentation in this package are contributed under
[Apache 2.0](LICENSE).

Ten modules adapt the distance proofs from the same project's
[Lean 4.36 companion](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c446c2d4e28ebf8ebe8129b9c0656002/papers/prescribed/Separated.lean). Changes include splitting the file,
porting to Lean 4.37, adjusting imports and namespaces and documenting the definitions.
Three new modules state the results in length derivatives, prove the signed
coefficient in (2) and check the examples. The earlier
[uniform fifth-order bound](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialSideFive.lean#L37) and
[fixed pair of launches](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialSideSharp.lean#L48) are credited in the paper.
This package has no build dependency on that repository.

## Main results

Fix three positive labelled masses, a positive gravitational constant and three
distinct positions in Euclidean three-space. Prescribe the rates of the three
distances in physical time. How many derivatives at zero determine the entire
distance histories?

| Initial positions | Distance rates | Least sufficient order |
| --- | --- | ---: |
| Collinear | Any compatible rates | 2 |
| Nonequilateral triangle | Any | 3 |
| Equilateral triangle | At least two unequal | 4 |
| Equilateral triangle | All equal | 5 |

Start at [Main.lean](Papers/PrescribedRates/Main.lean) in `Papers.PrescribedRates`.

* `feasible` proves that `Compatible` is exactly realizability by a maximal motion.
  For cyclic edges $X,Y,Z$ write $H$ for the three initial lengths multiplied
  by their respective rates. Whenever $Y=\tau X$, the required relation is
  $\tau H_Z=(1+\tau)(\tau H_X+H_Y)$. Off the line this imposes no restriction.
* `comparison` allows the second motion to start at **any** ordinary placement
  in the same system. Equality of the three labelled lengths and their
  derivatives through the tabulated order is equivalent to equality of the
  time intervals and all three lengths throughout, including binary encounters.
* `least` takes the minimum over the whole class realizing the prescribed data.
  An individual motion can be distinguishable earlier.
* `sharpness` fixes those positions and rates **before** constructing two
  witnesses. For every positive $d$ below half the shortest initial distance,
  both motions exist for all real time and every distance exceeds $d(1+|t|)$.
  They agree through one order less and differ at the indicated order.

## Paper to Lean

The middle column uses names relative to `Papers.PrescribedRates.Space.Sides`
except where an enclosing namespace is indicated explicitly.

| Paper | Declarations | Files |
| --- | --- | --- |
| §1, scalar equations and derivatives | `Same`, `Law`, `dynamics`, `second` | [Jets](Papers/PrescribedRates/Jets.lean), [Equations](Papers/PrescribedRates/Equations.lean), [Lengths](Papers/PrescribedRates/Lengths.lean) |
| §1, first difference (2) | `coefficient`, `hidden`, `compare_orders` | [Coefficient](Papers/PrescribedRates/Coefficient.lean), [Equations](Papers/PrescribedRates/Equations.lean) |
| §2, continuation and alignment | `Space.MaximalFlight`, `Space.Congruence.criterion` | [Motion](Papers/PrescribedRates/Motion.lean), [Frame](Papers/PrescribedRates/Frame.lean) |
| §2, equal rows and global comparison | `Direct.span_path`, `inputs`, `five`, `line`, `enough` | [History](Papers/PrescribedRates/History.lean), [Rates](Papers/PrescribedRates/Rates.lean) |
| §3, prescribed rates (3) and launches (4) | `Turn.Feasible`, `measured`, `Turn.alternatives`, `Scatter.flat`, `Scatter.triangular` | [Rates](Papers/PrescribedRates/Rates.lean), [Construction](Papers/PrescribedRates/Construction.lean) |
| §4, speed bound (5) and continuation | `Release.bounded_extension`, `Scatter.Swift.motion`, `Scatter.separated` | [Flow](Papers/PrescribedRates/Flow.lean), [Separation](Papers/PrescribedRates/Separation.lean), [Construction](Papers/PrescribedRates/Construction.lean) |
| §4, coordinate example and all four rows | `Example.fifth`, `Example.complete`, `Example.all_orders` | [Example](Papers/PrescribedRates/Example.lean) |

## Formalization Notes

* `Space.Physical` enforces the Newton equations and a single internal energy
  at ordinary times. Positions are continuous, the centre is differentiable
  and triple collision is excluded in the interval. At a binary encounter
  the third position is differentiable and the directed unit separation has
  a common two-sided limit of norm one.
* `Space.MaximalFlight` uses an open interval containing zero and the longest
  extension condition of §2. It includes local finiteness of encounters,
  arrival at the extrapolated centre at each finite end and infinite lifetime
  for nonzero internal angular momentum. General existence for arbitrary
  initial states is outside the theorem. The sharpness proof constructs
  its own global solutions. No energy or angular momentum is prescribed.
* `sample` uses successive derivatives of ordinary norms in the order AB, BC,
  CA. Positive initial lengths justify the change to squared lengths and
  division by lengths. `rates_iff` and `order_eq` transfer the radial products
  to the actual rates. The derivatives are taken near the ordinary launch,
  away from singularities. In (4) the code starts with unit scale and
  enlarges the difference of the velocities about their midpoint.
* Section 5 points to the original companion. Its unrelated conditional
  classification results are excluded from this package.

## Verification

Run these commands in this directory with the pinned toolchain.

```sh
lake exe cache get
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
lake env leanchecker --verbose --fresh Papers.PrescribedRates.Example
```

The audit builds the package, lints it and checks the module system and axioms.
The optional last command replays the example and all its transitive imports,
including the other twelve paper modules, in a fresh kernel environment.
