# Formalization of `EulerEjections`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

**A sharp free-time criterion for Euler ejections**, version 1, December 2026.
[Source paper](https://github.com/flyryan/three-body-lean/blob/00abdc9e562e88338ad99d4ce6254f8f7d09ad11/papers/EulerEjections/v1/EulerEjections-v1.pdf).

Ryan Duff directed the research, posed questions and requested validation.
OpenAI Codex agents developed the mathematical arguments, prepared the Lean proofs
and wrote the note. The result and its connection to the literature await independent
mathematical review. No priority claim or third-party endorsement is implied.

The source text is available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
where applicable, without warranties ([legal code, section 5](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5)).
Requested credit is “Ryan Duff (research direction), *A sharp free-time criterion for Euler ejections*, v1 (2026).”
This package and its documentation use [Apache 2.0](LICENSE).

This is an AI-generated Lean 4 formalization developed alongside the paper. Fourteen
modules adapt the Euler proofs from [flyryan/three-body-lean at aec71ef](https://github.com/flyryan/three-body-lean/tree/aec71ef47cbd213332810d35cd7bdab8b07eafe2).
Changes include namespace and import adjustments, explicit definitions, proof
maintenance and documentation. Two new modules combine the physical results and
give concrete tests. The source paper is kept outside this package.

## Main Results

In a center-of-mass frame three positive masses leave total collision on an expanding
collinear central configuration. At energy $h\ge0$ they minimize the time-penalized
action over all finite-action competitors between the same endpoints with arbitrary
positive duration precisely when $8L\le9U$. The coefficients are the total interaction
weight and its second moment in the normalized Euler frame. When the inequality
fails, a path of the same duration already costs less.

All names below are relative to `Papers.EulerEjections`.

| Paper | Checked declarations | Modules |
| --- | --- | --- |
| §1, Theorem 1 | `all_masses`, `Gaps.all_energies`, `same_duration` | [Main](Papers/EulerEjections/Main.lean), [Clock](Papers/EulerEjections/Clock.lean) |
| §1, competitors | `Gaps.Admissible`, `Gaps.Least`, `Gaps.least_iff` | [Physical](Papers/EulerEjections/Physical.lean) |
| §2, masses and frame | `Masses.exists_euler`, `Masses.inertia`, `Gaps.isometry`, `Gaps.potential_eq` | [Masses](Papers/EulerEjections/Masses.lean), [Coordinates](Papers/EulerEjections/Coordinates.lean) |
| §2, dynamics | `Masses.newton`, `Clock.ray`, `Clock.reaches`, `parabolic` | [Newton](Papers/EulerEjections/Newton.lean), [Clock](Papers/EulerEjections/Clock.lean), [Parabolic](Papers/EulerEjections/Parabolic.lean) |
| §2, Corollary 2 | `Outer.sharp`, `critical`, `subcritical` | [Symmetric](Papers/EulerEjections/Symmetric.lean), [Examples](Papers/EulerEjections/Examples.lean) |
| §3, calibration | `Euler.calibrate`, `Euler.lower_bound`, `Euler.axis_attains`, `Euler.minimizes` | [Model](Papers/EulerEjections/Model.lean), [Action](Papers/EulerEjections/Action.lean), [Orbit](Papers/EulerEjections/Orbit.lean) |
| §4, strict competitor | `test_exists`, `Ray.strong_window`, `Euler.loss`, `Euler.destabilize`, `Euler.minimizes_iff` | [Hardy](Papers/EulerEjections/Hardy.lean), [Window](Papers/EulerEjections/Window.lean), [Loss](Papers/EulerEjections/Loss.lean), [Necessity](Papers/EulerEjections/Necessity.lean) |

## Formalization Notes

* The two coordinates are adjacent displacement vectors. In the physical statements their
  velocities are specified almost everywhere. Absolute continuity, interval integrability
  and positive separations almost everywhere are explicit. No value assigned by Lean to
  division by zero contributes on a set of positive measure.
* The reference starts at collision. The proof derives integrability there and uses no
  endpoint acceleration. It gives no rule selecting an outgoing motion from an incoming one.
* The hypotheses on the ambient real inner product space include an orthogonal unit pair.
  This supplies the transverse variation in dimensions at least two. The lower bound
  alone only needs the direction of the ray. The concrete tests use the two coordinate
  vectors in the Euclidean plane and positive energy, duration and gravity all equal to one.
* The comparison holds for every balanced frame. An existence proof selects one for
  each ordered positive mass triple. No uniqueness of the balance polynomial root is needed.
  The physical quantifiers and the transfer of the strict inequality are in Main.
* The fixed weight 3/4 is verified directly. Its optimization in the paper explains the choice.
  The context paragraph and bibliography are historical discussion. The proof uses no
  external dynamical theorem or numerical estimate.

## Verification

Use the pinned Lean toolchain and run these commands in this directory.

```sh
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build Papers.EulerEjections
lake exe module-system Papers.EulerEjections
lake exe axioms --root Papers
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root . --audit-package
```
