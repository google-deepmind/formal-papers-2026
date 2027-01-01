# A Sharp Noise Window for Polar Filtering

> This formalization covers the five-page manuscript dated 28 December 2026, pinned in [`formalization.yaml`](formalization.yaml). All section and theorem numbers refer to that version.

For a fixed design, each of three prediction rules may choose one scalar to minimize expected loss. Polar filtering wins strictly between two noise levels. The upper endpoint is at least nine times the lower endpoint. Equicorrelated unit inputs attain the interval $(1/3,3)$ in every dimension $T\geq 3$.

## Source & Attribution

Samuil Petkov, [*A Sharp Noise Window for Polar Filtering*](https://github.com/SamPetkov/polar-noise-window/blob/f06f1b53e7cf86419853ef92a98382425479cbe9/paper/main.pdf), [Hexagon 2612.10473v1](https://hexagonmath.org/2612.10473v1), 28 December 2026. The [archived TeX and bibliography](https://hexagonmath.org/src/2612.10473v1) match the pinned companion. The [author's license notice](https://github.com/SamPetkov/polar-noise-window/blob/f06f1b53e7cf86419853ef92a98382425479cbe9/README.md#licenses) specifies [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript, with the [standard disclaimer of warranties](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5).

The package adapts Samuil Petkov's [five Lean files](https://github.com/SamPetkov/polar-noise-window/tree/f06f1b53e7cf86419853ef92a98382425479cbe9/lean) directly. The author released the companion code under [Apache 2.0](https://github.com/SamPetkov/polar-noise-window/blob/f06f1b53e7cf86419853ef92a98382425479cbe9/LICENSE). This package and its documentation use [Apache 2.0](LICENSE).

AI assistants contributed to the analysis, drafting and original proofs. OpenAI Codex prepared the port and the concrete noise examples. It changes imports, namespaces, module boundaries, visibility and documentation. The package uses the repository's axiom audit in place of inline diagnostic commands.

## Reading the proofs

All declarations below are relative to `Papers.other_polar_noise_window`. In the filter names, `ta` denotes summation, `tsv` polar filtering, and `jls` least squares. The lower threshold is `Risk.nuTsvJls` and the upper threshold is `Risk.nuTaTsv`.

| Manuscript | Lean file | Declarations |
| --- | --- | --- |
| §2, experiments and §3, common loss | [Law](Papers/other_polar_noise_window/Law.lean) | `Law.weightRisk_eq_spectralRisk`, `Law.input_covariance`, `Law.inputRisk_eq_spectralRisk` |
| Theorem 2.1, strict comparison and equality | [Spectrum](Papers/other_polar_noise_window/Spectrum.lean) | `Spectrum.weight_window`, `Spectrum.input_window`, `Spectrum.window`, `Spectrum.nine_iff_balanced`, `Spectrum.balanced` |
| §3, optimal multipliers and crossovers | [Risk](Papers/other_polar_noise_window/Risk.lean) | `Risk.four_regime_risk_bridge`, `Risk.exists_nu_tsv_beats_both` |
| §§3–4, cubic excesses and equality | [Moments](Papers/other_polar_noise_window/Moments.lean) | `SpectralTight.master_cubic_identity`, `SpectralTight.uv_lower_bound`, `SpectralTight.uv_eq_iff`, `SpectralTight.Unweighted.unweighted_spectral_theorem` |
| §4, sharpness and midpoint | [Realization](Papers/other_polar_noise_window/Realization.lean) | `Realization.critical_realization`, `Realization.sharp_endpoints`, `Realization.midpoint`, `Realization.realized_window` |
| §5, unconstrained optimum | [Law](Papers/other_polar_noise_window/Law.lean), [Realization](Papers/other_polar_noise_window/Realization.lean) | `Law.wiener_decomposition`, `Law.wiener_optimal`, `Law.wiener_attains`, `Realization.wiener_match` |
| Corollary 6.1 and the Hellinger comparison | [Divergence](Papers/other_polar_noise_window/Divergence.lean) | `Divergence.shifted_product`, `Divergence.sum_product_bounds`, `Divergence.deficit_gt_twice_one_sub_affinity` |

## Concrete noise laws

For each $T \ge 3$ and $\nu>0$, the same sharp design works in both experiments. The examples below prove the moment assumptions directly. Both risk reductions now use `Risk.spectralRisk`.

- [Map noise](Papers/other_polar_noise_window/WeightWitness.lean). A fair sign multiplies $\sqrt{\nu} I$. The two matrices have mean zero and the same Gram matrix $\nu I$. `WeightWitness.sharp` gives the strict interval and the equality at its midpoint. In `WeightWitness.conditional`, a second fair coin chooses the exceptional spectral index before the noise is drawn.
- [Input noise](Papers/other_polar_noise_window/InputWitness.lean). Choose a coordinate uniformly and a sign with equal probabilities. Repeat that signed coordinate vector, scaled by $\sqrt{\nu}$, in every column. Each column has second moment $(\nu/T)I$. `InputWitness.realized_input_window` applies even though all columns coincide.

## Formalization Notes

- **Design.** The thin singular value decomposition is data, as in §2. The hypotheses fix orthonormal targets, positive spectral values, trace $T$ and a nonidentity input Gram matrix. `Spectrum.gram_hypotheses` deduces normalization and nonconstancy. A nonconstant spectrum implies the index set is nonempty.
- **Expectations.** `Law.HasMean` includes entrywise integrability. `Law.affine_noise` proves integrability of the squared loss. The input experiment assumes the prescribed second moments column by column and allows dependence across columns.
- **Optimality.** `Spectrum.minimum` records attainment, the lower bound for all multipliers and uniqueness. `Spectrum.window` compares the optimal polar rule with every competing multiplier. Strict moment inequalities justify division by the expressions in both endpoints. Equality requires the smaller level $1/a$ to occur $a$ times as often as $a$.
- **Sharpness.** `Realization.critical_realization` constructs matrices explicitly. The end-to-end noisy example in `Realization.realized_window` is for map noise. The input-noise result appears in the general theorem. The two experiments quantify over supplied laws with the requisite moments.
- **Free gains and probabilities.** The optimal gain is unique on the observed eigenvalues. In §6 the second distribution is called `q` in Lean. Strict positivity of both distributions makes the reciprocal of the square-root ratio equal to the reverse square-root ratio.
- The introduction and the discussion of model merging supply motivation. The results here concern average squared error on the given design. The supplied conditional-law lemmas are additional specializations outside the two numbered results.

## Reproducing the checks

This port targets Lean 4.37.0 and [PaperLib v4.37.0](https://github.com/google-deepmind/formal-papers/releases/tag/v4.37.0). The [manifest](lake-manifest.json) pins the dependency revisions. Run from this directory with the matching prebuilt caches available.

```sh
lake exe cache get
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```

The [original verification logs](https://github.com/SamPetkov/polar-noise-window/tree/f06f1b53e7cf86419853ef92a98382425479cbe9/checks) cover the companion on Lean 4.37.1. The port requires a fresh build, lint, module-system and axiom audit on its own pins.
