# Formalization of `arxiv:2611.22290`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** A Little Advice Suffices: Diffie-Hellman Is as Hard as Discrete Logarithm
- **Author:** Yuwen Zhou
- **Source:** <https://arxiv.org/abs/2611.22290v1>
- **License:** Original paper copyright (c) 2026 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties. This Lean 4 formalization is an adapted work licensed under `Apache-2.0`; mathematical statements and proofs are translated and formalized in Lean 4, and no endorsement by the original author is implied.

## Scope

This is a **partial formalization** covering the algebraic reduction and its conditional consequences:

- **Formalized in full:** Black-box field arithmetic from a Diffie–Hellman oracle (`lem:dh-bbf`), Hidden Pohlig–Hellman algorithm in abelian $q$-groups (`lem:ph`), Sylow CRT and Maurer's genus-2 Jacobian reduction (`thm:main` / Theorem 1), conditional smooth-curve and density consequences (`prop:goodcurve`, `lem:density`), imperfect-oracle amplification and expected-time bound (`cor:imperfect`), composite-order CRT reduction (`thm:char`), black-box field corollary (`cor:bbf`), and non-degenerate joint witnesses (`NonVacuity.lean`).
- **Parameterized as explicit hypotheses:** The external analytic number theory and algebraic geometry inputs (`thm:smooth`, `thm:lpp`, and the unrefereed 2026 preprint `thm:qrh` on the zero-free strip $\operatorname{Re} s > 7/8$) are not formalized from first principles and are instead represented via explicit hypothesis predicates (`HasSmoothGenus2Curve`, `Genus2CurveData`).

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Lemma 2 (`lem:dh-bbf`) | `Papers.arxiv_2611_22290.lem_dh_bbf` | [`BlackBoxField.lean`](Papers/arxiv_2611_22290/BlackBoxField.lean) |
| Hidden Pohlig–Hellman (`lem:ph`) | `Papers.arxiv_2611_22290.lem_ph` | [`HiddenPohligHellman.lean`](Papers/arxiv_2611_22290/HiddenPohligHellman.lean) |
| Theorem 1 (`thm:main`) | `Papers.arxiv_2611_22290.thm_main` | [`MaurerReduction.lean`](Papers/arxiv_2611_22290/MaurerReduction.lean) |
| Proposition (`prop:goodcurve`) | `Papers.arxiv_2611_22290.prop_goodcurve_of_smooth` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Lemma (`lem:density`) | `Papers.arxiv_2611_22290.lem_density_of_smooth` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Corollary (`cor:imperfect`) | `Papers.arxiv_2611_22290.cor_imperfect` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Theorem (`thm:char`) | `Papers.arxiv_2611_22290.thm_char_crt` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Corollary (`cor:bbf`) | `Papers.arxiv_2611_22290.cor_bbf` | [`Consequences.lean`](Papers/arxiv_2611_22290/Consequences.lean) |
| Joint non-vacuity witnesses | `Papers.arxiv_2611_22290.witnessCurve5` | [`NonVacuity.lean`](Papers/arxiv_2611_22290/NonVacuity.lean) |

## Formalization Notes

- **Genus-2 Jacobian interface:** `Genus2CurveData p` packages the quintic $f \in \mathbb{F}_p[X]$, its 4-generator Jacobian basis $(B_1, \dots, B_4)$ with order chain $n_1 \mid n_2 \mid n_3 \mid n_4$, quadratic non-residue $\xi$, Mumford embedding, and Weil-bound shift density $\ge p/3$ for $p \ge 150$.
- **Unrefereed preprint input:** In accordance with project guidelines, `[OAI26]` (`thm:qrh`) is treated as an explicit hypothesis rather than an axiom.
