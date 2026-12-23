# Formalization of arXiv:2612.15830 — *The real roots of the Rudin–Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`, no custom axioms) of Joaquim Manji-Jung, *The real roots of the Rudin–Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France*, [arXiv:2612.15830](https://arxiv.org/abs/2612.15830) (`arXiv:2612.15830v1`), built on `Mathlib` (`lake build`).

**Scope**: the definitions of Section 1 (the Golay–Rudin–Shapiro sequence, the binary weight, the weight polynomials `P_n`, `A(n)`, `b(n)`, `L`, `R`, `q`, `K`), the recurrence (1), Theorem 1 in full (simplicity of all real roots, their number `A(n)`, and the complete location table for `n ≥ 2`), Lemma 2, Lemma 3 and Lemma 6, and the conjecture of Doche and Mendès France as stated in the abstract (the number of real roots of `P_n` equals the number of zeros of the Chebyshev polynomial `S_n` in `(-√2, √2)`), including a proof that this zero count is `A(n)`. Lemmas 4 and 5 and the phase formula (2) are replaced by a different phase function on `(L, R)` (see `## Formalization Notes`). Remark 7 (numerical checks) is outside the scope.

## Source & Attribution

- **Title**: *The real roots of the Rudin–Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France*
- **Author**: Joaquim Manji-Jung
- **Copyright**: Copyright © 2026 Joaquim Manji-Jung (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2612.15830](https://arxiv.org/abs/2612.15830) (`arXiv:2612.15830v1`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of CC BY 4.0 (see the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Module Map

| Module | Paper section | Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2612_15830.Defs` | Sec. 1 | `grs`, `wt`, `P`, `PR`, `b`, `A`, `L`, `R`, `q`, `K`, `qInt`; `P_zero`, `P_one`, recurrence (1) `P_rec` |
| `Papers.arxiv_2612_15830.Chebyshev` | Sec. 2 | Lemma 2 (`lemma2`), Lemma 3 (`lemma3`) |
| `Papers.arxiv_2612_15830.Common` | — | Generic tools: simple roots through a parametrization, counting zeros of `sin ∘ f` |
| `Papers.arxiv_2612_15830.Phase` | Sec. 3 | Phase `Ψ_n` on `(L, R)`; root counts on `(L, -1)`, at `-1`, on `(-1, R)`; simplicity there |
| `Papers.arxiv_2612_15830.Positive` | Sec. 4 | Lemma 6 (`lemma6`, `lemma6_odd`, `lemma6_even`, `lemma6_simple`) |
| `Papers.arxiv_2612_15830.Main` | Sec. 1, 5 | Theorem 1 (`theorem1`, `theorem1_table`) and non-vacuity examples |
| `Papers.arxiv_2612_15830.Conjecture` | Abstract | Zeros of `S_n` in `(-√2, √2)` (`hasCount_S_roots`) and the conjecture (`doche_mendesFrance`) |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2612.15830v1`) | Lean declaration | Faithful? / notes |
| :--- | :--- | :--- |
| GRS sequence, binary weight, `P_n(y) = ∑_{0≤j<2^n} GRS(j) y^{wt(j)}` (Sec. 1) | `grs`, `pairs11`, `wt`, `P` (over `ℤ`), `PR` (over `ℝ`) | Yes; `GRS(j) = (-1)^e`, `e` = number of (overlapping) blocks `11` in binary `j` |
| `P_0 = 1`, `P_1 = 1 + y` and recurrence (1) | `P_zero`, `P_one`, `P_rec` | Yes; proved from the definition (not assumed) |
| `A(n) = 2b(n) + (n mod 2)`, `b(n) = ⌊n/2⌋ - ⌊(n+1)/4⌋`, `L`, `R` | `A`, `b`, `L`, `R` | Yes |
| Theorem 1, first sentence (all `n ≥ 0`: real roots simple, number `A(n)`) | `theorem1` | Yes; number stated both as a set count (`HasCount`) and as `(PR n).roots.card` |
| Theorem 1, table (`n ≥ 2`, `q = (n+3)/4`, `K = ⌈q⌉ - 1`, `[·]`) | `theorem1_table`, `q`, `K`, `qInt`, `iverson` | Yes; all six rows |
| Lemma 2 (`P_n(y) = t^n (S_n(x) - t S_{n-1}(x))` for `y < 0`) | `lemma2` | Yes; `S` is Mathlib's `Polynomial.Chebyshev.S` (`S_{-1} = 0`, `S_0 = 1`) |
| Lemma 3 (no root in `(-∞, L] ∪ [R, 0]` for `n ≥ 1`) | `lemma3` | Yes; proof via `S_k(x) - S_{k-1}(x) ≥ 1` for `x ≥ 2` instead of `cosh`/`sinh` |
| Eq. (2) and Lemmas 4–5 (phases `Φ_1`, `Φ_2`, `β_1`, `β_2`) | replaced by `eval_yP_mul_sin`, `Psi_strictMonoOn`, `Psi_strictAntiOn`, `encard_roots_Ioo_L_neg_one`, `isRoot_neg_one_iff`, `encard_roots_Ioo_neg_one_R`, `derivative_eval_ne_zero_of_mem_Ioo` | Not formalized as stated; their role in the proof of Theorem 1 is played by a different phase (see Notes) |
| Lemma 6 (`y > 0`: one simple root if `n ≥ 2` even, none if `n` odd) | `lemma6` (`lemma6_even`, `lemma6_simple`, `lemma6_odd`) | Yes; proof via a different parametrization (see Notes) |
| Proof of Theorem 1 (Sec. 5), case analysis `n = 4m + r` | `total_eq_A`, `K_eq`, `b_eq`, `qInt_iff` | Yes |
| Remark 7 (numerical / Sturm-sequence checks for `1 ≤ n ≤ 300`) | — | Computational remark; not formalized |
| Abstract: conjecture of Doche and Mendès France (number of real roots of `P_n` = number of zeros of `S_n` in `(-√2, √2)`) | `doche_mendesFrance` | Yes; combines `theorem1` with `hasCount_S_roots` |
| Sec. 1: `A(n)` is the closed form of OEIS A285869 (zeros of `S_n` in `(-√2, √2)`) | `hasCount_S_roots` | The paper cites OEIS for this; here it is proved (via `S_n(2cos θ) sin θ = sin((n+1)θ)`) |

Non-vacuity / sanity checks (in `Main`): `GRS(3) = -1` (by `decide`), `P_2 = 1 + 2y - y²`, `P_5` has exactly three real roots, and the positive root for `n = 2` exists.

## Formalization Notes

1. **Counting convention.** "The number of roots of `P_n` in `S` is `c`" is formalized as `HasCount {y | y ∈ S ∧ (PR n).IsRoot y} c`, i.e. the set is finite with `encard` equal to the natural number `c` (`c : ℤ`, the integer expressions `K - 1 + [q ∈ ℤ]` etc. are shown to be these natural numbers). Simplicity is `rootMultiplicity = 1`; `theorem1` additionally gives `(PR n).roots.card = A(n)`.
2. **Phase on `(L, R)` (replaces Eq. (2), Lemma 4, Lemma 5).** Instead of the two branches `θ ↦ t_{1,2}` and the phases `Φ_1`, `Φ_2`, the formalization parametrizes `(L, R)` by the single strictly monotone map `y(φ) = -3 - 2√2 cos φ`, `φ ∈ (0, π)`, and proves `P_n(y(φ)) sin φ = √2^n ρ(φ)^{n+2} sin Ψ_n(φ)` with `Ψ_n(φ) = φ - (n+2) arctan(sin φ / (√2 + cos φ))` and `ρ(φ) = √(3 + 2√2 cos φ) > 0` (`eval_yP_mul_sin`). `Ψ_n` is strictly decreasing then strictly increasing around an explicit turning point `φ* = arccos((1-n)/(n√2))`, with `Ψ_n(0) = 0`, `Ψ_n(3π/4) = (1-n)π/4` (`y = -1`) and `Ψ_n(π) = π`. Counting multiples of `π` on each monotone piece gives the same counts as the paper (`K - 1 + [q ∈ ℤ]` on `(L, -1)`, `[q ∈ ℤ]` at `-1`, `K` on `(-1, R)`), and `Ψ_n' ≠ 0` at the zeros gives simplicity. The paper's statements of Lemmas 4–5 (monotonicity / concavity of `β_1`, `β_2`, `Φ_1`, `Φ_2`) are therefore not formalized themselves.
3. **Lemma 6 proof route.** For `y > 0` the formalization uses the parametrization `y = (√2 (v² + 1) - 3v)/v`, `v ∈ (0, 1/√2)` (a closed form of `P_n` along a conic), instead of `ρ = ρ_1 ∈ (1, 2)` and the logarithmic function `g`; the statement proved is the paper's Lemma 6.
4. **Lemma 3 proof route.** The paper's proof uses `x = 2 cosh η`; the formalization instead uses the elementary bounds `S_k(x) - S_{k-1}(x) ≥ 1`, `S_{k-1}(x) ≥ 0` for `x ≥ 2`. The statement is unchanged.
5. **Range of `n`.** The intermediate counting results (`encard_roots_Ioo_L_neg_one`, `encard_roots_Ioo_neg_one_R`, `hasCount_pos`, …) hold for `n ≥ 1`; `theorem1_table` is stated for `n ≥ 2` exactly as in the paper.
6. **Totalizations.** `x = (1 - y)/√(-2y)` in Lemma 2 is only used under `y < 0` (so `√(-2y) > 0`); `q = (n+3)/4` is a rational number and `K = ⌈q⌉ - 1`, `[q ∈ ℤ]` are defined literally.
7. **The OEIS identification.** The paper takes `A(n) = 2b(n) + (n mod 2)` as the closed form of OEIS A285869 without proof; `hasCount_S_roots` proves that `S_n` has exactly `A(n)` zeros in `(-√2, √2)` (they are `2cos θ` with `(n+1)θ ∈ πℤ`, `θ ∈ (π/4, 3π/4)`), so the conjecture is proved without relying on OEIS.
8. **Source discrepancies.** None found.