# Formalization of `arxiv:2612.18460`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaodong Zhuang, *On the Upper Bounds of Lehmer Number's Prime
Factors*, `arXiv:2612.18460v1`. A Lehmer number is a composite `n` with `φ(n) ∣ n - 1`;
Lehmer's totient conjecture says that none exists. Writing a Lehmer number as
`n = p₁ p₂ ⋯ p_k` with primes `p₁ < ⋯ < p_k`, the paper proves explicit upper bounds for
`p₁` (Sections 2–3), `p₂` and `p₃` (Section 4) and `p_k` (Sections 5–6) in terms of `k`,
`u = (n - 1) / φ(n)`, `n` and `Q = p₁ ⋯ p_{k-1}`. All of these bounds are formalized.

## Source & Attribution

- **Title**: *On the Upper Bounds of Lehmer Number's Prime Factors*
- **Author(s)**: Xiaodong Zhuang
- **Copyright**: Copyright © 2026 Xiaodong Zhuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.18460 (`arXiv:2612.18460v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Equation (7): `p₁ < 1 + k / log 2` | `Papers.arxiv_2612_18460.IsLehmerNumber.eq7` |
| Equation (10): `p₁ < 2k/3 + 3` | `Papers.arxiv_2612_18460.IsLehmerNumber.eq10` |
| Equation (12): `p₂ < 18k/7 + 3/7` | `Papers.arxiv_2612_18460.IsLehmerNumber.eq12` |
| Equation (14): `p₃ < 450k/31 - 807/31` | `Papers.arxiv_2612_18460.IsLehmerNumber.eq14` |
| Equation (15): `p_k < Q/2` | `Papers.arxiv_2612_18460.IsLehmerNumber.eq15` |
| Equation (17): `p_k ≤ (Q + 2)/3` | `Papers.arxiv_2612_18460.IsLehmerNumber.eq17` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_18460/Defs.lean` | Lehmer numbers, sorted prime factorizations, `u`, `r`, `Q`, `D` |
| `Papers/arxiv_2612_18460/Basic.lean` | Section 2 preliminaries: squarefreeness, `φ(n) = ∏ (pᵢ - 1)`, Equations (1) and (2), `u ≥ 2`, `k ≥ 2`, odd prime factors |
| `Papers/arxiv_2612_18460/Analytic.lean` | Real-analysis estimates for `r`: product form (3), `ln (1 + x) ≤ x`, the integral comparison of Fig. 1, the Lemma (6) |
| `Papers/arxiv_2612_18460/Main.lean` | Sections 2–4: Equations (3)–(14) and the Remark after (10), under the hypotheses `RatioBound`, then specialised to Lehmer numbers; non-vacuity witness for `RatioBound` |
| `Papers/arxiv_2612_18460/LargestPrime.lean` | Sections 5–6: the Lemma of Section 5, `rᵢ ≥ 2`, the square-root bounds, Equations (15)–(17) |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_18460`. The paper's prime factors
`p₁, …, p_k` are `p 0, …, p (k - 1)` in Lean (see Formalization Notes). The source is a
PDF-only submission; the numbers below are the paper's printed equation numbers. The paper
has two unnumbered lemmas, called "Lemma (Section 2)" and "Lemma (Section 5)" here.

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 2, definition of a Lehmer number | `IsLehmerNumber` | Yes: `1 < n`, `n` not prime, `φ(n) ∣ n - 1`. |
| Section 2, `n = p₁ p₂ ⋯ p_k`, `p₁ < ⋯ < p_k` | `IsSortedPrimeFactorization` | Yes. |
| Section 2, "a Lehmer number is squarefree" (cited from [1]) | `IsLehmerNumber.squarefree`, `exists_isSortedPrimeFactorization` | Proved, not assumed. |
| Section 2, `φ(n) = (p₁ - 1) ⋯ (p_k - 1)` | `IsSortedPrimeFactorization.totient_eq` | Yes. |
| Equation (1) | `IsLehmerNumber.prod_sub_one_eq` | Yes, with `u = lehmerQuotient n = (n - 1) / φ(n)`. |
| Section 2, `r` | `ratio` | `r` as a real number. |
| Equation (2): `r > u` | `IsLehmerNumber.lehmerQuotient_lt_ratio` | Yes. |
| Equation (3): `r = ∏ (1 + 1/(pᵢ - 1)) < (1 + 1/(p₁ - 1))^k` | `ratio_eq_prod`, `RatioBound.ratio_lt_pow`, `IsLehmerNumber.ratio_lt_pow` | Yes. |
| Section 2, `(1 + 1/(p₁ - 1))^k > u` | `RatioBound.lt_pow` | Yes. |
| Equation (4) | `RatioBound.lt_one_add_one_div_rpow`, `IsLehmerNumber.eq4` | Yes; `u^{1/k}` is `Real.rpow`. |
| Section 2, `u ≥ 2` | `IsLehmerNumber.two_le_lehmerQuotient` | Yes; different proof (see Notes). |
| Equation (5) | `RatioBound.lt_one_add_one_div_two_rpow`, `IsLehmerNumber.eq5` | Yes. |
| Lemma (Section 2) = Equation (6): `2^{1/k} - 1 > (log 2)/k` | `log_two_div_lt_two_rpow_sub_one` | Yes, for every integer `k ≥ 1`. |
| Equation (7) | `RatioBound.lt_one_add_div_log_two`, `IsLehmerNumber.eq7` | Yes. |
| Section 3, `pᵢ ≥ p₁ + 2(i - 1)` | `add_two_mul_le`, `RatioBound.add_two_mul_le`, `IsLehmerNumber.add_two_mul_le` | Yes (`p i ≥ p 0 + 2i` with `0`-based `i`). |
| Section 3, `∑ ln (1 + 1/(p₁ + 2i - 3)) ≥ ln r` and `∑ 1/(p₁ + 2i - 3) ≥ ln r` | `log_ratio_le_sum` | Combined into one statement, for any sequence with steps `≥ 2`. |
| Equation (8) | `RatioBound.log_lt_sum`, `IsLehmerNumber.eq8` | Yes; the summation index is `j = i - 1`. |
| Section 3, Fig. 1 integral comparison `∑ 1/(p₁ + 2i - 3) < ½ ln (1 + 2k/(p₁ - 3))` (case `p₁ > 3`) | `sum_lt_half_log` | Yes; the integral is replaced by `2/x < ln x - ln (x - 2)` (`two_div_lt_log_sub_log`) and telescoping. |
| Equation (9) | `RatioBound.lt_two_mul_div_sq_sub_one_add_three`, `IsLehmerNumber.eq9` | Yes, including the case `p₁ = 3`. |
| Equation (10) | `RatioBound.lt_two_mul_div_three_add_three`, `IsLehmerNumber.eq10` | Yes. |
| Remark after (10): (10) is stronger than (7) for `k ≥ 7` | `two_mul_div_three_add_three_lt` | Proved for all `k ≥ 3`, which includes `k ≥ 7`. |
| Section 4, `1 + 1/(p₁ - 1) ≤ 3/2` | `RatioBound.first_factor_le` | Yes. |
| Section 4, splitting `r = (1 + 1/(p₁ - 1)) ∏_{i ≥ 2} (1 + 1/(pᵢ - 1))` | `ratio_add` | Yes, for a general split point. |
| Section 4, the chain from `r ≤ (3/2) ∏_{i≥2} …` to `1 + (2k - 2)/(p₂ - 3) > (4/9) u²` | `div_lt_of_lt_mul`, `lt_of_lt_ratio` | Same estimates as Section 3 applied to `p₂, p₃, …` with `v = u/(3/2)`. |
| Equation (11) | `RatioBound.p1_lt`, `IsLehmerNumber.eq11` | Yes. |
| Equation (12) | `RatioBound.p1_lt_linear`, `IsLehmerNumber.eq12` | Yes. |
| Equation (13) | `RatioBound.p2_lt`, `IsLehmerNumber.eq13` | **Corrected coefficient** `64/225` instead of the printed `8/15` (see Notes); requires `k ≥ 3`. |
| Equation (14) | `RatioBound.p2_lt_linear`, `IsLehmerNumber.eq14` | Yes; requires `k ≥ 3` (so that `p₃` exists). |
| Lemma (Section 5): `(pᵢ - 1) ∣ (n/pᵢ - 1)` | `IsLehmerNumber.sub_one_dvd_div_sub_one` | Yes, for every prime factor `q` of `n`. |
| Section 5, `rᵢ = (n/pᵢ - 1)/(pᵢ - 1) ≥ 2` | `IsLehmerNumber.two_le_div_sub_one` | Yes. |
| Section 5, `n/pᵢ - 1 ≥ 2(pᵢ - 1)` | `IsLehmerNumber.two_mul_sub_one_le` | Yes. |
| Section 5, `2pᵢ² - pᵢ - n ≤ 0` | `IsLehmerNumber.two_mul_sq_sub_sub_nonpos` | Yes. |
| Section 5, `pᵢ ≤ (1 + √(1 + 8n))/4` | `IsLehmerNumber.le_one_add_sqrt_div_four` | Yes. |
| Section 5, `p_k ≤ (1 + √(1 + 8n))/4 = 1/4 + √(1/16 + n/2)` | `IsLehmerNumber.le_quarter_add_sqrt`, `one_add_sqrt_div_four_eq` | Yes. |
| Section 5, "the right side is less than `√(n/2) + 1`", hence `p_k < √(n/2) + 1` | `quarter_add_sqrt_lt`, `IsLehmerNumber.lt_sqrt_half_add_one` | Yes. |
| Section 5, `p_k ≤ √(n/2)` | `IsLehmerNumber.lt_sqrt_half` | Proved (strictly) via (17); the paper's step is invalid (see Notes). |
| Equation (15) | `IsLehmerNumber.eq15` | Proved via (17) (see Notes). |
| Section 6, `D`, `Q` | `headTotient`, `headProd` | Yes. |
| Section 6, `n = Q p_k` and `φ(n) = D(p_k - 1)` | `IsLehmerNumber.headProd_mul`, `IsLehmerNumber.totient_eq_headTotient_mul` | Yes. |
| Section 6, `Q p_k - 1 = uD(p_k - 1)` | `IsLehmerNumber.headProd_mul_sub_one_eq`, `IsLehmerNumber.cast_headProd_mul_sub_one_eq` | Yes (in `ℕ` and in any commutative ring). |
| Section 6, `(uD - Q) p_k = uD - 1` | `IsLehmerNumber.sub_mul_eq` | Yes (in `ℝ`). |
| Equation (16) | `IsLehmerNumber.eq16` | Yes, with `m = uD - Q` in `ℝ`. |
| Section 6, `m > 1` | `IsLehmerNumber.one_lt_sub` | Yes; different argument (see Notes). |
| Section 6, `D` even, `Q` odd, `m` odd, `m ≥ 3` | `IsLehmerNumber.two_dvd_headTotient`, `IsLehmerNumber.odd_headProd`, `IsLehmerNumber.odd_sub_and_three_le` | Yes. |
| Equation (17) | `IsLehmerNumber.eq17` | Yes (both the inequality and the final identity). |

## Formalization Notes

- **Indexing.** Primes are stored as `p : ℕ → ℕ` indexed from `0`; the paper's `pᵢ` is
  `p (i - 1)`, so `p₁, p₂, p₃, p_k` are `p 0, p 1, p 2, p (k - 1)`. Only the values
  `p 0, …, p (k - 1)` matter.
- **`RatioBound`.** Sections 2–4 use only `k ≥ 2`, `p₁ ≥ 3`, `pᵢ₊₁ ≥ pᵢ + 2`, `u ≥ 2` and
  `u < r`. The structure `RatioBound k p u` records exactly these, each estimate is proved
  under it, and `IsLehmerNumber.ratioBound` shows that every Lehmer number satisfies it. The
  `IsLehmerNumber.eqN` theorems are the paper's statements for Lehmer numbers.
- **Cited facts that are proved here.** The paper cites from Lehmer [1] that a Lehmer number
  is squarefree and has at least `7` prime factors. Squarefreeness is proved
  (`IsLehmerNumber.squarefree`). `k ≥ 7` is not formalized and not needed: the paper uses it
  only to show `u ≥ 2`, which we prove from `φ(n) < n - 1` (`n` composite); every other step
  needs only `k ≥ 2` (`IsLehmerNumber.two_le_card`) or `k ≥ 3` for statements about `p₃`.
  Hence the Remark after (10), stated in the paper for `k ≥ 7`, is proved for `k ≥ 3`.
- **Source discrepancy: Equation (13).** The paper prints
  `p₃ < (2k - 4) / ((8/15) u² - 1) + 3`. Dividing `r` by
  `(1 + 1/(p₁ - 1))(1 + 1/(p₂ - 1)) ≤ (3/2)(5/4) = 15/8` and squaring (as in Section 4)
  gives the coefficient `(8/15)² = 64/225`, and the printed Equation (14),
  `p₃ < 450k/31 - 807/31`, follows from (13) with `64/225` (since `(64/225)·4 - 1 = 31/225`)
  and not with `8/15`. We formalize (13) with `64/225`. The printed (13) with `8/15` is a
  stronger claim that the paper's argument does not give and that is **not** formalized.
- **Source discrepancy: Equation (15) and `p_k ≤ √(n/2)`.** Section 5 writes
  "`p_k < √(n/2) + 1 ≤ √(n/2)`", and the second inequality is false. We prove the valid part,
  `p_k < √(n/2) + 1` (`IsLehmerNumber.lt_sqrt_half_add_one`). Both `p_k < √(n/2)` and
  Equation (15) `p_k < Q/2` are true; we derive them from Equation (17) of Section 6 and
  `p_k ≥ 5`, which give `3 p_k ≤ Q + 2` and hence `2 p_k < Q`.
- **`m > 1` in Section 6.** The paper argues that `m = 1` gives `p_k = Q`, which "contradicts
  the fact that `p_k` is a prime" (true when `k ≥ 3`, since then `Q` is composite). We use
  `p₁ ∣ Q` and `p₁ < p_k` instead, which also covers `k = 2`.
- **Section 4 derivation.** The paper takes logarithms of
  `r ≤ (3/2) ∏_{i≥2} (1 + 1/(p₂ + 2i - 5))`. We instead apply the Section 3 estimates
  (`lt_of_lt_ratio`) to the tail `p₂, p₃, …` with `u` replaced by `v = u/(3/2)` (and
  `u/(15/8)` for (13)); this is the same computation, since
  `2 ln (2u/3) = 2 (ln u - ln (3/2))`.
- **Totalized operations.** `u = (n - 1) / φ(n)` is natural-number division, which is exact
  for Lehmer numbers (`IsLehmerNumber.lehmerQuotient_mul_totient`). Real divisions in the
  statements have denominators that are positive under the hypotheses (`pᵢ - 1 ≥ 2`,
  `u^{1/k} > 1`, `u² - 1 ≥ 3`, `(4/9)u² - 1 ≥ 7/9`, `(64/225)u² - 1 ≥ 31/225`, `m ≥ 3`), and
  `rᵢ ≥ 2` is stated with exact natural division (`(pᵢ - 1) ∣ (n/pᵢ - 1)`).
- **Non-vacuity.** No Lehmer number is known (that is Lehmer's conjecture), so the
  `IsLehmerNumber.*` theorems cannot be instantiated. The analytic part of Sections 2–4 is
  stated under `RatioBound`, and `ratioBound_witness` shows `RatioBound 3 (3, 5, 7) 2`
  (`r = 105/48 > 2`), so the hypotheses of those theorems are consistent.
- **Source format.** The arXiv submission is PDF-only, so `tex_outline.py` does not apply. The
  correspondence above was checked against the compiled PDF.