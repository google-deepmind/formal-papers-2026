# Formalization of `arxiv:2612.12249`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dawid Tarłowski, *Cusick's Sum-of-Digits Inequality Characterizes
Base Two*, `arXiv:2612.12249v1`. For a base `b ≥ 2` and a shift `t ∈ ℕ`, `μ_t^{(b)}` is the
probability measure on `ℤ` whose mass at `d` is the asymptotic density of
`{n ∈ ℕ : s_b(n + t) - s_b(n) = d}`. The paper shows that in every base `b ≥ 3` the sequence
`c_t^{(b)} = μ_t^{(b)}(ℕ)` takes values below and above `1/2` infinitely often (Theorem 1.1),
determines the least shifts `T_≤(b)`, `T_<(b)` with `c_t^{(b)} ≤ 1/2`, resp. `< 1/2`
(Theorem 4.1), and characterizes the bases with `c_t^{(b)} = 1/2` for some `t ≥ 1`
(Observation 4.2). All of these results are formalized. The base-two inputs Eq. (1.2)
(Cusick's inequality) and Eq. (1.3), which the paper cites, are explicit hypotheses.

## Source & Attribution

- **Title**: *Cusick's Sum-of-Digits Inequality Characterizes Base Two*
- **Author(s)**: Dawid Tarłowski
- **Copyright**: Copyright © 2026 Dawid Tarłowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.12249 (`arXiv:2612.12249v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 1.1 | `Papers.arxiv_2612_12249.theorem_1_1` |
| Abstract: `(μ_t^{(b)}(ℕ) ≥ 1/2 for every t ≥ 1) ⇔ b = 2` | `Papers.arxiv_2612_12249.abstract_iff` |
| Section 1: `⋂_{t ≥ 1} Med(μ_t^{(b)}) ≠ ∅ ⇔ b = 2` | `Papers.arxiv_2612_12249.common_median_iff` |
| Theorem 4.1 | `Papers.arxiv_2612_12249.theorem_4_1` |
| Observation 4.2 | `Papers.arxiv_2612_12249.observation_4_2` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_12249/Defs.lean` | Definitions: `s_b`, `Δ_t`, asymptotic density, `μ_t` (Eq. (1.1)), medians, `H_t`, `c_t`, `T_≤`, `T_<`, `ℤ[1/b]`, and the cited base-two hypotheses Eq. (1.2), Eq. (1.3) |
| `Papers/arxiv_2612_12249/Density.lean` | Counting function and asymptotic densities; densities of residue-class lifts `{b u + i : u ∈ A}` |
| `Papers/arxiv_2612_12249/Digits.lean` | Digit sums: `s_b(b u + i) = s_b(u) + i`, `Δ_t(n) ≤ s_b(t)`, the carry analysis of `Δ_{tb + r₀}` |
| `Papers/arxiv_2612_12249/Recurrence.lean` | Existence of all densities in Eq. (1.1), `μ_0 = δ_0`, Eq. (2.2), `μ_{bt} = μ_t` |
| `Papers/arxiv_2612_12249/Measure.lean` | `μ_t` is a probability measure; `H_t(x) = dens {Δ_t ≥ x}`; Eq. (2.3); `H_0 = 𝟙_{x ≤ 0}` |
| `Papers/arxiv_2612_12249/MuOne.lean` | Eq. (2.1), Eq. (2.4), `μ_1(1) = (b - 1)/b`, Eq. (2.5), Eq. (2.6) |
| `Papers/arxiv_2612_12249/Mean.lean` | Mean zero: `E[μ_t^{(b)}] = 0` (Section 1) |
| `Papers/arxiv_2612_12249/Compute.lean` | A rational evaluator `Hq` of the recurrences Eq. (2.3), Eq. (2.4), proved equal to `H_t(x)` |
| `Papers/arxiv_2612_12249/Main.lean` | Section 3 values, Eq. (3.1), Eq. (3.2), Theorem 1.1, the abstract equivalence and the common-median equivalence of Section 1 |
| `Papers/arxiv_2612_12249/Measures.lean` | The explicit measures `μ_{23}^{(3)}`, `μ_2^{(4)}`, `μ_{11}^{(4)}` of the proof of Theorem 4.1 |
| `Papers/arxiv_2612_12249/LeastShifts.lean` | Theorem 4.1 with the tables of `c_t^{(3)}`, `c_t^{(4)}`, and Observation 4.2 |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_12249`. The base `b` is a natural number
and every statement about `μ_t^{(b)}` assumes `2 ≤ b` (`3 ≤ b` where the paper does).
Numbers are the compiled numbers of the paper (Theorem 1.1, Theorem 4.1, Observation 4.2,
Eq. (1.1)–(3.2)).

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 1, `s_b(n) = ∑ nⱼ` | `digitSum` | Yes (`(Nat.digits b n).sum`). |
| Section 1, `Δ_t^{(b)}(n) = s_b(n + t) - s_b(n)` | `Delta` | Yes, valued in `ℤ`. |
| Section 1, asymptotic density `dens A` | `HasDensity`, `dens` | Yes; `dens` is `limUnder`, and every density used is shown to exist (see Notes). |
| Eq. (1.1): `μ_t^{(b)}(d) = dens {n : Δ_t^{(b)}(n) = d}` | `mu`, `hasDensity_mu`, `exists_hasDensity` | Yes; the existence of the limits (cited by the paper) is proved. |
| Section 1, "`μ_t^{(b)}` are well defined probability measures" (cited) | `summable_mu`, `mu_nonneg`, `tsum_mu` | Proved, not assumed. `muSet b t S = ∑_{d ∈ S} μ_t(d)`. |
| Section 1, `E[μ_t^{(b)}] = 0` for `b ≥ 2`, `t ∈ ℕ` | `summable_moment`, `tsum_moment` | Proved. |
| Section 1, median and `Med(μ)` | `IsMedian`, `Med` | Yes, for a measure given by its values on subsets of `ℤ`. |
| Eq. (1.2) (Cusick's inequality, cited) | `CusickInequality` | Explicit hypothesis (see Notes). |
| Eq. (1.3) (cited) | `BaseTwoMedianInequalities` | Explicit hypothesis (see Notes). |
| Theorem 1.1 | `theorem_1_1` | Yes: for `b ≥ 3` both `{t ≥ 1 : c_t < 1/2}` and `{t ≥ 1 : c_t > 1/2}` are infinite. Non-vacuity: `theorem_1_1_witness`. |
| Section 1, "`b = 2` ⇔ `⋂_{t ≥ 1} Med(μ_t^{(b)}) ≠ ∅`" | `common_median_iff` | Assumes Eq. (1.3), only for `b = 2` (`zero_mem_med_two`); the direction `b ≥ 3 ⇒ no common median` is unconditional (`not_nonempty_common_median`). |
| Section 1, `μ_{bt} = μ_t` | `mu_mul_base`, `H_mul_base`, `c_pow_mul` | Yes (also for `t = 0`). |
| Section 1, `μ_1^{(b)}(1) = (b - 1)/b` | `mu_one_one` | Yes. |
| Abstract: `(μ_t^{(b)}(ℕ) ≥ 1/2 ∀ t ≥ 1) ⇔ b = 2` | `abstract_iff`, `eq_two_of_forall_half_le` | `⇐` assumes Eq. (1.2); `⇒` is unconditional. |
| Section 2, Dirac measure `δ_k` | `dirac` | Mass function of `δ_k`. |
| Section 2, `H_t(x) = μ_t([x, ∞))`, `c_t = H_t(0) = μ_t(ℕ)` | `H`, `c`, `c_eq_muSet` | Yes. |
| Section 2, `μ_0 = δ_0` | `mu_zero` | Yes. |
| Eq. (2.1) | `mu_one`, `mu_one_apply`, `mu_one_of_ne` | Yes, evaluated at each `d ∈ ℤ`. |
| Eq. (2.2) | `mu_rec` | Yes (proved from the definition; the paper cites it). |
| Section 2, `H_t(x) = dens {n : Δ_t(n) ≥ x}` and the union over `k = x, …, s_b(t)` | `hasDensity_H`, `setOf_le_Delta`, `Delta_le_digitSum` | Yes. |
| Eq. (2.3) | `H_rec` | Yes. |
| Section 2, `H_0(x) = 𝟙_{x ≤ 0}` | `H_zero` | Yes. |
| Eq. (2.4) | `H_one` | Yes; the exponent is an integer power (`zpow`). |
| Eq. (2.5) | `H_digit` | Yes, for `0 ≤ m < b` (the paper states `1 ≤ m < b`). |
| Eq. (2.6) | `c_digit`, `c_pred` | Yes; the first case for `m ≤ b - 2` (the paper states `1 ≤ m`). |
| Section 3, `H_2^{(4)}(-3) = 7/8`, `H_3^{(4)}(1) = 1/4` | `H_four_two`, `H_four_three` | Yes, including the intermediate expressions. |
| Eq. (3.1) | `eq_3_1` | Yes: decomposition, value `13/32` and `< 1/2`. |
| Section 3, `H_3^{(3)} = H_1^{(3)}`, `H_2^{(3)}(-3) = 25/27`, `H_2^{(3)}(-1) = 7/9` | `H_three_three`, `H_three_two_neg_three`, `H_three_two_neg_one` | Yes. |
| Section 3, `H_7^{(3)}(-2) = 68/81`, `H_8^{(3)}(1) = 7/27` | `H_three_seven`, `H_three_eight` | Yes, with the decompositions. |
| Eq. (3.2) | `eq_3_2` | Yes: decomposition, value `110/243` and `< 1/2`. |
| Proof of Theorem 1.1: `c_1^{(b)} > 1/2`, `c_{b-2}^{(b)} = 2/b < 1/2` (`b ≥ 5`) | `half_lt_c_one`, `exists_c_lt_half` | Yes. |
| Section 4, `T_≤(b)`, `T_<(b)` with `min ∅ = ∞` | `TLe`, `TLt` | `sInf` in `ℕ∞`; `⊤ = ∞`. |
| Theorem 4.1 | `theorem_4_1` | Yes; the row `b = 2` assumes Eq. (1.2), as in the paper's proof. Non-vacuity: `theorem_4_1_witness`. |
| Proof of Theorem 4.1, `c_t^{(b)} = 1 - t/b` for `1 ≤ t ≤ b - 2` | `c_eq_one_sub` | Yes (also `t = 0`). |
| Proof of Theorem 4.1, table of `c_t^{(3)}` | `table_three` | Yes, all 16 entries. |
| Proof of Theorem 4.1, table of `c_t^{(4)}` | `table_four` | Yes, all 9 entries. |
| Proof of Theorem 4.1, `μ_{23}^{(3)}`, `μ_2^{(4)}`, `μ_{11}^{(4)}` | `mu_three_twentythree`, `mu_four_two`, `mu_four_eleven` | Yes, as identities of masses at every `d ∈ ℤ`. |
| Section 4, "`c_2^{(4)} = 1/2`" | `table_four` | Yes. |
| Observation 4.2 | `observation_4_2` | Yes, for `b ≥ 2`; assumes Eq. (1.2) (used only for `b = 2`, as in the paper). Non-vacuity: `observation_4_2_witness`. |
| Proof of Observation 4.2, `ℤ[1/b]` and `H_t(x) ∈ ℤ[1/b]` | `MemZInvB`, `memZInvB_H` | Yes. |
| Proof of Observation 4.2, `a/b^j ≠ 1/2` for odd `b`; `m = b/2` for even `b ≥ 4` | `ne_half_of_odd`, `exists_c_eq_half` | Yes. |

## Formalization Notes

- **Cited base-two results.** Eq. (1.2) and Eq. (1.3) are cited by the paper from recent
  preprints and are not proved there. They are the `Prop`s `CusickInequality` and
  `BaseTwoMedianInequalities`, and they appear only as explicit hypotheses: of
  `abstract_iff` (direction `⇐`), `common_median_iff` (direction `⇐`), the row `b = 2` of
  `theorem_4_1` and `observation_4_2` (case `b = 2`). Every statement about bases `b ≥ 3`
  is unconditional.
- **Cited facts that are proved here.** The paper cites the existence of the densities in
  Eq. (1.1), that `μ_t^{(b)}` are probability measures, the mean-zero property, Eq. (2.1) and
  Eq. (2.2). All of these are proved from the definitions (`hasDensity_mu`, `tsum_mu`,
  `tsum_moment`, `mu_one`, `mu_rec`).
- **Measures.** A measure on `ℤ` is represented by its mass function `mu b t : ℤ → ℝ`, and
  `muSet b t S` is the (summable) sum of the masses in `S`. `dens` is `Filter.limUnder`; it
  is a junk value when the limit does not exist, but `hasDensity_mu` shows that every level
  set `{n : Δ_t(n) = d}` has a density.
- **Common medians.** The paper derives "no common median for `b ≥ 3`" from Theorem 1.1. In
  Lean, `m < 1` is excluded because `μ_1((-∞, 0]) = 1/b < 1/2` (`muSet_one_compl`), and
  `m ≥ 1` because some `c_ℓ < 1/2` (`not_mem_med_of_c_lt`).
- **Exact values.** The values in Section 3, the tables in the proof of Theorem 4.1 and the
  explicit measures are obtained from a rational evaluator `Hq` of the recurrences
  Eq. (2.3)–(2.4), proved equal to `H_t(x)` (`H_eq_Hq`). The finitely many rational values are
  checked by kernel reduction (`decide +kernel`); no `native_decide` is used, and the axioms
  are the standard ones.
- **Totalized operations.** `T_≤` and `T_<` are `sInf` in `ℕ∞` (`sInf ∅ = ⊤`, the paper's
  `min ∅ = ∞`). `⌈b/2⌉` and `⌊b/2⌋` are `Nat.ceil`, `Nat.floor` of the nonnegative real
  `b/2`. Real divisions have denominators `b`, `b^j`, `b - 1` that are positive for `b ≥ 2`.
- **Generalizations.** Eq. (2.5) and the first case of Eq. (2.6) are proved also for `m = 0`;
  `μ_{bt} = μ_t` also for `t = 0`.
- **Source check.** All numerical values in the paper (Section 3, both tables and the three
  explicit measures) agree with the formal computation; no discrepancy was found.
