# Formalization of `arxiv:2612.17519`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan McCulloch, *An answer regarding the sum of inverses of subgroup
orders in finite groups*, `arXiv:2612.17519v1`. For a finite group `G`,
`f(G) = ∑_{H ≤ G} 1/|H|`. The paper proves Tărnăuceanu's conjecture that there is no constant
`c > 1` with `f(G) > c` for all finite non-cyclic groups `G` (Conjecture 1), using the groups
`ZM(m, n, r) = ⟨a, b | a^m = b^n = 1, b⁻¹ a b = a^r⟩`. Conjecture 1, Corollary 2 and
Proposition 1 are formalized, and so are the two results the paper quotes from Tărnăuceanu and
then uses: the formula for `f(ZM(m, n, r))` (second sentence of Theorem 1) and Corollary 1.
These are proved here from the definitions, not assumed. The first sentence of Theorem 1
(`f(G) ≤ 2` implies that `G` is a ZM-group) is quoted by the paper but not used in any of its
proofs; it is not formalized (see Notes).

## Source & Attribution

- **Title**: *An answer regarding the sum of inverses of subgroup orders in finite groups*
- **Author(s)**: Ryan McCulloch
- **Copyright**: Copyright © 2026 Ryan McCulloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.17519 (`arXiv:2612.17519v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Conjecture 1 (proved in the paper) | `Papers.arxiv_2612_17519.conjecture1` |
| Theorem 1, formula for `f(ZM(m, n, r))` | `Papers.arxiv_2612_17519.theorem1_ii` |
| Corollary 1 | `Papers.arxiv_2612_17519.corollary1` |
| Corollary 2 | `Papers.arxiv_2612_17519.corollary2` |
| Proposition 1 | `Papers.arxiv_2612_17519.proposition1` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_17519/Defs.lean` | Definitions: `f(G)` (`invOrderSum`), ZM-groups (`IsZMGroup`), the presented group `ZM(m, n, r)`, the conditions on `(m, n, r)` (`IsZMTriple`), the expression of Corollary 2 (`cor2Expr`) |
| `Papers/arxiv_2612_17519/Model.lean` | The semidirect product `ℤ/m ⋊ ℤ/n` (`Model`) and the isomorphism `ZM(m, n, r) ≃* ℤ/m ⋊ ℤ/n` (`zmMulEquiv`); `|ℤ/m ⋊ ℤ/n| = mn` (`card_model`) |
| `Papers/arxiv_2612_17519/Count.lean` | Abstract counting of the subgroups `H` with given `H ∩ ker π` and given image under a homomorphism `π` onto a cyclic group; invariance of `f` under isomorphism |
| `Papers/arxiv_2612_17519/Formula.lean` | Classification and count of the subgroups of `ℤ/m ⋊ ℤ/n`; Theorem 1 (ii) (`theorem1_ii`) |
| `Papers/arxiv_2612_17519/Corollaries.lean` | Corollary 1, Corollary 2 (with the proof that `(m, d^t, r)` is an admissible triple), and `ZM(m, n, r)` is a ZM-group |
| `Papers/arxiv_2612_17519/Limit.lean` | Proposition 1 |
| `Papers/arxiv_2612_17519/Remarks.lean` | The remarks of the introduction (`r = 1`, `r mod m`, non-cyclic case, `f(G) > 2` for some ZM-groups) |
| `Papers/arxiv_2612_17519/Main.lean` | The proof of Conjecture 1 (Cauchy, Dirichlet, the limit argument) and non-vacuity witnesses |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_17519`. The paper has no numbered
sections or equations; its compiled statements are Theorem 1, Corollary 1, Corollary 2,
Proposition 1 and Conjecture 1. "Theorem 1 (i)" and "Theorem 1 (ii)" below denote the first
sentence (`f(G) ≤ 2 ⇒ G` is a ZM-group) and the second ("Moreover", the formula for `f(G)`) of
Theorem 1.

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Introduction, `f(G) = ∑_{H ≤ G} 1/|H|` | `invOrderSum` | Yes (a `finsum` over `Subgroup G`); every result assumes `G` finite. |
| Introduction, ZM-group: finite, all Sylow subgroups cyclic | `IsZMGroup` | Yes (`Finite G` and Mathlib's `IsZGroup`). |
| Introduction, `ZM(m, n, r) = ⟨a, b ∣ a^m = b^n = 1, b⁻¹ab = a^r⟩` | `ZM`, `zmRels` | Yes, as a `PresentedGroup`. |
| Introduction, `gcd(m, n) = gcd(m, r - 1) = 1`, `r^n ≡ 1 mod m` | `IsZMTriple` | Yes; `m, n ≥ 1` made explicit, `r - 1` computed in `ℤ`. |
| Introduction, every ZM-group is of type `ZM(m, n, r)` (cited from Huppert) | — | Not formalized (not used in the paper's proofs). The direction actually used, "`ZM(m, n, r)` is a ZM-group", is `isZMGroup_zm` (proved). |
| Introduction, `r = 1 ⇒ m = 1`, and `ZM(1, n, 1)` is cyclic of order `n` | `remark_r_eq_one` | Yes. |
| Introduction, `ZM(m, n, r) = ZM(m, n, r mod m)` | `remark_mod` | Yes, as an isomorphism. |
| Introduction, for non-cyclic ZM-groups `2 ≤ r ≤ m - 1` may be assumed, and then `m > 2` | `remark_nonCyclic` | Yes: `2 ≤ r mod m ≤ m - 1` and `2 < m`. |
| Introduction, "some ZM-groups `G` have `f(G) > 2`" | `exists_zmGroup_two_lt`, `invOrderSum_zm_3_2_2` | Yes; witness `ZM(3, 2, 2) ≅ S₃`, `f = 3`. |
| Theorem 1 (i) | — | Not formalized (cited from Tărnăuceanu; not used in the paper's proofs; needs the classification of finite groups with `f(G) ≤ 2`). |
| Theorem 1 (ii) | `theorem1_ii` | Yes, for every `G ≃* ZM(m, n, r)` with `IsZMTriple m n r`; proved, not assumed. `(r^n - 1)/(r^{n₁} - 1)` is natural-number division (see Notes). |
| Corollary 1 | `corollary1` | Yes, with `d = orderOf (r : ZMod m)` and `σ = ArithmeticFunction.sigma 1`; assumes `IsZMTriple m n r` (implicit in the paper); proved from Theorem 1 (ii). |
| Corollary 2 | `corollary2` | Yes; the hypotheses are those of the paper (`m > 2` prime, `2 ≤ r ≤ m - 1`, order `d` prime, `t > 0`). |
| Proof of Corollary 2: `(m, d^t, r)` satisfies the conditions | `corollary2_isZMTriple`, `orderOf_dvd_of_isZMTriple` | Yes. |
| Proposition 1 | `proposition1` | Yes, for `0 < m`, `1 < d`. |
| Proof of Proposition 1, rewriting of the expression | `cor2Expr_eq` | Yes (as `A + B (1/d)^t`). |
| Conjecture 1 | `conjecture1` | Yes: `¬∃ c > 1, ∀ G` finite non-cyclic, `c < f(G)`; `G` ranges over groups in an arbitrary universe. |
| Proof of Conjecture 1, Cauchy's theorem in `ℤ_m^×` | `exists_r_orderOf` | Yes. |
| Proof of Conjecture 1, Dirichlet: for a prime `d` there is a prime `m` with `d ∣ m - 1` | `exists_prime_pair` | Yes, via Mathlib's `Nat.exists_prime_gt_modEq_one`. |
| Proof of Conjecture 1, `1 < (m+1)d/(m(d-1)) < c` for large `d` | `limit_bounds` | Yes (explicit bound `d > 2/(c - 1) + 1` instead of a limit over a sequence). |
| Proof of Conjecture 1, `ZM(m, d^t, r)` is a non-cyclic ZM-group with `1 < f < c` for large `t` | `exists_zm_between`, `not_isCyclic_zm` | Yes. |
| Non-vacuity | `orderOf_two_zmod_three`, two `example`s in `Main.lean`, `isZMTriple_3_2_2` | The hypotheses of Theorem 1 (ii), Corollary 1 and Corollary 2 hold for `(m, n, r) = (3, 2, 2)`. |

## Formalization Notes

- **Cited results.** The paper quotes Theorem 1 and Corollary 1 from Tărnăuceanu (2024) and
  refers to Huppert for the classification of ZM-groups. Of these, only Theorem 1 (ii) and
  Corollary 1 are used in the paper's proofs; both are proved here from scratch (by counting the
  subgroups of `ℤ/m ⋊ ℤ/n`, which is isomorphic to `ZM(m, n, r)`), so no cited result is
  assumed. Theorem 1 (i) and the classification of ZM-groups are not formalized and nothing
  depends on them.
- **Groups `ZM(m, n, r)`.** `ZM m n r` is the group given by the presentation. It is shown to
  be isomorphic to the semidirect product `ℤ/m ⋊ ℤ/n` in which `1 ∈ ℤ/n` acts by
  multiplication by `r` (`zmMulEquiv`); all computations happen in that model. `IsZMTriple`
  adds `m, n ≥ 1` to the paper's conditions; the paper only considers finite groups.
- **Totalized operations.** `f(G)` is a `finsum`, used only for finite `G`. In Theorem 1 (ii)
  the quotient `(r^n - 1)/(r^{n₁} - 1)` is natural-number division: it is exact for `r ≥ 2`, and
  for `r ≤ 1` the conditions force `m = 1`, so every `gcd(m₁, ·)` is `1` regardless. In
  Corollary 1, `n/d` is exact because `d ∣ n` (`orderOf_dvd_of_isZMTriple`). In
  `cor2Expr` (Corollary 2, Proposition 1) the real division by `d - 1` only occurs with
  `d ≥ 2`.
- **Proof of Conjecture 1.** The paper takes a sequence of prime pairs `d_s ∣ m_s - 1` with
  `d_s → ∞` and a limit over `s`; the formalization picks one prime `d > 2/(c - 1) + 1` and a
  prime `m ≡ 1 (mod d)` with `m > d` directly. Non-cyclicity of `ZM(m, d^t, r)` (asserted in the
  paper) is proved from `r ≢ 1 (mod m)` (`not_isCyclic_zm`).
- **Source check.** No mathematical discrepancy was found; the numerical check
  `f(ZM(3, 2, 2)) = 3` agrees with Theorem 1 (ii) and Corollary 1. Minor typos: the proof of
  Corollary 2 says "We have `gcd(m, r - 1)` holding" (meaning `gcd(m, r - 1) = 1`), and the
  proof of Conjecture 1 writes `lim_{s → ∞} d_i` for `lim_{s → ∞} d_s`.
- **Axioms.** No `sorry`, no `native_decide`; only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
